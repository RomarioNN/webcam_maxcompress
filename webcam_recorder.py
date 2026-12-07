"""
WebCam MaxCompress — Запись видео с веб-камеры с максимальным сжатием (Windows 7 – Windows 11).
Совместимо с Python 3.8+ (Python 3.8.10 — последняя версия с поддержкой Windows 7).

Возможности:
- Выбор камеры (DirectShow + резервный поиск OpenCV) и микрофона
- Настройки разрешения и частоты кадров (FPS)
- Максимальное сжатие: H.265 / HEVC, H.264 / AVC, а также аппаратное ускорение (NVENC, QSV, AMF)
- Автоматический расчёт свободного места и оставшегося времени записи в реальном времени
- Детектор движения (запись только при наличии движения в кадре)
- Кольцевая перезапись (автоматическое удаление самых старых файлов при нехватке места)
- Авторазбивка на сегменты, наложение даты/времени, зеркало
- Сворачивание в системный трей, горячие клавиши (F9 — старт/стоп), сохранение настроек
"""

from collections import deque
import json
import os
import queue
import re
import shutil
import subprocess
import sys
import threading
import time
from datetime import datetime
from typing import Any, Deque, Dict, List, Optional, Tuple

import cv2
import tkinter as tk
from tkinter import filedialog, messagebox, ttk
from PIL import Image, ImageDraw, ImageTk

try:
    import pystray
    HAS_PYSTRAY = True
except Exception:
    HAS_PYSTRAY = False

try:
    import imageio_ffmpeg
    DEFAULT_FFMPEG_PATH = imageio_ffmpeg.get_ffmpeg_exe()
except Exception:
    DEFAULT_FFMPEG_PATH = "ffmpeg"


RESOLUTIONS = [
    ("320x240 (QVGA, мин. размер)", 320, 240),
    ("640x480 (VGA)", 640, 480),
    ("800x600 (SVGA)", 800, 600),
    ("1280x720 (HD 720p)", 1280, 720),
    ("1920x1080 (Full HD 1080p)", 1920, 1080),
]

FPS_OPTIONS = [5, 10, 15, 24, 30, 60]

CODECS: Dict[str, Tuple[str, str]] = {
    "H.265 / HEVC (макс. сжатие, CPU)": ("libx265", "cpu_hevc"),
    "H.264 / AVC (совместимость Win 7+, CPU)": ("libx264", "cpu_avc"),
    "H.265 NVENC (NVIDIA GPU)": ("hevc_nvenc", "nvenc"),
    "H.264 NVENC (NVIDIA GPU)": ("h264_nvenc", "nvenc"),
    "H.265 QSV (Intel QuickSync)": ("hevc_qsv", "qsv"),
    "H.264 QSV (Intel QuickSync)": ("h264_qsv", "qsv"),
    "H.264 AMF (AMD GPU)": ("h264_amf", "amf"),
}

PRESETS = [
    ("ultrafast (минимум нагрузки на CPU)", "ultrafast"),
    ("veryfast (быстро, хорошее сжатие)", "veryfast"),
    ("medium (баланс скорость/сжатие)", "medium"),
    ("slow (сильное сжатие)", "slow"),
    ("veryslow (максимальное сжатие, высокая нагрузка)", "veryslow"),
]

SPLIT_OPTIONS = {
    "Не разбивать (один файл)": 0,
    "Каждые 15 минут": 15 * 60,
    "Каждые 30 минут": 30 * 60,
    "Каждый 1 час": 60 * 60,
}

MIN_FREE_SPACE_BYTES = 300 * 1024 * 1024  # Порог 300 МБ
CONFIG_FILENAME = "webcam_maxcompress_config.json"


def get_config_path() -> str:
    appdata = os.environ.get("APPDATA")
    if appdata and os.path.isdir(appdata):
        cfg_dir = os.path.join(appdata, "WebCamMaxCompress")
        try:
            os.makedirs(cfg_dir, exist_ok=True)
            return os.path.join(cfg_dir, CONFIG_FILENAME)
        except Exception:
            pass
    return os.path.join(os.path.dirname(os.path.abspath(sys.argv[0])), CONFIG_FILENAME)


def format_bytes(num_bytes: int) -> str:
    if num_bytes < 0:
        num_bytes = 0
    units = ["Б", "КБ", "МБ", "ГБ", "ТБ"]
    value = float(num_bytes)
    for unit in units:
        if value < 1024.0 or unit == units[-1]:
            if unit in ("Б", "КБ"):
                return "{:.0f} {}".format(value, unit)
            return "{:.2f} {}".format(value, unit)
        value /= 1024.0
    return "{:.2f} ТБ".format(value)


def format_duration(seconds: float) -> str:
    if seconds <= 0:
        return "0 мин"
    total_sec = int(seconds)
    days = total_sec // 86400
    hours = (total_sec % 86400) // 3600
    minutes = (total_sec % 3600) // 60
    secs = total_sec % 60

    parts = []
    if days > 0:
        parts.append("{} дн".format(days))
    if hours > 0:
        parts.append("{} ч".format(hours))
    if minutes > 0 or not parts:
        parts.append("{} мин".format(minutes))
    if days == 0 and hours == 0 and minutes < 5:
        parts.append("{} сек".format(secs))
    return " ".join(parts)


def estimate_bitrate_bps(
    width: int,
    height: int,
    fps: int,
    codec_kind: str,
    crf: int,
    preset: str,
    record_audio: bool,
) -> float:
    ref_pixels_per_sec = 1280.0 * 720.0 * 30.0
    cur_pixels_per_sec = float(width * height * fps)
    scale = (cur_pixels_per_sec / ref_pixels_per_sec) ** 0.85
    base_h264_crf23 = 1_800_000.0 * scale

    crf_factor = 2.0 ** ((23.0 - float(crf)) / 6.0)
    is_hevc = codec_kind in ("cpu_hevc",) or "hevc" in codec_kind
    codec_factor = 0.62 if is_hevc else 1.0
    if codec_kind in ("nvenc", "qsv", "amf"):
        codec_factor *= 1.15

    preset_factors = {
        "ultrafast": 1.35,
        "veryfast": 1.12,
        "medium": 1.00,
        "slow": 0.90,
        "veryslow": 0.82,
    }
    preset_factor = preset_factors.get(preset, 1.0)

    video_bps = max(35_000.0, base_h264_crf23 * crf_factor * codec_factor * preset_factor)
    audio_bps = 64_000.0 if record_audio else 0.0
    return video_bps + audio_bps


def list_dshow_devices(ffmpeg_path: str) -> Tuple[List[str], List[str]]:
    video_devices: List[str] = []
    audio_devices: List[str] = []
    if sys.platform != "win32":
        return video_devices, audio_devices

    creation_flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
    try:
        proc = subprocess.run(
            [ffmpeg_path, "-list_devices", "true", "-f", "dshow", "-i", "dummy"],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=5,
            creationflags=creation_flags,
        )
        output = proc.stderr or ""
        mode = None
        for line in output.splitlines():
            if "DirectShow video devices" in line:
                mode = "video"
                continue
            elif "DirectShow audio devices" in line:
                mode = "audio"
                continue

            m_new = re.search(r'"([^"]+)"\s*\((video|audio)\)', line)
            if m_new:
                name, kind = m_new.group(1), m_new.group(2)
                if kind == "video" and name not in video_devices:
                    video_devices.append(name)
                elif kind == "audio" and name not in audio_devices:
                    audio_devices.append(name)
                continue

            if "Alternative name" in line:
                continue
            m_old = re.search(r'\]\s+"([^"]+)"\s*$', line)
            if m_old and mode:
                name = m_old.group(1)
                if mode == "video" and name not in video_devices:
                    video_devices.append(name)
                elif mode == "audio" and name not in audio_devices:
                    audio_devices.append(name)
    except Exception:
        pass

    return video_devices, audio_devices


def probe_opencv_cameras(max_index: int = 8) -> List[int]:
    found: List[int] = []
    backend = cv2.CAP_DSHOW if sys.platform == "win32" else cv2.CAP_ANY
    for idx in range(max_index):
        cap = cv2.VideoCapture(idx, backend)
        if cap is not None and cap.isOpened():
            ret, _ = cap.read()
            if ret:
                found.append(idx)
            cap.release()
    return found


def create_tray_image(recording: bool = False) -> Image.Image:
    img = Image.new("RGBA", (64, 64), (30, 34, 42, 255))
    draw = ImageDraw.Draw(img)
    draw.rounded_rectangle((6, 12, 58, 52), radius=8, outline=(220, 220, 220, 255), width=3)
    color = (230, 45, 45, 255) if recording else (70, 175, 90, 255)
    draw.ellipse((20, 20, 44, 44), fill=color)
    return img


class WebcamRecorderApp:
    def __init__(self, root: tk.Tk) -> None:
        self.root = root
        self.root.title("WebCam MaxCompress — Запись с веб-камеры (Win 7–11)")
        self.root.geometry("1040x720")
        self.root.minsize(920, 660)

        self.ffmpeg_path = self._resolve_ffmpeg()
        self.config_path = get_config_path()
        self.log_entries: Deque[str] = deque(maxlen=800)
        self.log_window: Optional[tk.Toplevel] = None
        self.log_text: Optional[tk.Text] = None

        self.cap: Optional[cv2.VideoCapture] = None
        self.preview_running = False
        self.is_recording = False
        self.is_stopping = False
        self.recording_start_time = 0.0
        self.segment_start_time = 0.0
        self.current_output_file = ""
        self.ffmpeg_proc: Optional[subprocess.Popen] = None
        self.ffmpeg_stderr_tail: Deque[str] = deque(maxlen=30)
        self.frame_queue: "queue.Queue[Optional[bytes]]" = queue.Queue(maxsize=60)
        self.writer_thread: Optional[threading.Thread] = None
        self.actual_width = 640
        self.actual_height = 480

        # Состояние детектора движения
        self.prev_gray: Any = None
        self.last_motion_time = 0.0
        self.motion_active = False

        # Системный трей
        self.tray_icon: Any = None
        self.is_hidden_to_tray = False

        self.cameras: List[Tuple[str, int, Optional[str]]] = []
        self.microphones: List[str] = []

        # Переменные UI
        default_videos = os.path.join(os.path.expanduser("~"), "Videos")
        if not os.path.isdir(default_videos):
            default_videos = os.path.expanduser("~")

        self.save_dir_var = tk.StringVar(value=default_videos)
        self.camera_var = tk.StringVar()
        self.resolution_var = tk.StringVar(value=RESOLUTIONS[1][0])
        self.fps_var = tk.IntVar(value=15)
        self.codec_var = tk.StringVar(value=list(CODECS.keys())[0])
        self.preset_var = tk.StringVar(value=PRESETS[2][0])
        self.crf_var = tk.IntVar(value=30)
        self.record_audio_var = tk.BooleanVar(value=False)
        self.mic_var = tk.StringVar()
        self.timestamp_var = tk.BooleanVar(value=False)
        self.mirror_var = tk.BooleanVar(value=False)
        self.split_var = tk.StringVar(value=list(SPLIT_OPTIONS.keys())[0])
        self.loop_rec_var = tk.BooleanVar(value=False)
        self.motion_only_var = tk.BooleanVar(value=False)
        self.motion_sens_var = tk.IntVar(value=5)
        self.motion_hold_var = tk.IntVar(value=8)

        self.free_space_var = tk.StringVar(value="—")
        self.est_bitrate_var = tk.StringVar(value="—")
        self.est_time_var = tk.StringVar(value="—")
        self.status_var = tk.StringVar(value="Готов к работе (F9 — старт/стоп записи)")
        self.rec_timer_var = tk.StringVar(value="00:00:00 | 0.00 МБ")

        self._load_config()
        self.log("Запуск программы. Python {}, OS: {}".format(sys.version.split()[0], sys.platform))
        self.log("FFmpeg: {}".format(self.ffmpeg_path))
        self._build_ui()
        self._bind_recalc_events()
        self.refresh_devices()
        self.recalculate_storage()
        self._on_crf_slide(str(self.crf_var.get()))
        self._start_preview()
        self._periodic_update()

        self.root.bind("<F9>", lambda e: self.toggle_recording())
        self.root.protocol("WM_DELETE_WINDOW", self.on_close)

    def log(self, message: str) -> None:
        ts = datetime.now().strftime("%H:%M:%S")
        entry = "[{}] {}".format(ts, message)
        self.log_entries.append(entry)
        if self.log_text is not None and self.log_window is not None:
            try:
                if self.log_window.winfo_exists():
                    self.log_text.config(state=tk.NORMAL)
                    self.log_text.insert(tk.END, entry + "\n")
                    self.log_text.see(tk.END)
                    self.log_text.config(state=tk.DISABLED)
            except Exception:
                pass

    def open_logs_window(self) -> None:
        if self.log_window is not None and self.log_window.winfo_exists():
            self.log_window.lift()
            self.log_window.focus_force()
            return

        win = tk.Toplevel(self.root)
        win.title("Логи отладки — WebCam MaxCompress")
        win.geometry("760x440")
        self.log_window = win

        frame = ttk.Frame(win, padding=8)
        frame.pack(fill=tk.BOTH, expand=True)

        text_frame = ttk.Frame(frame)
        text_frame.pack(fill=tk.BOTH, expand=True)

        scrollbar = ttk.Scrollbar(text_frame)
        scrollbar.pack(side=tk.RIGHT, fill=tk.Y)

        txt = tk.Text(
            text_frame,
            wrap=tk.WORD,
            font=("Consolas", 9),
            yscrollcommand=scrollbar.set,
        )
        txt.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        scrollbar.config(command=txt.yview)

        txt.insert(tk.END, "\n".join(self.log_entries) + ("\n" if self.log_entries else ""))
        txt.see(tk.END)
        txt.config(state=tk.DISABLED)
        self.log_text = txt

        btn_bar = ttk.Frame(frame, padding=(0, 8, 0, 0))
        btn_bar.pack(fill=tk.X)

        def copy_logs() -> None:
            content = "\n".join(self.log_entries)
            self.root.clipboard_clear()
            self.root.clipboard_append(content)
            messagebox.showinfo("Логи", "Логи скопированы в буфер обмена.", parent=win)

        def save_logs() -> None:
            path = filedialog.asksaveasfilename(
                parent=win,
                defaultextension=".log",
                filetypes=[("Log files", "*.log"), ("Text files", "*.txt")],
                initialfile="webcam_debug_{}.log".format(datetime.now().strftime("%Y%m%d_%H%M%S")),
            )
            if path:
                with open(path, "w", encoding="utf-8") as lf:
                    lf.write("\n".join(self.log_entries) + "\n")

        def clear_logs() -> None:
            self.log_entries.clear()
            txt.config(state=tk.NORMAL)
            txt.delete("1.0", tk.END)
            txt.config(state=tk.DISABLED)

        ttk.Button(btn_bar, text="Копировать", command=copy_logs).pack(side=tk.LEFT, padx=(0, 6))
        ttk.Button(btn_bar, text="Сохранить в файл...", command=save_logs).pack(side=tk.LEFT, padx=(0, 6))
        ttk.Button(btn_bar, text="Очистить", command=clear_logs).pack(side=tk.LEFT)

    def _resolve_ffmpeg(self) -> str:
        base_dir = os.path.dirname(os.path.abspath(sys.argv[0]))
        local_ffmpeg = os.path.join(base_dir, "ffmpeg.exe")
        if os.path.isfile(local_ffmpeg):
            return local_ffmpeg
        return DEFAULT_FFMPEG_PATH

    def _load_config(self) -> None:
        if not os.path.isfile(self.config_path):
            return
        try:
            with open(self.config_path, "r", encoding="utf-8") as f:
                data = json.load(f)
            if isinstance(data.get("save_dir"), str) and os.path.isdir(data["save_dir"]):
                self.save_dir_var.set(data["save_dir"])
            if data.get("resolution") in [r[0] for r in RESOLUTIONS]:
                self.resolution_var.set(data["resolution"])
            if data.get("fps") in FPS_OPTIONS:
                self.fps_var.set(int(data["fps"]))
            if data.get("codec") in CODECS:
                self.codec_var.set(data["codec"])
            if data.get("preset") in [p[0] for p in PRESETS]:
                self.preset_var.set(data["preset"])
            if isinstance(data.get("crf"), int):
                self.crf_var.set(max(18, min(40, data["crf"])))
            if isinstance(data.get("record_audio"), bool):
                self.record_audio_var.set(data["record_audio"])
            if isinstance(data.get("timestamp"), bool):
                self.timestamp_var.set(data["timestamp"])
            if isinstance(data.get("mirror"), bool):
                self.mirror_var.set(data["mirror"])
            if data.get("split") in SPLIT_OPTIONS:
                self.split_var.set(data["split"])
            if isinstance(data.get("loop_rec"), bool):
                self.loop_rec_var.set(data["loop_rec"])
            if isinstance(data.get("motion_only"), bool):
                self.motion_only_var.set(data["motion_only"])
            if isinstance(data.get("motion_sens"), int):
                self.motion_sens_var.set(max(1, min(10, data["motion_sens"])))
        except Exception:
            pass

    def _save_config(self) -> None:
        data = {
            "save_dir": self.save_dir_var.get(),
            "resolution": self.resolution_var.get(),
            "fps": int(self.fps_var.get()),
            "codec": self.codec_var.get(),
            "preset": self.preset_var.get(),
            "crf": int(self.crf_var.get()),
            "record_audio": bool(self.record_audio_var.get()),
            "timestamp": bool(self.timestamp_var.get()),
            "mirror": bool(self.mirror_var.get()),
            "split": self.split_var.get(),
            "loop_rec": bool(self.loop_rec_var.get()),
            "motion_only": bool(self.motion_only_var.get()),
            "motion_sens": int(self.motion_sens_var.get()),
        }
        try:
            with open(self.config_path, "w", encoding="utf-8") as f:
                json.dump(data, f, ensure_ascii=False, indent=2)
        except Exception:
            pass

    def _build_ui(self) -> None:
        main_frame = ttk.Frame(self.root, padding=10)
        main_frame.pack(fill=tk.BOTH, expand=True)

        # ВАЖНО: сначала упаковываем правую панель с фиксированной шириной,
        # чтобы предпросмотр камеры никогда не выталкивал её за пределы окна!
        right_frame = ttk.Frame(main_frame, width=385)
        right_frame.pack(side=tk.RIGHT, fill=tk.Y, padx=(10, 0))
        right_frame.pack_propagate(False)

        left_frame = ttk.Frame(main_frame)
        left_frame.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)

        # Контейнер предпросмотра с отключённой пропагацией размера
        self.preview_box = ttk.LabelFrame(left_frame, text="Предпросмотр камеры", padding=6)
        self.preview_box.pack(fill=tk.BOTH, expand=True)
        self.preview_box.pack_propagate(False)

        self.preview_label = ttk.Label(
            self.preview_box, text="Загрузка камеры...", anchor=tk.CENTER
        )
        self.preview_label.pack(fill=tk.BOTH, expand=True)

        ctrl_frame = ttk.Frame(left_frame, padding=(0, 8, 0, 0))
        ctrl_frame.pack(fill=tk.X)

        self.btn_record = ttk.Button(
            ctrl_frame, text="● Начать запись (F9)", command=self.toggle_recording
        )
        self.btn_record.pack(side=tk.LEFT, padx=(0, 8))

        if HAS_PYSTRAY:
            ttk.Button(
                ctrl_frame, text="Свернуть в трей", command=self.hide_to_tray
            ).pack(side=tk.LEFT, padx=(0, 8))

        ttk.Button(
            ctrl_frame, text="Логи", command=self.open_logs_window
        ).pack(side=tk.LEFT, padx=(0, 8))

        self.lbl_rec_timer = ttk.Label(
            ctrl_frame, textvariable=self.rec_timer_var, font=("Segoe UI", 10, "bold")
        )
        self.lbl_rec_timer.pack(side=tk.LEFT, padx=8)

        ttk.Label(left_frame, textvariable=self.status_var, foreground="#333333").pack(
            fill=tk.X, pady=(6, 0)
        )

        # 1. Камера и видео
        cam_box = ttk.LabelFrame(right_frame, text="Камера и параметры видео", padding=8)
        cam_box.pack(fill=tk.X, pady=(0, 6))

        ttk.Label(cam_box, text="Веб-камера:").pack(anchor=tk.W)
        cam_row = ttk.Frame(cam_box)
        cam_row.pack(fill=tk.X, pady=(2, 4))
        self.combo_camera = ttk.Combobox(
            cam_row, textvariable=self.camera_var, state="readonly"
        )
        self.combo_camera.pack(side=tk.LEFT, fill=tk.X, expand=True)
        self.combo_camera.bind("<<ComboboxSelected>>", lambda e: self._switch_camera())
        ttk.Button(cam_row, text="↻", width=3, command=self.refresh_devices).pack(
            side=tk.RIGHT, padx=(4, 0)
        )

        res_fps_row = ttk.Frame(cam_box)
        res_fps_row.pack(fill=tk.X, pady=(2, 0))
        self.combo_res = ttk.Combobox(
            res_fps_row,
            textvariable=self.resolution_var,
            values=[r[0] for r in RESOLUTIONS],
            state="readonly",
        )
        self.combo_res.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(0, 6))
        self.combo_res.bind("<<ComboboxSelected>>", lambda e: self._apply_camera_settings())

        ttk.Label(res_fps_row, text="FPS:").pack(side=tk.LEFT)
        self.combo_fps = ttk.Combobox(
            res_fps_row,
            textvariable=self.fps_var,
            values=FPS_OPTIONS,
            width=5,
            state="readonly",
        )
        self.combo_fps.pack(side=tk.RIGHT, padx=(4, 0))
        self.combo_fps.bind("<<ComboboxSelected>>", lambda e: self._apply_camera_settings())

        # 2. Сжатие и кодек
        comp_box = ttk.LabelFrame(right_frame, text="Сжатие и кодек", padding=8)
        comp_box.pack(fill=tk.X, pady=(0, 6))

        ttk.Label(comp_box, text="Кодек (CPU или GPU):").pack(anchor=tk.W)
        self.combo_codec = ttk.Combobox(
            comp_box,
            textvariable=self.codec_var,
            values=list(CODECS.keys()),
            state="readonly",
        )
        self.combo_codec.pack(fill=tk.X, pady=(2, 4))

        ttk.Label(comp_box, text="Пресет сжатия:").pack(anchor=tk.W)
        self.combo_preset = ttk.Combobox(
            comp_box,
            textvariable=self.preset_var,
            values=[p[0] for p in PRESETS],
            state="readonly",
        )
        self.combo_preset.pack(fill=tk.X, pady=(2, 4))

        crf_header = ttk.Frame(comp_box)
        crf_header.pack(fill=tk.X)
        ttk.Label(crf_header, text="Уровень сжатия (CRF):").pack(side=tk.LEFT)
        self.lbl_crf_val = ttk.Label(crf_header, text="30 (сильное сжатие)")
        self.lbl_crf_val.pack(side=tk.RIGHT)

        self.scale_crf = tk.Scale(
            comp_box,
            from_=18,
            to=40,
            orient=tk.HORIZONTAL,
            variable=self.crf_var,
            showvalue=False,
            command=self._on_crf_slide,
        )
        self.scale_crf.pack(fill=tk.X)

        # 3. Умные функции и звук
        opt_box = ttk.LabelFrame(right_frame, text="Умная запись и звук", padding=8)
        opt_box.pack(fill=tk.X, pady=(0, 6))

        ttk.Checkbutton(
            opt_box,
            text="Запись только при движении в кадре",
            variable=self.motion_only_var,
        ).pack(anchor=tk.W)

        sens_row = ttk.Frame(opt_box)
        sens_row.pack(fill=tk.X, pady=(0, 4))
        ttk.Label(sens_row, text="Чувствительность:").pack(side=tk.LEFT)
        tk.Scale(
            sens_row,
            from_=1,
            to=10,
            orient=tk.HORIZONTAL,
            variable=self.motion_sens_var,
            length=120,
        ).pack(side=tk.RIGHT)

        ttk.Checkbutton(
            opt_box,
            text="Кольцевая перезапись (удалять старые файлы)",
            variable=self.loop_rec_var,
        ).pack(anchor=tk.W)

        split_row = ttk.Frame(opt_box)
        split_row.pack(fill=tk.X, pady=(4, 4))
        ttk.Label(split_row, text="Авторазбивка:").pack(side=tk.LEFT)
        ttk.Combobox(
            split_row,
            textvariable=self.split_var,
            values=list(SPLIT_OPTIONS.keys()),
            width=22,
            state="readonly",
        ).pack(side=tk.RIGHT)

        chk_row = ttk.Frame(opt_box)
        chk_row.pack(fill=tk.X)
        ttk.Checkbutton(
            chk_row, text="Дата/время", variable=self.timestamp_var
        ).pack(side=tk.LEFT, padx=(0, 10))
        ttk.Checkbutton(
            chk_row, text="Зеркало", variable=self.mirror_var
        ).pack(side=tk.LEFT)

        ttk.Checkbutton(
            opt_box, text="Записывать звук с микрофона", variable=self.record_audio_var
        ).pack(anchor=tk.W, pady=(4, 0))
        self.combo_mic = ttk.Combobox(
            opt_box, textvariable=self.mic_var, state="readonly"
        )
        self.combo_mic.pack(fill=tk.X, pady=(2, 0))

        # 4. Место сохранения и расчёт памяти
        disk_box = ttk.LabelFrame(
            right_frame, text="Место сохранения и ресурс памяти", padding=8
        )
        disk_box.pack(fill=tk.X)

        path_row = ttk.Frame(disk_box)
        path_row.pack(fill=tk.X, pady=(0, 6))
        ttk.Entry(path_row, textvariable=self.save_dir_var, state="readonly").pack(
            side=tk.LEFT, fill=tk.X, expand=True
        )
        ttk.Button(path_row, text="Выбрать...", command=self.choose_save_dir).pack(
            side=tk.RIGHT, padx=(4, 0)
        )

        info_grid = ttk.Frame(disk_box)
        info_grid.pack(fill=tk.X)

        ttk.Label(info_grid, text="Свободно на диске:").grid(
            row=0, column=0, sticky=tk.W, pady=1
        )
        ttk.Label(
            info_grid, textvariable=self.free_space_var, font=("Segoe UI", 9, "bold")
        ).grid(row=0, column=1, sticky=tk.E, pady=1)

        ttk.Label(info_grid, text="Ожидаемый поток:").grid(
            row=1, column=0, sticky=tk.W, pady=1
        )
        ttk.Label(info_grid, textvariable=self.est_bitrate_var).grid(
            row=1, column=1, sticky=tk.E, pady=1
        )

        ttk.Label(info_grid, text="Памяти хватит на:").grid(
            row=2, column=0, sticky=tk.W, pady=1
        )
        ttk.Label(
            info_grid,
            textvariable=self.est_time_var,
            font=("Segoe UI", 10, "bold"),
            foreground="#006400",
        ).grid(row=2, column=1, sticky=tk.E, pady=1)

        info_grid.columnconfigure(0, weight=1)
        info_grid.columnconfigure(1, weight=1)

    def _bind_recalc_events(self) -> None:
        for var in (
            self.resolution_var,
            self.fps_var,
            self.codec_var,
            self.preset_var,
            self.crf_var,
            self.record_audio_var,
            self.save_dir_var,
        ):
            var.trace_add("write", lambda *args: self.recalculate_storage())

    def _on_crf_slide(self, value: str) -> None:
        crf = int(float(value))
        if crf <= 22:
            desc = "высокое качество"
        elif crf <= 27:
            desc = "баланс"
        elif crf <= 33:
            desc = "сильное сжатие"
        else:
            desc = "макс. сжатие"
        self.lbl_crf_val.config(text="{} ({})".format(crf, desc))

    def _get_selected_resolution(self) -> Tuple[int, int]:
        label = self.resolution_var.get()
        for name, w, h in RESOLUTIONS:
            if name == label:
                return w, h
        return 640, 480

    def _get_selected_preset(self) -> str:
        label = self.preset_var.get()
        for name, val in PRESETS:
            if name == label:
                return val
        return "medium"

    def choose_save_dir(self) -> None:
        chosen = filedialog.askdirectory(
            initialdir=self.save_dir_var.get(),
            title="Выберите папку для сохранения видео",
        )
        if chosen:
            self.save_dir_var.set(os.path.normpath(chosen))
            self.recalculate_storage()

    def recalculate_storage(self) -> None:
        save_dir = self.save_dir_var.get()
        try:
            usage = shutil.disk_usage(save_dir)
            free_bytes = usage.free
            self.free_space_var.set(format_bytes(free_bytes))
        except Exception:
            self.free_space_var.set("Ошибка доступа")
            self.est_time_var.set("—")
            return

        w, h = self._get_selected_resolution()
        fps = int(self.fps_var.get())
        _, codec_kind = CODECS.get(self.codec_var.get(), ("libx265", "cpu_hevc"))
        crf = int(self.crf_var.get())
        preset = self._get_selected_preset()
        audio = bool(self.record_audio_var.get() and self.mic_var.get())

        bps = estimate_bitrate_bps(w, h, fps, codec_kind, crf, preset, audio)
        bytes_per_sec = bps / 8.0
        self.est_bitrate_var.set("~ {:.0f} кбит/с".format(bps / 1000.0))

        usable_bytes = max(0, free_bytes - MIN_FREE_SPACE_BYTES)
        est_seconds = usable_bytes / bytes_per_sec if bytes_per_sec > 0 else 0
        self.est_time_var.set("~ " + format_duration(est_seconds))

    def refresh_devices(self) -> None:
        if self.is_recording or self.is_stopping:
            return

        dshow_videos, dshow_audios = list_dshow_devices(self.ffmpeg_path)
        self.log("DirectShow камеры: {} | микрофоны: {}".format(dshow_videos, dshow_audios))
        self.cameras.clear()

        if dshow_videos:
            for idx, name in enumerate(dshow_videos):
                self.cameras.append(("{} [{}]".format(name, idx), idx, name))
        else:
            indices = probe_opencv_cameras()
            for idx in indices:
                self.cameras.append(("Камера #{}".format(idx), idx, None))

        if not self.cameras:
            self.combo_camera["values"] = ["Камеры не найдены"]
            self.camera_var.set("Камеры не найдены")
        else:
            names = [c[0] for c in self.cameras]
            self.combo_camera["values"] = names
            if self.camera_var.get() not in names:
                self.camera_var.set(names[0])

        self.microphones = dshow_audios
        if self.microphones:
            self.combo_mic["values"] = self.microphones
            if self.mic_var.get() not in self.microphones:
                self.mic_var.set(self.microphones[0])
        else:
            self.combo_mic["values"] = ["Микрофон не найден"]
            self.mic_var.set("")

        self._switch_camera()

    def _get_selected_camera_index(self) -> Optional[int]:
        sel = self.camera_var.get()
        for disp, idx, _ in self.cameras:
            if disp == sel:
                return idx
        return None

    def _switch_camera(self) -> None:
        if self.is_recording or self.is_stopping:
            return
        if self.cap is not None:
            self.cap.release()
            self.cap = None
        self.prev_gray = None

        idx = self._get_selected_camera_index()
        if idx is None:
            self.preview_label.config(image="", text="Камера не выбрана")
            return

        backend = cv2.CAP_DSHOW if sys.platform == "win32" else cv2.CAP_ANY
        cap = cv2.VideoCapture(idx, backend)
        if not cap.isOpened():
            self.preview_label.config(image="", text="Не удалось открыть камеру")
            return

        self.cap = cap
        self._apply_camera_settings()

    def _apply_camera_settings(self) -> None:
        if self.cap is None or self.is_recording or self.is_stopping:
            return
        w, h = self._get_selected_resolution()
        fps = int(self.fps_var.get())
        self.cap.set(cv2.CAP_PROP_FRAME_WIDTH, w)
        self.cap.set(cv2.CAP_PROP_FRAME_HEIGHT, h)
        self.cap.set(cv2.CAP_PROP_FPS, fps)

        self.actual_width = int(self.cap.get(cv2.CAP_PROP_FRAME_WIDTH)) or w
        self.actual_height = int(self.cap.get(cv2.CAP_PROP_FRAME_HEIGHT)) or h
        self.log("Камера настроена: запрошено {}x{}@{} FPS, фактически {}x{}".format(
            w, h, fps, self.actual_width, self.actual_height
        ))
        self.status_var.set(
            "Активное разрешение: {}x{} @ {} FPS (F9 — запись)".format(
                self.actual_width, self.actual_height, fps
            )
        )

    def _detect_motion(self, frame: Any) -> bool:
        small = cv2.resize(frame, (320, 240))
        gray = cv2.cvtColor(small, cv2.COLOR_BGR2GRAY)
        gray = cv2.GaussianBlur(gray, (15, 15), 0)

        if self.prev_gray is None:
            self.prev_gray = gray
            return False

        delta = cv2.absdiff(self.prev_gray, gray)
        self.prev_gray = gray

        sens = int(self.motion_sens_var.get())
        thresh_val = max(10, 40 - sens * 3)
        _, thresh = cv2.threshold(delta, thresh_val, 255, cv2.THRESH_BINARY)
        changed_ratio = float(cv2.countNonZero(thresh)) / float(thresh.size)
        min_ratio = max(0.002, 0.035 - sens * 0.003)

        now = time.time()
        if changed_ratio >= min_ratio:
            self.last_motion_time = now
            self.motion_active = True
        elif (now - self.last_motion_time) <= float(self.motion_hold_var.get()):
            self.motion_active = True
        else:
            self.motion_active = False

        return self.motion_active

    def _start_preview(self) -> None:
        self.preview_running = True
        self._update_preview_frame()

    def _update_preview_frame(self) -> None:
        if not self.preview_running:
            return

        if self.cap is not None and self.cap.isOpened():
            ret, frame = self.cap.read()
            if ret:
                if self.mirror_var.get():
                    frame = cv2.flip(frame, 1)

                should_write = True
                if self.motion_only_var.get():
                    has_motion = self._detect_motion(frame)
                    should_write = has_motion

                if self.timestamp_var.get():
                    ts_text = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
                    cv2.putText(
                        frame,
                        ts_text,
                        (12, frame.shape[0] - 14),
                        cv2.FONT_HERSHEY_SIMPLEX,
                        0.6,
                        (255, 255, 255),
                        2,
                        cv2.LINE_AA,
                    )

                if self.is_recording and should_write:
                    fh, fw = frame.shape[:2]
                    if fw != self.actual_width or fh != self.actual_height:
                        rec_frame = cv2.resize(frame, (self.actual_width, self.actual_height))
                    else:
                        rec_frame = frame
                    try:
                        self.frame_queue.put_nowait(rec_frame.tobytes())
                    except queue.Full:
                        pass

                if not self.is_hidden_to_tray:
                    disp = frame.copy()
                    if self.motion_only_var.get():
                        badge = "ДВИЖЕНИЕ" if self.motion_active else "ОЖИДАНИЕ ДВИЖЕНИЯ"
                        color = (0, 200, 0) if self.motion_active else (0, 165, 255)
                        cv2.putText(
                            disp,
                            badge,
                            (12, 28),
                            cv2.FONT_HERSHEY_SIMPLEX,
                            0.65,
                            color,
                            2,
                            cv2.LINE_AA,
                        )

                    # Берём размеры строго из preview_box (у него pack_propagate(False)),
                    # чтобы картинка никогда не расширяла окно!
                    box_w = self.preview_box.winfo_width() - 16
                    box_h = self.preview_box.winfo_height() - 28
                    if box_w > 40 and box_h > 40:
                        rgb = cv2.cvtColor(disp, cv2.COLOR_BGR2RGB)
                        img = Image.fromarray(rgb)
                        img.thumbnail((box_w, box_h), Image.BILINEAR)
                        imgtk = ImageTk.PhotoImage(image=img)
                        self.preview_label.imgtk = imgtk
                        self.preview_label.config(image=imgtk, text="")

        delay_ms = max(15, int(1000 / max(1, int(self.fps_var.get()))))
        self.root.after(delay_ms, self._update_preview_frame)

    def toggle_recording(self) -> None:
        if self.is_stopping:
            return
        if self.is_recording:
            self.stop_recording()
        else:
            self.start_recording()

    def _set_controls_state(self, state: str) -> None:
        for widget in (
            self.combo_camera,
            self.combo_res,
            self.combo_fps,
            self.combo_codec,
            self.combo_preset,
            self.combo_mic,
        ):
            widget.config(state=state)
        self.scale_crf.config(state=tk.NORMAL if state != "disabled" else tk.DISABLED)

    def _free_oldest_recordings(self) -> bool:
        save_dir = self.save_dir_var.get()
        try:
            candidates = []
            for name in os.listdir(save_dir):
                if name.startswith("rec_") and name.endswith(".mp4"):
                    full_path = os.path.join(save_dir, name)
                    if os.path.abspath(full_path) != os.path.abspath(self.current_output_file):
                        candidates.append((os.path.getmtime(full_path), full_path))
            candidates.sort()
            if candidates:
                os.remove(candidates[0][1])
                return True
        except Exception:
            pass
        return False

    def _drain_stderr(self, proc: subprocess.Popen) -> None:
        """Постоянно вычитывает stderr FFmpeg, чтобы буфер канала не переполнялся и не возникал deadlock."""
        if proc.stderr is None:
            return
        try:
            for raw_line in iter(proc.stderr.readline, b""):
                line = raw_line.decode("utf-8", errors="replace").strip()
                if line:
                    self.ffmpeg_stderr_tail.append(line)
                    self.root.after(0, lambda l=line: self.log("[FFmpeg] " + l))
        except Exception:
            pass

    def _spawn_ffmpeg_segment(self) -> bool:
        save_dir = self.save_dir_var.get()
        if not os.path.isdir(save_dir):
            messagebox.showerror("Ошибка", "Папка сохранения не существует.")
            return False

        timestamp = datetime.now().strftime("%Y-%m-%d_%H-%M-%S")
        self.current_output_file = os.path.join(
            save_dir, "rec_{}.mp4".format(timestamp)
        )
        self.ffmpeg_stderr_tail.clear()

        w, h = self.actual_width, self.actual_height
        fps = int(self.fps_var.get())
        codec, codec_kind = CODECS.get(self.codec_var.get(), ("libx265", "cpu_hevc"))
        crf = int(self.crf_var.get())
        preset = self._get_selected_preset()

        cmd = [
            self.ffmpeg_path,
            "-y",
            "-loglevel",
            "warning",
            "-f",
            "rawvideo",
            "-vcodec",
            "rawvideo",
            "-pix_fmt",
            "bgr24",
            "-s",
            "{}x{}".format(w, h),
            "-r",
            str(fps),
            "-i",
            "-",
        ]

        use_audio = bool(
            self.record_audio_var.get() and self.mic_var.get() and sys.platform == "win32"
        )
        if use_audio:
            cmd.extend(["-f", "dshow", "-i", "audio={}".format(self.mic_var.get())])

        cmd.extend(["-c:v", codec])

        if codec_kind in ("cpu_hevc", "cpu_avc"):
            cmd.extend(["-preset", preset, "-crf", str(crf)])
        elif codec_kind == "nvenc":
            nv_preset = "p1" if preset == "ultrafast" else ("p6" if preset in ("slow", "veryslow") else "p4")
            cmd.extend(["-preset", nv_preset, "-cq", str(crf)])
        elif codec_kind == "qsv":
            cmd.extend(["-global_quality", str(crf)])
        elif codec_kind == "amf":
            cmd.extend(["-rc", "cqp", "-qp_i", str(crf), "-qp_p", str(crf)])

        cmd.extend([
            "-pix_fmt", "yuv420p",
            "-flush_packets", "1",
            "-movflags", "+frag_keyframe+empty_moov",
        ])

        if "hevc" in codec or "265" in codec:
            cmd.extend(["-tag:v", "hvc1"])

        if use_audio:
            cmd.extend(["-c:a", "aac", "-b:a", "64k"])

        cmd.append(self.current_output_file)

        self.log("Запуск FFmpeg: " + " ".join(cmd))
        creation_flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
        try:
            self.ffmpeg_proc = subprocess.Popen(
                cmd,
                stdin=subprocess.PIPE,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.PIPE,
                creationflags=creation_flags,
            )
            threading.Thread(
                target=self._drain_stderr, args=(self.ffmpeg_proc,), daemon=True
            ).start()

            time.sleep(0.25)
            if self.ffmpeg_proc.poll() is not None:
                err_msg = "\n".join(self.ffmpeg_stderr_tail)
                messagebox.showerror(
                    "Ошибка кодека FFmpeg",
                    "Не удалось запустить запись с кодеком {}.\n"
                    "Если выбран GPU-кодек, убедитесь, что видеокарта его поддерживает, или выберите CPU (H.265/H.264).\n\n{}".format(
                        codec, err_msg[-400:]
                    ),
                )
                self.ffmpeg_proc = None
                return False

            self.segment_start_time = time.time()
            return True
        except FileNotFoundError:
            messagebox.showerror(
                "FFmpeg не найден",
                "Не найден ffmpeg.exe. Установите imageio-ffmpeg или поместите ffmpeg.exe рядом с программой.",
            )
            return False
        except Exception as exc:
            messagebox.showerror("Ошибка запуска записи", str(exc))
            return False

    def start_recording(self) -> None:
        if self.cap is None or not self.cap.isOpened():
            messagebox.showwarning("Нет камеры", "Выберите рабочую веб-камеру.")
            return

        try:
            while shutil.disk_usage(self.save_dir_var.get()).free <= MIN_FREE_SPACE_BYTES:
                if self.loop_rec_var.get() and self._free_oldest_recordings():
                    continue
                messagebox.showwarning(
                    "Мало места",
                    "На диске осталось меньше 300 МБ. Освободите место или выберите другую папку.",
                )
                return
        except Exception:
            pass

        while not self.frame_queue.empty():
            try:
                self.frame_queue.get_nowait()
            except queue.Empty:
                break

        if not self._spawn_ffmpeg_segment():
            return

        self.is_recording = True
        self.recording_start_time = time.time()
        self.btn_record.config(text="■ Остановить запись (F9)")
        self._set_controls_state("disabled")
        self.status_var.set("Идёт запись: {}".format(os.path.basename(self.current_output_file)))
        if self.tray_icon is not None:
            self.tray_icon.icon = create_tray_image(recording=True)

        self.writer_thread = threading.Thread(target=self._writer_loop, daemon=True)
        self.writer_thread.start()

    def _writer_loop(self) -> None:
        while True:
            try:
                frame_bytes = self.frame_queue.get(timeout=0.2)
            except queue.Empty:
                if not self.is_recording:
                    break
                continue

            if frame_bytes is None:
                break

            proc = self.ffmpeg_proc
            if proc and proc.stdin and proc.poll() is None:
                try:
                    proc.stdin.write(frame_bytes)
                    proc.stdin.flush()
                except Exception:
                    break

    def _close_ffmpeg_segment(self) -> None:
        proc = self.ffmpeg_proc
        self.ffmpeg_proc = None
        if proc is not None:
            try:
                if proc.stdin:
                    proc.stdin.close()
            except Exception:
                pass
            try:
                proc.wait(timeout=6)
            except Exception:
                try:
                    proc.kill()
                    proc.wait(timeout=2)
                except Exception:
                    pass

    def stop_recording(self) -> None:
        if not self.is_recording or self.is_stopping:
            return
        self.is_recording = False
        self.is_stopping = True
        self.btn_record.config(text="Сохранение файла...", state="disabled")
        self.status_var.set("Завершение записи и финализация файла...")

        try:
            self.frame_queue.put_nowait(None)
        except queue.Full:
            pass

        threading.Thread(target=self._finalize_recording_worker, daemon=True).start()

    def _finalize_recording_worker(self) -> None:
        if self.writer_thread is not None:
            self.writer_thread.join(timeout=2.0)
            self.writer_thread = None

        self._close_ffmpeg_segment()
        self.root.after(0, self._on_recording_stopped)

    def _on_recording_stopped(self) -> None:
        self.is_stopping = False
        self.btn_record.config(text="● Начать запись (F9)", state="normal")
        self._set_controls_state("readonly")
        self.log("Запись остановлена: {}".format(self.current_output_file))
        self.status_var.set(
            "Запись сохранена: {}".format(os.path.basename(self.current_output_file))
        )
        if self.tray_icon is not None:
            self.tray_icon.icon = create_tray_image(recording=False)
        self.recalculate_storage()

    def hide_to_tray(self) -> None:
        if not HAS_PYSTRAY:
            return
        self.is_hidden_to_tray = True
        self.root.withdraw()
        if self.tray_icon is None:
            menu = pystray.Menu(
                pystray.MenuItem("Показать окно", self._tray_show_window, default=True),
                pystray.MenuItem("Старт / Стоп записи", self._tray_toggle_rec),
                pystray.MenuItem("Выход", self._tray_exit),
            )
            self.tray_icon = pystray.Icon(
                "WebCamMaxCompress",
                create_tray_image(recording=self.is_recording),
                "WebCam MaxCompress",
                menu,
            )
            threading.Thread(target=self.tray_icon.run, daemon=True).start()

    def _tray_show_window(self, icon: Any = None, item: Any = None) -> None:
        self.root.after(0, self._restore_from_tray)

    def _restore_from_tray(self) -> None:
        self.is_hidden_to_tray = False
        self.root.deiconify()
        self.root.lift()

    def _tray_toggle_rec(self, icon: Any = None, item: Any = None) -> None:
        self.root.after(0, self.toggle_recording)

    def _tray_exit(self, icon: Any = None, item: Any = None) -> None:
        self.root.after(0, self.on_close)

    def _periodic_update(self) -> None:
        if self.is_recording:
            elapsed = int(time.time() - self.recording_start_time)
            hh = elapsed // 3600
            mm = (elapsed % 3600) // 60
            ss = elapsed % 60

            file_size_mb = 0.0
            if os.path.isfile(self.current_output_file):
                try:
                    file_size_mb = os.stat(self.current_output_file).st_size / (1024.0 * 1024.0)
                except Exception:
                    pass

            self.rec_timer_var.set(
                "{:02d}:{:02d}:{:02d} | {:.2f} МБ".format(hh, mm, ss, file_size_mb)
            )

            try:
                free_now = shutil.disk_usage(self.save_dir_var.get()).free
                if free_now <= MIN_FREE_SPACE_BYTES:
                    if self.loop_rec_var.get() and self._free_oldest_recordings():
                        free_now = shutil.disk_usage(self.save_dir_var.get()).free
                    else:
                        self.stop_recording()
                        messagebox.showwarning(
                            "Запись остановлена",
                            "Свободное место на диске достигло критического минимума (300 МБ).",
                        )
                        self.root.after(1000, self._periodic_update)
                        return
                self.free_space_var.set(format_bytes(free_now))
            except Exception:
                pass

            split_sec = SPLIT_OPTIONS.get(self.split_var.get(), 0)
            if split_sec > 0 and (time.time() - self.segment_start_time) >= split_sec:
                self._close_ffmpeg_segment()
                self._spawn_ffmpeg_segment()
        elif not self.is_stopping:
            self.recalculate_storage()

        self.root.after(1000, self._periodic_update)

    def on_close(self) -> None:
        self._save_config()
        self.preview_running = False
        if self.is_recording:
            self.is_recording = False
            try:
                self.frame_queue.put_nowait(None)
            except queue.Full:
                pass
            if self.writer_thread is not None:
                self.writer_thread.join(timeout=1.5)
            self._close_ffmpeg_segment()
        if self.cap is not None:
            self.cap.release()
        if self.tray_icon is not None:
            try:
                self.tray_icon.stop()
            except Exception:
                pass
            self.tray_icon = None
        self.root.destroy()


def main() -> None:
    root = tk.Tk()
    try:
        style = ttk.Style()
        if "vista" in style.theme_names():
            style.theme_use("vista")
    except Exception:
        pass
    WebcamRecorderApp(root)
    root.mainloop()


if __name__ == "__main__":
    main()
