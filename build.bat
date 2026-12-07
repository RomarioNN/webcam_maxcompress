@echo off
chcp 65001 >nul
echo Установка зависимостей...
python -m pip install --upgrade pip
pip install -r requirements.txt
pip install pyinstaller

echo Сборка WebCamMaxCompress.exe...
pyinstaller --noconfirm --onefile --windowed --name "WebCamMaxCompress" --collect-all imageio_ffmpeg --hidden-import pystray._win32 webcam_recorder.py

echo Готово! Исполняемый файл находится в папке dist\WebCamMaxCompress.exe
pause
