# IllionUtils

> [!WARNING]
> This project is vibe-coded using both Gemini and Claude. Expect some small bugs and some drafts, recommended to review the code before sending an issue here!

Welcome to *IllionUtils*: A python code that instantly does iteratize/fractalize/speed ramping videos, etc! It can be used for -illion times, fictional googology videos, random stuff, and tons more!
It is also a desktop app, which uses Tkinter GUI, doing the whole process with FFmpeg & NumPy, so you can import a source (video/clip) into a iteration masterpiece without manually editing!

## This features...

### Render Modes!
- **Layering:** - A simple interactive tile grid with some sliders, presets, and a tile customizer. Each tile can have its own speed, delay, volume, etc.
- **Speeding:** - Frame-accurate (?) speed-ups, using pitch-preserving / classic audio methods!
- **Fractal (well usually named "Omega Fractal"):** has 2 variants:
  - Standard (Zeno, 2x start)
  - Long (Doubling)
 
### Iterations
- **Multi-iteration rendering** - One consistent progress bar across all iterations.
- **Merge Counter Overlay:** - Stamps a power-of-base counter on each iteration (2x2: 1, 4, 16... | 3x3: 1, 9, 81...). It supports custom fonts, 7 anchor positions, auto-shrinking, and -illion names (e.g. "1.18 Sextillion") past a digit limit.
- **Merge Existing Iterations:** - Point it at a folder of iteration files (`iter_5_pure.mp4`, `name_layering_iter5.mp4`, ...). It detects them, sorts them, reports gaps and merges.
- **Scalable Merge:** - Handles 100+ iterations without opening hundreds of FFmpeg inputs at once.
- **Crash-Safe Resume:** - Finished iterations are kept in a work folder. If a render dies, press **START RENDER** again and it continues where it left off.

### Audio
- **Filmora-style** pitch-preserving speed, with per-iteration start delay and a choice of start fill (silence / repeat / rubberband). Very close to Filmora's behavior, but not bit-identical.
- **DC Offset Removal** and **Sub-Bass Cut** (0-20 Hz high-pass) [!!! RECOMMENDED !!!].
- **Auto-Boost Quiet Audio** with a soft limiter.
- **Auto-Brightness / Normalize RGB** keeps video colors at peak brightness each iteration without fading to black.

### Power-user stuff
- **Python formula & script engine:** `total_frames`, `fps` and `duration` are available inside `get_tile(...)`, and `print()` goes to the live console log.
- **Math in entry boxes:** Type `4/3` or `x32.7422` straight into the inputs.
- **Tile repeats & `[0 1]` invert sequences** for pitch-accurate audio looping and alternating color inversion.
- **Tile Master Duration:** Choose which tiles decide when the overall video ends.
- **Trim Base Duration & Sample Trim.**
- **Low-RAM engine:** Pipe-streamed processing with a small memory footprint.
- **Real-time FFmpeg logging** during renders and merges.

---

## Requirements

| Requirement | Needed for | Notes |
|---|---|---|
| **Python 3.8+** | Everything | Tkinter must be included (it is by default on Windows/macOS installers) |
| **FFmpeg** (with ffprobe) | Everything | Put `ffmpeg.exe` next to the script, or add it to your system `PATH` |
| `numpy` | Everything | Required |
| `Pillow` | Merge counter overlay | Needed for font rendering |
| `opencv-python` | Faster scaling | Optional (falls back to Pillow) |
| `pylibrb` | Rubber Band audio method | Optional, **GPL library** |

### Install

```bash
pip install numpy pillow opencv-python
# Optional, for the Rubber Band (Filmora-style) audio method:
pip install pylibrb
```

Get FFmpeg from [ffmpeg.org](https://ffmpeg.org/download.html) (Windows builds: [gyan.dev](https://www.gyan.dev/ffmpeg/builds/) or [BtbN](https://github.com/BtbN/FFmpeg-Builds)).

---

## Usage (the version will update at any time)

```bash
python "IllionUtils v0.7.3".py
```

1. Pick your input video and output folder.
2. Choose a mode: **Layering**, **Speeding** or **Omega Fractal**.
3. Set your iteration count and tweak the tiles / audio settings.
4. Press **START RENDER**.

If a render crashes, just press **START RENDER** again to resume from the finished iterations.

---

## Credits

Vibe coded by **RaxiTheFloof**, **Jinic-2K8** and **NewFall**, with help from Gemini and Claude.
