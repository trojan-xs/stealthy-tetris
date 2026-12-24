# Tetris (pygame)

A single-file Tetris written in Python with pygame. Besides the classic game it has
local 2-player, a computer opponent, online LAN play, a post-game stats overview with
charts, a game history, and a boss key that swaps the window for a convincing fake
VS Code editor.

**Current version: 1.6.1** (also shown in the corner of every screen)

## Screenshots

| | |
| --- | --- |
| ![Main menu](docs/menu.png) | ![Solo game with hold and next preview](docs/solo.png) |
| Main menu | Solo game: hold slot, two-piece preview, ghost piece |
| ![Pause overview with charts](docs/pause-overview.png) | ![Playing the Hard computer](docs/versus-cpu.png) |
| Pause / game-over overview with charts | Player vs CPU (Hard) with garbage lines |
| ![Get ready screen](docs/get-ready.png) | ![Match rules](docs/match-rules.png) |
| "Get ready" screen shows your keys on a keyboard | Match rules: garbage per clear, cap, cancel, holes |
| ![Keys page](docs/keys.png) | ![Difficulty](docs/difficulty.png) |
| Rebindable 2-player keys | Computer difficulty |
| ![Online match](docs/online.png) | ![History](docs/history.png) |
| Online match with ping and pauses left | History: click a game for its full stats |

### The boss key screen

The fake VS Code editor, with find (Ctrl+F), the Explorer with git status, a working
fake terminal and problem squiggles:

![Fake VS Code editor](docs/decoy-editor.png)

And the command palette (Ctrl+Shift+P):

![Command palette](docs/decoy-palette.png)

## Install and run

1. Install [Python](https://www.python.org/downloads/) 3.9 or newer. On Windows, tick "Add python.exe to PATH" in the installer.
2. Download the source code (zip) of the [latest release](https://github.com/trojan-xs/stealthy-tetris/releases/latest) and unzip it.
3. Open a terminal in that folder and run:

```
python -m pip install pygame-ce
python tetrisnew.py
```

On macOS and Linux the command may be `python3` instead of `python`.

`pygame-ce` is the maintained version of pygame, and it also works on the newest Python. If you already have the older `pygame`, the game still runs with it. To switch, run `python -m pip uninstall pygame` first, because the two can't be installed together.

To update, replace `tetrisnew.py` with the new one. Your scores and keys are kept in separate files (see [Saved files](#saved-files)).

Everything works with both the mouse and the keyboard.

## Game modes

Play > **1 Player** or **2 Player**:

| Mode | What it is |
| --- | --- |
| 1 Player | Classic marathon with hold, a two-piece next preview and a lock delay |
| 2 Player > PvP > Local | Two people on one keyboard, side-by-side boards, same piece sequence |
| 2 Player > PvP > Online - LAN | Host or join by IP and port. Each side plays its own board |
| 2 Player > PvE | Play a computer opponent: Easy, Medium or Hard |

Every 2-player mode opens a **Get ready** screen that shows your keys on a drawn keyboard. Each player presses their hard drop key (or clicks Ready), then a 3 second countdown starts.

### 2-player rules

Clearing 2, 3 or 4 lines sends 1, 2 or 4 garbage rows to the other player. Your own clears cancel incoming garbage first. The last player standing wins.

**Match rules** (Play > 2 Player > PvP / PvE, or the LAN page) lets you change garbage per clear, the per-piece garbage cap, whether clears cancel incoming garbage, and one-hole vs messy garbage. Online, the host's rules apply to both players.

### Online LAN play

- One player hosts, the other joins with the host's IP and port (default 5555). Names and port are saved.
- Plain TCP, newline-delimited JSON. Both computers get the same pieces from the host's seed.
- Works on the same network. Over the internet you need a VPN such as Tailscale or ZeroTier, or port forwarding.
- Live **ping** under the opponent's board, coloured good / ok / bad.
- **Pausing**: each player holds up to 3 pauses and earns one per minute played. A pause lasts at most 3 minutes and ends with a 3 second countdown. The other player sees who paused, both stat screens, pauses left, and can send a friendly **nudge**.
- Esc twice (or the Forfeit button) forfeits. Leaving or closing the game during a match counts as a loss for you and a win for the other player. Leaving on the Get ready screen counts for nobody.
- Both players need the same version of the game.

### Computer opponent

Easy, Medium and Hard differ in how long the AI thinks, how fast it moves, how often it picks a worse spot, and whether it uses hold and looks ahead.

## Default controls

Everything is rebindable under **Settings** (two slots per action). Changes to settings, keys and match rules only take effect when you press **Save**; leaving with unsaved changes asks what to do. Two-player keys are under Settings > 2 Player Controls. PvE and online play use your single-player keys; only local PvP uses the P1/P2 keys.

| Action | Default |
| --- | --- |
| Move | Left / Right |
| Soft drop | Down |
| Hard drop | Enter |
| Rotate clockwise | Up |
| Rotate counter-clockwise | Z |
| Hold | Right Shift |
| Pause | P |
| Boss key | Right Ctrl |
| Hackertype screen | Right Alt |
| Real typing toggle (in the fake editor) | Backtick (`) |

Local PvP defaults: **Player 1** A / D move, S soft drop, W / Q rotate, Space hard drop, E hold. **Player 2** Left / Right move, Down soft drop, Up and / rotate, Enter hard drop, Right Shift hold.

Fixed keys: Esc goes back or to the menu, R or Enter restarts after game over, Up/Down (or W/S) and Enter navigate menus.

Saved keybinds only change for a fresh install or after **Reset Keybinds** in Settings.

## Stats, history and the high score

Pausing or finishing a game shows an overview: score over time, points and line clears per 15 seconds, tallest block over time, pieces placed as shapes, and pace numbers. 2-player matches compare both players, including pieces/sec, lines/min, singles to Tetrises, level and garbage sent, taken and blocked.

Past games are listed under Menu > History (click one for its full stats). Settings chooses how many to keep (5 by default, 50 at most). The trash button (or the Delete key) removes one game and **Delete all** removes every game; both ask first, and your high score stays. A match you left partway is listed as unfinished once you start another one or quit. Online results say clearly "You won!" or "You lost".

Pieces come straight from the operating system's random source, so there is no 7-bag: droughts and streaks can happen.

## Boss key and the fake editor

- **Boss key** pauses, shows a fake code editor, then minimizes the window.
- **Hackertype key** shows or hides the editor without minimizing.
- Clicking another window also shows the editor and pauses a running solo or local game (an online match keeps running).
- The editor is a VS Code lookalike: menus, Explorer, tabs (Ctrl+N new, Ctrl+W close, Ctrl+Tab next, Ctrl+S save, Ctrl+B sidebar, Ctrl+J terminal), breadcrumbs, minimap and status bar.
- In **hackertype** mode each key press types one more character of generated Python at the cursor. Click to move the cursor; arrows, Backspace and Delete work; Ctrl+A selects all.
- Editor features (use the **left** Ctrl, since Right Ctrl is the boss key): command palette (Ctrl+Shift+P), quick open (Ctrl+P), go to line (Ctrl+G), find and replace (Ctrl+F / Ctrl+H, F3), comment toggle (Ctrl+/), move / duplicate / delete line (Alt+Up/Down, Shift+Alt+Down, Ctrl+Shift+K), Ctrl+D, code folding, bracket colouring and matching, squiggly problems with a Problems panel, hover tooltips, zoom (Ctrl+= / - / 0).
- Sidebar views: Explorer (with git status letters), Search, Source Control (stage, commit, diff tabs), Run and Debug, Extensions. F5 "runs" the file and turns the status bar orange.
- The terminal (Ctrl+`) is a working fake shell (`ls`, `cd`, `git`, `python`, `pytest`, `pip` ...); in hackertype mode it spells out commands for you.
- Right-click menus, drag-to-reorder tabs, submenus, clickable status bar items and notification pop-ups.
- In **real typing** mode it is an actual editor: auto-indent, auto-closing brackets, undo and redo, copy and paste, and word completion.

## Window

The window can be resized or maximized. The game scales to fit, and the fake editor uses the whole window, showing more code, a wider Explorer and minimap, and a terminal panel on tall windows.

## Saved files

Created next to the script (leading dot, so hidden on macOS and Linux):

- `.tetris_keybinds.json` for keybinds and settings (including LAN name, port and match rules)
- `.tetris_history.json` for the high score and past games

If one is damaged, it is kept as `<name>.bad` and the game starts a new one.

Older `tetris_keybinds.json` and `tetris_history.json` files are migrated and merged automatically. These files are in `.gitignore`.

## Hidden test menus

For testing, press Backspace 5 times during any game to swap who plays each board (a person or a CPU level) at any time. On Settings it starts a solo CPU game; on the 2 Player pages it starts a two-CPU match. These games are listed in History as bot games and never count for the high score.

## Project layout and tests

The whole game is in `tetrisnew.py`. `python test_tetris.py` checks the computer player's drop logic and online attack sizes; `python test_fixes.py` checks scoring, garbage, saves, online play and fixed bugs. GitHub runs both on Windows and Linux for every pull request.

## License

[MIT](LICENSE)
