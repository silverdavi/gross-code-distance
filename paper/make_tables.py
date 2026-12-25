"""Write the polynomials and the figure data used by main.tex from steps.json."""

import sys
from pathlib import Path

HERE = Path(__file__).parent
sys.path.insert(0, str(HERE.parent))
from verify import CASES, STEPS, build  # noqa: E402


def rows(points):
    by_y = {}
    for i, j in points:
        by_y.setdefault(j, []).append(i)
    return ", ".join(f"${j}$:~{' '.join(map(str, sorted(v)))}" for j, v in sorted(by_y.items()))


items = []
for name in ("K", "T"):
    for block in ("U", "V"):
        points = STEPS[name][block]
        items.append(f"\\item[${block}_{name}$] ({len(points)} terms) {rows(points)}.")
(HERE / "polynomials.tex").write_text("\n".join(items) + "\n")

word, r, b, weight, _ = CASES[0]
l, m = 6 * (r + b), 6 * r
u, v, _ = build(word, l, m)
# Shift along x so that the path is not cut by the edge of the picture.
dots = [((i + 260) % l, j) for i, j in sorted(u)] + [((i + 260) % l, j) for i, j in sorted(v)]
assert len(dots) == weight
(HERE / "operator.tex").write_text("".join(f"\\fill ({x},{y}) circle (2.4);\n" for x, y in dots))
