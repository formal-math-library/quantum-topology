/-
Drawings of a code by straight segments in the plane.
-/
import Canon.Diagram.Basic
import Mathlib.Data.Real.Basic

/-!
# Drawings of a code by straight segments

A drawing of a code `D` gives, for every dart `d`, a list of points of the plane: the corners of
a path of straight segments that leads from the end of `d` at its crossing to the end of the dart
`D.edge d`.  The ends of the four darts of a crossing are the corners of a parallelogram, met
counterclockwise, and the crossing itself is drawn by the two diagonals of this parallelogram.
Apart from the two diagonals at each crossing, which meet in their midpoints, two segments of the
drawing meet at most in a common end.

* `Diagram.PD.segPoint`: the points of a straight segment.
* `Diagram.PD.IsDrawing`: the paths `path d` form a drawing of the code `D`.
-/

namespace Diagram

namespace PD

/-- The point at position `t` of the straight segment from `P` to `Q` in the plane: position `0`
is `P` and position `1` is `Q`. -/
def segPoint (P Q : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (P.1 + t * (Q.1 - P.1), P.2 + t * (Q.2 - P.2))

/-- The lists of points `path d`, one for each dart `d` of the code `D`, form a drawing of `D` by
straight segments in the plane.  The first point of `path d` is the end of the dart `d`, the
last one is the end of the dart `D.edge d`, and consecutive points of the list are joined by
segments; the two ends of the darts `e` and `D.opp e` are joined by a segment through their
crossing, a diagonal. -/
structure IsDrawing (D : PD) (path : D.Dart → List (ℝ × ℝ)) : Prop where
  /-- Every path has at least two points. -/
  two_le_length : ∀ d, 2 ≤ (path d).length
  /-- The path of the dart at the other end of an arc is the same path, run through backwards. -/
  path_edge : ∀ d, path (D.edge d) = (path d).reverse
  /-- The ends of the four darts of a crossing are the corners of a parallelogram: the two
  diagonals have the same midpoint. -/
  corner_add : ∀ c : D.Crossing,
    (path (c, 0)).headI + (path (c, 2)).headI = (path (c, 1)).headI + (path (c, 3)).headI
  /-- The ends of the darts `0`, `1`, `2`, `3` of a crossing are met in this order when the
  parallelogram is run through counterclockwise. -/
  corner_turn : ∀ c : D.Crossing,
    0 < ((path (c, 0)).headI.1 - (path (c, 2)).headI.1) *
          ((path (c, 1)).headI.2 - (path (c, 3)).headI.2) -
        ((path (c, 0)).headI.2 - (path (c, 2)).headI.2) *
          ((path (c, 1)).headI.1 - (path (c, 3)).headI.1)
  /-- A point occurs only once in the paths, up to the reversal of a path. -/
  point_inj : ∀ (d d' : D.Dart) (r r' : ℕ) (hr : r < (path d).length)
    (hr' : r' < (path d').length), (path d)[r] = (path d')[r'] →
      (d' = d ∧ r' = r) ∨ (d' = D.edge d ∧ r + r' + 1 = (path d).length)
  /-- Two segments of the paths meet at most in a common end, unless they are the same segment,
  up to the reversal of a path. -/
  seg_seg : ∀ (d d' : D.Dart) (r r' : ℕ) (hr : r + 1 < (path d).length)
    (hr' : r' + 1 < (path d').length) (t t' : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → t' ∈ Set.Icc (0 : ℝ) 1 →
      segPoint (path d)[r] (path d)[r + 1] t = segPoint (path d')[r'] (path d')[r' + 1] t' →
        (d' = d ∧ r' = r) ∨ (d' = D.edge d ∧ r + r' + 2 = (path d).length) ∨
          ((t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1))
  /-- A segment of a path and a diagonal meet at most in a common end. -/
  seg_diag : ∀ (d : D.Dart) (r : ℕ) (hr : r + 1 < (path d).length) (e : D.Dart) (t t' : ℝ),
    t ∈ Set.Icc (0 : ℝ) 1 → t' ∈ Set.Icc (0 : ℝ) 1 →
      segPoint (path d)[r] (path d)[r + 1] t =
        segPoint (path e).headI (path (D.opp e)).headI t' →
          (t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1)
  /-- Two diagonals at different crossings meet at most in a common end. -/
  diag_diag : ∀ (e e' : D.Dart) (t t' : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → t' ∈ Set.Icc (0 : ℝ) 1 →
    segPoint (path e).headI (path (D.opp e)).headI t =
      segPoint (path e').headI (path (D.opp e')).headI t' →
        e'.1 = e.1 ∨ ((t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1))

end PD

end Diagram
