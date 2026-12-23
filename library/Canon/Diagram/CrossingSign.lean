/-
The sign of a crossing of a plane diagram.
-/
import Canon.Diagram.Plane

/-!
# The sign of a crossing

At a crossing of a plane diagram two branches meet, one passing over the other.  The diagram
directs both of them, and the crossing is called positive or negative according to the orientation
of the pair formed by the velocity of the upper branch and the velocity of the lower branch.

## Main definitions

* `Diagram.PlaneDiagram.crossingSign`: the sign of a crossing, also called its local writhe; it is
  `1` at a positive crossing and `-1` at a negative one.
-/

namespace Diagram.PlaneDiagram

variable {n : ℕ}

/-- The sign of a crossing `c` of a plane diagram `D`, also called the local writhe of `c`.

Write `u` for the velocity of the branch of `D` that passes over at `c` and `v` for the velocity of
the branch that passes under; both are taken in the direction in which `D` runs through its
components.  The crossing is positive, and its sign is `1`, when `(u, v)` is a positively oriented
basis of the plane, which is the condition `0 < planeDet u v`.  Otherwise the crossing is negative
and its sign is `-1`.

See more: standard textbooks
Convention: the plane carries the orientation for which the coordinate vectors `(1, 0)`, `(0, 1)` form a positive basis; the branches of a crossing are transversal, so `(u, v)` is always a basis and a crossing that is not positive has `(u, v)` negatively oriented. -/
noncomputable def crossingSign (D : PlaneDiagram n) (c : D.crossings) : ℤ :=
  open Classical in
  if ∃ i j s t, D i s = c ∧ D j t = c ∧ D.IsOver i s ∧ ¬ D.IsOver j t ∧
      0 < planeDet (deriv (D i) s) (deriv (D j) t) then 1
  else -1

end Diagram.PlaneDiagram
