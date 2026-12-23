/-
The two collars of a cylinder `[0, 1] × X`.
-/
import Mathlib.Topology.UnitInterval
import Canon.Manifold.HalfLine

/-!
# Collars of a cylinder

The cylinder `[0, 1] × X` over a space `X` has the two ends `{0} × X` and `{1} × X`.  This file
fixes a collar of each end, parametrised by the half line `[0, ∞)` as in `BordismB`:

* `BordismB.cylinderInCollar X (t, x) = (t / (1 + 2 t), x)`, a collar of `{0} × X` with image
  `[0, 1/2) × X`;
* `BordismB.cylinderOutCollar X (t, x) = (1 - t / (1 + 2 t), x)`, a collar of `{1} × X` with image
  `(1/2, 1] × X`.
-/

noncomputable section

namespace BordismB

/-- The profile `t ↦ t / (1 + 2 t)` of the collars of a cylinder.  It maps the half line `[0, ∞)`
increasingly onto `[0, 1/2)`, with derivative `1` at `0`. -/
def collarProfile (t : ℝ) : ℝ := t / (1 + 2 * t)

/-- The collar of the end `{0} × X` of the cylinder `[0, 1] × X`: the point `(t, x)` of
`[0, ∞) × X` goes to `(t / (1 + 2 t), x)`.  The projection `Set.projIcc` onto `[0, 1]` does
nothing here, since `0 ≤ t / (1 + 2 t) < 1/2`; it only makes the formula total. -/
def cylinderInCollar (X : Type) (p : EuclideanHalfSpace 1 × X) : Set.Icc (0 : ℝ) 1 × X :=
  (Set.projIcc 0 1 zero_le_one (collarProfile (Manifold.halfLineCoord p.1)), p.2)

/-- The collar of the end `{1} × X` of the cylinder `[0, 1] × X`: the point `(t, x)` of
`[0, ∞) × X` goes to `(1 - t / (1 + 2 t), x)`.  The projection `Set.projIcc` onto `[0, 1]` does
nothing here, since `1/2 < 1 - t / (1 + 2 t) ≤ 1`; it only makes the formula total. -/
def cylinderOutCollar (X : Type) (p : EuclideanHalfSpace 1 × X) : Set.Icc (0 : ℝ) 1 × X :=
  (Set.projIcc 0 1 zero_le_one (1 - collarProfile (Manifold.halfLineCoord p.1)), p.2)

end BordismB
