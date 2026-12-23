/-
The collars of the sides of a cylinder `[0, 1] × W` over a collared manifold.
-/
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Side collars of a cylinder

Let `c : [0, ∞) × Y → W` be a collar of a boundary piece `Y` of a manifold `W`.  The cylinder
`[0, 1] × W` has the side `[0, 1] × Y` over that piece, and the collar `c` gives a collar of the
side:

* `BordismB.sideCollar c (t, (u, y)) = (u, c (t, y))`.
-/

noncomputable section

namespace BordismB

/-- The collar of the side `[0, 1] × Y` of the cylinder `[0, 1] × W` given by a collar
`c : [0, ∞) × Y → W`: the point `(t, (u, y))` of `[0, ∞) × ([0, 1] × Y)` goes to
`(u, c (t, y))`. -/
def sideCollar {Y W : Type} (c : EuclideanHalfSpace 1 × Y → W)
    (p : EuclideanHalfSpace 1 × (Set.Icc (0 : ℝ) 1 × Y)) : Set.Icc (0 : ℝ) 1 × W :=
  (p.2.1, c (p.1, p.2.2))

end BordismB
