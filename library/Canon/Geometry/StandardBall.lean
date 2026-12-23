/-
The standard ball `[-1, 1]³` in `ℝ³` with its orientation.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.Orientation
import Mathlib.LinearAlgebra.StdBasis

/-!
# The standard ball and its orientation

The standard ball is the cube `[-1, 1]³` in `ℝ³`.  It is oriented by the ordered basis
`v₁ = (1, 0, 0)`, `v₂ = (0, 1, 0)`, `v₃ = (0, 0, 1)` of `ℝ³`: in a picture drawn in the plane of
`v₁` and `v₂`, the third vector points towards the viewer.

## Main definition

* `orientedStandardBall`: the cube together with this orientation.
-/

/-- The standard ball with its orientation: the cube `[-1, 1] × [-1, 1] × [-1, 1]` of the points
of `ℝ³` all of whose coordinates lie between `-1` and `1`, paired with the orientation of `ℝ³`
determined by the ordered basis `v₁ = (1, 0, 0)`, `v₂ = (0, 1, 0)`, `v₃ = (0, 0, 1)`.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.11
Convention: `ℝ³` is the space of functions `Fin 3 → ℝ`; the first component is the ball, as a subset of `ℝ³`, and the second is its orientation, recorded as an orientation of `ℝ³`, the tangent space of the ball at each of its points. -/
noncomputable def orientedStandardBall :
    Set (Fin 3 → ℝ) × Orientation ℝ (Fin 3 → ℝ) (Fin 3) :=
  (Set.univ.pi fun _ => Set.Icc (-1) 1, (Pi.basisFun ℝ (Fin 3)).orientation)
