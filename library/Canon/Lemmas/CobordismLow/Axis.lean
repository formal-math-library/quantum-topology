import Canon.CobordismLow.Framed.Surface
import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# The coordinate axes of `ℓ²`

The unit vectors of the Hilbert space in which manifolds are embedded, and the coordinate
functionals. Examples of framed points, bordisms and surfaces are built on them.

## Main definitions

* `CobordismLow.axis`: a unit vector of `ℓ²`.
* `CobordismLow.axisCoord`: a coordinate of `ℓ²`.
-/

noncomputable section

namespace CobordismLow

/-- The unit vector of the `i`-th coordinate of `ℓ²`. -/
def axis (i : ℕ) : Ambient := lp.single 2 i (1 : ℝ)

/-- The `i`-th coordinate of `ℓ²`. -/
def axisCoord (i : ℕ) : Ambient →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 i

/-- The coordinates of the unit vectors. -/
@[simp]
theorem axisCoord_axis (i j : ℕ) : axisCoord i (axis j) = if i = j then 1 else 0 := by
  simp [axisCoord, axis, lp.evalCLM, lp.single_apply, Pi.single_apply]

end CobordismLow
