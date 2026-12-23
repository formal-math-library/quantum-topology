import Mathlib.Data.Real.Basic

/-!
# The determinant of a pair of vectors of the plane

The sign of this number tells the two orientations of frames of `ℝ × ℝ` apart.

## Main definitions

* `CobordismLow.frameDet`: the determinant of a pair of vectors of `ℝ × ℝ`.
-/

namespace CobordismLow

/-- The determinant of a pair of vectors of `ℝ × ℝ`, as rows. -/
noncomputable def frameDet (v : Fin 2 → ℝ × ℝ) : ℝ := (v 0).1 * (v 1).2 - (v 0).2 * (v 1).1

end CobordismLow
