import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Lines

## Main results

* `CobordismGeneral.Sites.hasDerivAt_add_smul`: a line through a point has constant velocity.
-/

noncomputable section

namespace CobordismGeneral.Sites

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A line through a point has constant velocity. -/
theorem hasDerivAt_add_smul (x v : E) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add x

end CobordismGeneral.Sites
