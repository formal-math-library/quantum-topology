/-
The exponential of the negative modulus is integrable.
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# An exponential weight is integrable

## Main results

* `FarTopology.InstantonClosed.Cylinder.integrable_exp_neg_abs_time`: the function
  `exp (-δ |t|)` is integrable.
-/

open Set MeasureTheory

namespace FarTopology.InstantonClosed.Cylinder

/-- An exponentially decaying function of the time is integrable. -/
theorem integrable_exp_neg_abs_time {δ : ℝ} (hδ : 0 < δ) :
    Integrable fun t : ℝ => Real.exp (-δ * |t|) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact ((integrableOn_exp_mul_Iic hδ 0).congr_fun
    (fun t ht => by simp [abs_of_nonpos (show t ≤ 0 from ht)]) measurableSet_Iic).union
    ((exp_neg_integrableOn_Ioi 0 hδ).congr_fun
      (fun t ht => by simp [abs_of_pos (show (0 : ℝ) < t from ht)]) measurableSet_Ioi)

end FarTopology.InstantonClosed.Cylinder
