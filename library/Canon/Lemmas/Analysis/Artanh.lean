/-
Derivative and limits of the inverse hyperbolic tangent.
-/
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The inverse hyperbolic tangent

The inverse hyperbolic tangent is odd and smooth with a positive derivative between `-1` and `1`,
and it tends to infinity at `1`.
-/

open Filter Set Topology
open scoped ContDiff

namespace Real

/-- The inverse hyperbolic tangent is odd. -/
theorem artanh_neg_eq {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : artanh (-x) = -artanh x := by
  obtain ⟨y, -, rfl⟩ := tanh_surjOn hx
  rw [← tanh_neg, artanh_tanh, artanh_tanh]

/-- The inverse hyperbolic tangent is smooth. -/
theorem contDiffAt_artanh {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n artanh x := by
  have h1 : 0 < 1 + x := by linarith [hx.1]
  have h2 : 0 < 1 - x := by linarith [hx.2]
  have h3 : ContDiffAt ℝ n (fun x : ℝ => 1 / 2 * log ((1 + x) / (1 - x))) x :=
    contDiffAt_const.mul (ContDiffAt.log (by fun_prop (disch := exact h2.ne')) (div_pos h1 h2).ne')
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    using artanh_eq_half_log (Ioo_subset_Icc_self hy)

/-- The derivative of the inverse hyperbolic tangent. -/
theorem hasDerivAt_artanh {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt artanh (1 - x ^ 2)⁻¹ x := by
  have h1 : 0 < 1 + x := by linarith [hx.1]
  have h2 : 0 < 1 - x := by linarith [hx.2]
  have h3 : HasDerivAt (fun x : ℝ => 1 / 2 * log ((1 + x) / (1 - x))) (1 - x ^ 2)⁻¹ x := by
    have h4 := ((((hasDerivAt_id x).const_add 1).div ((hasDerivAt_id x).const_sub 1) h2.ne').log
      (div_pos h1 h2).ne').const_mul (1 / 2)
    refine h4.congr_deriv ?_
    have h5 : 1 - x ^ 2 ≠ 0 := by nlinarith
    simp
    field_simp
    ring
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    using artanh_eq_half_log (Ioo_subset_Icc_self hy)

/-- The inverse hyperbolic tangent tends to infinity at one. -/
theorem tendsto_artanh_atTop : Tendsto artanh (𝓝[<] 1) atTop := by
  refine tendsto_atTop.2 fun y => ?_
  have h1 : tanh y ∈ Ioo (-1 : ℝ) 1 := tanh_bijOn.mapsTo (mem_univ y)
  filter_upwards [Ioo_mem_nhdsLT h1.2] with x hx
  rw [← artanh_tanh y]
  exact (artanh_le_artanh_iff h1 ⟨h1.1.trans hx.1, hx.2⟩).2 hx.1.le

end Real
