/-
A sheet of the surface of genus two over the disc.
-/
import Canon.Lemmas.BorderedFloer.GenusTwo.Diagram

/-!
# A sheet over the disc

The disc whose boundary contains the branch points is embedded in the surface by a square root of
the polynomial.  In the chart at the puncture it is a half disc.

## Main definitions

* `BorderedFloer.GenusTwo.sheet`: the embedding.

## Main results

* `BorderedFloer.GenusTwo.endChart_sheet`: the sheet in the chart at the puncture.
-/

open Set FloerAnalysis.Diag.Hyperelliptic Complex HeegaardFloer Metric
open scoped Manifold Real

noncomputable section

namespace BorderedFloer.GenusTwo

/-- A square root of the polynomial. -/
def sheetRoot (v : ℂ) : ℂ := 8 / 13 * (csqrt v * ∏ j, csqrt (1 - pole j * v))

theorem sheetRoot_sq (v : ℂ) : sheetRoot v ^ 2 = poly v := by
  rw [sheetRoot, mul_pow, mul_pow, prod_csqrt_sq, csqrt_sq, poly]

/-- The sheet. -/
def sheet (v : ℂ) : Surf := pt v (sheetRoot v)

theorem sheet_injective : Function.Injective sheet := fun v w e =>
  ((pt_eq_pt_iff (sheetRoot_sq v) (sheetRoot_sq w)).1 e).1

theorem sheet_zero : sheet 0 = puncture := by
  rw [sheet, puncture, sheetRoot, csqrt_eq_zero_iff.2 rfl, zero_mul, mul_zero]

theorem continuousOn_sheet : ContinuousOn sheet disc := by
  refine continuousOn_pt continuousOn_id (continuousOn_const.mul (ContinuousOn.mul
    (fun v hv => ContinuousAt.continuousWithinAt (continuousAt_csqrt ?_))
    (continuousOn_finsetProd _ fun j _ v hv => ContinuousAt.continuousWithinAt
      (ContinuousAt.comp (continuousAt_csqrt ?_) (by fun_prop))))) fun v _ => sheetRoot_sq v
  · by_cases h0 : v = 0
    · exact Or.inr h0
    · exact Or.inl (mem_slitPlane_of_mem_disc hv h0)
  · by_cases h : v = tip j
    · exact Or.inr (by rw [h, pole_mul_tip, sub_self])
    · exact Or.inl (one_sub_mem_slitPlane hv h)

theorem mdifferentiableOn_sheet :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) sheet (ball (I / 2) (1 / 2)) := by
  refine mdifferentiableOn_pt isOpen_ball differentiableOn_id (fun v hv => ?_)
    fun v _ => sheetRoot_sq v
  have h1 : v ∈ disc := ball_subset_closedBall hv
  rw [mem_ball_iff] at hv
  have h2 : v ≠ 0 := fun h => by simp [h] at hv
  have h3 : ∀ j, v ≠ tip j := fun j h => hv.ne (h ▸ normSq_tip j)
  refine DifferentiableAt.differentiableWithinAt (((differentiableAt_csqrt
    (mem_slitPlane_of_mem_disc h1 h2)).mul
      (DifferentiableAt.fun_finsetProd fun j _ => ?_)).const_mul _)
  exact DifferentiableAt.comp v (differentiableAt_csqrt (one_sub_mem_slitPlane h1 (h3 j)))
    (by fun_prop)

/-- The principal square root in polar coordinates. -/
theorem csqrt_eq (v : ℂ) : csqrt v = ‖csqrt v‖ * exp ((v.arg / 2 : ℝ) * I) := by
  rcases eq_or_ne v 0 with rfl | h0
  · rw [csqrt_eq_zero_iff.2 rfl, norm_zero, ofReal_zero, zero_mul]
  have him : (log v * 2⁻¹).im = v.arg / 2 := by
    rw [← div_eq_mul_inv, div_ofNat_im, log_im]
  rw [csqrt, cpow_def_of_ne_zero h0, norm_exp, ofReal_exp, ← exp_add, ← him, re_add_im]

/-- **The sheet in the chart** at the puncture. -/
theorem endChart_sheet {v : ℂ} (hv : ‖v‖ < 1 / 100) : sheet v ∈ endChart.source ∧
    endChart (sheet v) = ‖endChart (sheet v)‖ * exp ((v.arg / 2 - π : ℝ) * I) := by
  have hz2 : (-(10 * csqrt v) / 10) ^ 2 = v := by
    rw [neg_div, mul_div_cancel_left₀ _ (by norm_num), neg_sq, csqrt_sq]
  have hz : -(10 * csqrt v) ∈ ball (0 : ℂ) 1 := by
    have h := congrArg norm (csqrt_sq v)
    rw [norm_pow] at h
    rw [mem_ball_zero_iff, norm_neg, norm_mul, Complex.norm_ofNat]
    nlinarith [norm_nonneg (csqrt v)]
  have e : endMap (-(10 * csqrt v)) = sheet v := by
    rw [endMap, hz2, sheet, sheetRoot, neg_div, mul_div_cancel_left₀ _ (by norm_num), neg_mul,
      mul_neg, neg_neg]
  have e' : endChart (sheet v) = -(10 * csqrt v) := by rw [← e, endChart_spec.2.2.2.1 _ hz]
  refine ⟨endChart_spec.1 ▸ ⟨_, hz, e⟩, ?_⟩
  rw [e', norm_neg, norm_mul, Complex.norm_ofNat, ofReal_sub, sub_mul, exp_sub, exp_pi_mul_I,
    div_neg, div_one, mul_neg, neg_inj, ofReal_mul, ofReal_ofNat, mul_assoc]
  congr 1
  exact csqrt_eq v

end BorderedFloer.GenusTwo

end
