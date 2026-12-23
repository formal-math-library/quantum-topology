/-
Integrals over a disc in logarithmic coordinates.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.RingTheory.Complex

/-!
# Logarithmic coordinates on the punctured plane

A punctured disc is a half-cylinder. Integrals over the disc are integrals over the half-cylinder.

## Main definition

* `EmbeddedContact.discPoint`: the point of the plane with a given height and angle.

## Main result

* `EmbeddedContact.setIntegral_ball_eq_discPoint`: integrals over a disc.
-/

open Complex MeasureTheory Metric Set
open scoped Real

noncomputable section

namespace EmbeddedContact

/-- The point of the plane with the norm `exp (-2 π s)` and the argument `-2 π t`, where `z` is the
pair of `s` and `t`. -/
def discPoint (z : ℝ × ℝ) : ℂ := exp (-(2 * π * (z.1 + z.2 * I)))

theorem norm_discPoint (z : ℝ × ℝ) : ‖discPoint z‖ = Real.exp (-(2 * π * z.1)) := by
  simp [discPoint, norm_exp]

/-- The derivative of the logarithmic coordinates. -/
theorem hasFDerivAt_discPoint (z : ℝ × ℝ) : HasFDerivAt discPoint
    ((ContinuousLinearMap.mul ℝ ℂ (-(2 * π) * discPoint z)).comp
      (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)) z := by
  have h1 (w : ℂ) : HasFDerivAt (fun w => exp (-(2 * π * w)))
      (.mul ℝ ℂ (-(2 * π) * exp (-(2 * π * w)))) w := by
    refine (((hasDerivAt_id w).const_mul (2 * π : ℂ)).neg.cexp.hasFDerivAt.restrictScalars ℝ)
      |>.congr_fderiv ?_
    ext v
    simp
    all_goals ring
  have h2 : discPoint = (fun w => exp (-(2 * π * w))) ∘ equivRealProdCLM.symm :=
    funext fun z => congrArg (fun w => exp (-(2 * π * w))) (equivRealProdCLM_symm_apply z).symm
  rw [h2]
  exact (h1 _).comp z equivRealProdCLM.symm.hasFDerivAt

/-- **Integrals over a disc** in the coordinates of height and angle. -/
theorem setIntegral_ball_eq_discPoint {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℂ → F) {r : ℝ} (hr : 0 < r) (a : ℝ) : ∫ ζ in ball 0 r, g ζ =
      ∫ z in Ioi (-Real.log r / (2 * π)) ×ˢ Ico a (a + 1),
        (2 * π * ‖discPoint z‖) ^ 2 • g (discPoint z) := by
  set Q : Set (ℝ × ℝ) := Ioi (-Real.log r / (2 * π)) ×ˢ Ico a (a + 1)
  let e := measurableEquivRealProd
  let f : ℂ → ℂ := fun w => discPoint (e w)
  have hQ : MeasurableSet (e ⁻¹' Q) := e.measurable (measurableSet_Ioi.prod measurableSet_Ico)
  have hQ' (w : ℂ) : w ∈ e ⁻¹' Q ↔ -Real.log r / (2 * π) < w.re ∧ a ≤ w.im ∧ w.im < a + 1 := Iff.rfl
  have hfw (w : ℂ) : f w = exp (-(2 * π * w)) := by
    simp [f, e, discPoint]
  have hπ : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hnorm (w : ℂ) : ‖f w‖ = Real.exp (-(2 * π * w.re)) := norm_discPoint _
  have himg : f '' (e ⁻¹' Q) = ball 0 r \ {0} := by
    refine Subset.antisymm ?_ fun ζ hζ => ?_
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨?_, exp_ne_zero _⟩
      rw [mem_ball_zero_iff, hnorm, ← Real.lt_log_iff_exp_lt hr]
      have h1 := ((hQ' w).1 hw).1
      rw [div_lt_iff₀ Real.two_pi_pos] at h1
      linarith
    · obtain ⟨n, hn⟩ : ∃ n : ℤ, toIcoMod one_pos a (-(ζ.arg / (2 * π))) = -(ζ.arg / (2 * π)) - n :=
        ⟨toIcoDiv one_pos a (-(ζ.arg / (2 * π))), by rw [← self_sub_toIcoDiv_zsmul]; simp⟩
      have h1 := toIcoMod_mem_Ico one_pos a (-(ζ.arg / (2 * π)))
      rw [hn] at h1
      have h2 := norm_pos_iff.2 hζ.2
      refine ⟨⟨-Real.log ‖ζ‖ / (2 * π), -(ζ.arg / (2 * π)) - n⟩, (hQ' _).2 ⟨?_, h1⟩, ?_⟩
      · exact div_lt_div_of_pos_right
          (neg_lt_neg (Real.log_lt_log h2 (mem_ball_zero_iff.1 hζ.1))) Real.two_pi_pos
      · rw [hfw, ← exp_log hζ.2, exp_eq_exp_iff_exists_int]
        refine ⟨n, ?_⟩
        rw [exp_log hζ.2]
        have h3 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        have h4 := re_add_im (log ζ)
        rw [log_re, log_im] at h4
        rw [← h4, mk_eq_add_mul_I]
        push_cast
        field_simp
        ring
  have hinj : InjOn f (e ⁻¹' Q) := by
    intro w hw w' hw' h
    rw [hfw, hfw, exp_eq_exp_iff_exists_int] at h
    obtain ⟨n, hn⟩ := h
    have h1 : w' = w + n * I := by
      refine mul_left_cancel₀ hπ ?_
      linear_combination hn
    have h2 := ((hQ' _).1 hw).2
    have h3 := ((hQ' _).1 hw').2
    rw [h1] at h3
    simp only [add_im, mul_im, intCast_re, I_im, mul_one, intCast_im, I_re, mul_zero,
      add_zero] at h3
    have h4 : |n| < 1 := by
      rw [← Int.cast_lt (R := ℝ), Int.cast_abs, abs_lt]
      constructor <;> push_cast <;> linarith
    rw [h1, Int.abs_lt_one_iff.1 h4]
    simp
  have hf (w : ℂ) : HasFDerivAt f (.mul ℝ ℂ (-(2 * π) * f w)) w :=
    ((hasFDerivAt_discPoint (e w)).comp w equivRealProdCLM.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v => congrArg _ (equivRealProdCLM.symm_apply_apply v))
  have hdet (c : ℂ) : (ContinuousLinearMap.mul ℝ ℂ c).det = ‖c‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, ← Algebra.norm_complex_apply, Algebra.norm_apply]
    rfl
  have h1 := integral_image_eq_integral_abs_det_fderiv_smul volume hQ
    (fun w _ => (hf w).hasFDerivWithinAt) hinj g
  rw [himg] at h1
  have h2 : ∫ ζ in ball 0 r, g ζ = ∫ ζ in ball 0 r \ {0}, g ζ :=
    setIntegral_congr_set (sdiff_null_ae_eq_self (measure_singleton 0)).symm
  rw [h2, h1, ← volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    measurableEquivRealProd.measurableEmbedding _ Q]
  refine setIntegral_congr_fun hQ fun w _ => ?_
  have h3 : |(ContinuousLinearMap.mul ℝ ℂ (-(2 * π) * f w)).det| = (2 * π * ‖f w‖) ^ 2 := by
    rw [hdet, abs_sq, norm_mul, norm_neg, norm_mul, norm_real, norm_ofNat,
      Real.norm_of_nonneg Real.pi_pos.le]
  exact congrArg (· • g (f w)) h3

end EmbeddedContact
