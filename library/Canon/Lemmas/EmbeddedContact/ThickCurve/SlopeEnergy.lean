/-
The energy of the slope of nearly positive forms over a disc.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.NearlyPositive
import Canon.Lemmas.EmbeddedContact.ThickCurve.StripForm
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The energy of the slope

A closed two-form over a disc is nearly positive and lies near a horizontal disc. Then the integral
of its horizontal part over a smaller disc is small: it is an integral of the mixed part against the
derivative of a cut-off function.

## Main result

* `EmbeddedContact.IsStripForm.exists_setIntegral_energy_le`: this bound.
-/

open Complex MeasureTheory Metric Set

noncomputable section

namespace EmbeddedContact

namespace IsStripForm

/-- A cut-off function for each scale. -/
private theorem exists_cutoff : ∃ M : ℝ, 0 ≤ M ∧ ∀ {t : ℝ}, 0 < t → ∃ χ : ℂ → ℝ, ContDiff ℝ 1 χ ∧
    HasCompactSupport χ ∧ tsupport χ ⊆ ball 0 (2 * t) ∧ (∀ w, 0 ≤ χ w ∧ χ w ≤ 1) ∧
      (∀ w ∈ ball 0 (3 / 2 * t), χ w = 1) ∧ ∀ w v, |fderiv ℝ χ w v| ≤ M / t * ‖v‖ := by
  let β : ContDiffBump (0 : ℂ) := ⟨3 / 2, 7 / 4, by norm_num, by norm_num⟩
  obtain ⟨M, hM⟩ := (β.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((β.contDiff (n := 1)).continuous_fderiv one_ne_zero)
  refine ⟨M, (norm_nonneg _).trans (hM 0), fun {t} ht => ⟨fun w => β (t⁻¹ • w), ?_, ?_, ?_,
    fun w => ⟨β.nonneg, β.le_one⟩, fun w hw => ?_, fun w v => ?_⟩⟩
  · exact β.contDiff.comp (contDiff_const_smul t⁻¹)
  · exact β.hasCompactSupport.comp_smul (inv_ne_zero ht.ne')
  · refine (closure_minimal (fun w hw => ?_) isClosed_closedBall).trans
      (closedBall_subset_ball (by linarith : 7 / 4 * t < 2 * t))
    have h1 : t⁻¹ • w ∈ ball (0 : ℂ) (7 / 4) := by
      rw [← β.support_eq]
      exact hw
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg ht.le, inv_mul_lt_iff₀ ht] at h1
    rw [mem_closedBall_zero_iff]
    linarith
  · refine β.one_of_mem_closedBall ?_
    rw [mem_ball_zero_iff] at hw
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg ht.le, inv_mul_le_iff₀ ht]
    change ‖w‖ ≤ t * (3 / 2)
    linarith
  · rw [fderiv_comp_smul]
    change |t⁻¹ * fderiv ℝ β (t⁻¹ • w) v| ≤ _
    rw [abs_mul, abs_of_pos (inv_pos.2 ht), div_mul_eq_mul_div, ← inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_left ((fderiv ℝ β (t⁻¹ • w)).le_of_opNorm_le (hM _) v)
      (inv_pos.2 ht).le

/-- **The energy of the slope** of a nearly positive form is small if the form is near a horizontal
disc. -/
theorem exists_setIntegral_energy_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {r δ : ℝ} {e : ℂ × ℂ → ℝ} {c : ℂ} {t A l : ℝ},
      IsStripForm τ r δ → 0 < t → 2 * t < r → 0 < l → IntegrableOn e (ball 0 (2 * t) ×ˢ univ) →
      (∀ p : ℂ × ℂ, ‖p.1‖ < 2 * t → IsNearlyPositive (τ p) (e p)) →
      (∀ p : ℂ × ℂ, ‖p.1‖ < 2 * t → A < ‖p.2 - c‖ → τ p = 0 ∧ e p = 0) →
        ∫ p in ball 0 (3 / 2 * t) ×ˢ univ, (τ p ![(1, 0), (I, 0)] + e p) ≤
          C / t * (A * l * (∫ p in ball 0 (2 * t) ×ˢ univ, (τ p ![(1, 0), (I, 0)] + e p)) +
            l⁻¹ * (∫ p in ball 0 (2 * t) ×ˢ univ, ‖p.2 - c‖ * (τ p ![(0, 1), (0, I)] + e p)) +
            A * ∫ p in ball 0 (2 * t) ×ˢ univ, e p) + ∫ p in ball 0 (2 * t) ×ˢ univ, e p := by
  obtain ⟨M, hM, hcut⟩ := exists_cutoff
  refine ⟨2 * M, by positivity, fun {τ r δ e c t A l} hτ ht htr hl he hp hA => ?_⟩
  obtain ⟨χ, hχ, hχc, hχs, hχ01, hχ1, hχd⟩ := hcut ht
  set D := ball (0 : ℂ) (2 * t) ×ˢ (univ : Set ℂ) with hD
  have hDm : MeasurableSet D := measurableSet_ball.prod .univ
  have hmem {p : ℂ × ℂ} (h : p ∈ D) : ‖p.1‖ < 2 * t := mem_ball_zero_iff.1 h.1
  have hμ : IntegrableOn (fun p => τ p ![(0, 1), (0, I)] + e p) D :=
    (hτ.integrableOn_apply htr _ _).add he
  have hν : IntegrableOn (fun p => τ p ![(1, 0), (I, 0)] + e p) D :=
    (hτ.integrableOn_apply htr _ _).add he
  have hX : IntegrableOn (fun p => ‖p.2 - c‖ * (τ p ![(0, 1), (0, I)] + e p)) D := by
    refine (hμ.norm.const_mul A).mono' ((by fun_prop : AEStronglyMeasurable
      (fun p : ℂ × ℂ => ‖p.2 - c‖) (volume.restrict D)).mul hμ.aestronglyMeasurable)
      ((ae_restrict_iff' hDm).2 (.of_forall fun p h => ?_))
    rw [norm_mul, norm_norm]
    rcases lt_or_ge A ‖p.2 - c‖ with h1 | h1
    · obtain ⟨h2, h3⟩ := hA p (hmem h) h1
      simp [h2, h3]
    · exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have h0 {p : ℂ × ℂ} (h : p ∉ D) : χ p.1 = 0 :=
    image_eq_zero_of_notMem_tsupport fun h' => h ⟨hχs h', mem_univ _⟩
  have hb {f : ℂ × ℂ → ℝ} (hf : IntegrableOn f D volume) :
      IntegrableOn (fun p => χ p.1 * f p) D volume :=
    Integrable.bdd_mul hf (c := 1) (hχ.continuous.comp continuous_fst).aestronglyMeasurable
      (.of_forall fun p => by rw [Real.norm_of_nonneg (hχ01 _).1]; exact (hχ01 _).2)
  have hD1 : ball (0 : ℂ) (3 / 2 * t) ×ˢ (univ : Set ℂ) ⊆ D :=
    prod_mono (ball_subset_ball (by linarith)) subset_rfl
  -- the cut-off function
  have h1 : ∫ p in ball 0 (3 / 2 * t) ×ˢ univ, (τ p ![(1, 0), (I, 0)] + e p) ≤
      ∫ p in D, χ p.1 * (τ p ![(1, 0), (I, 0)] + e p) := by
    rw [setIntegral_congr_fun (g := fun p => χ p.1 * (τ p ![(1, 0), (I, 0)] + e p))
      (measurableSet_ball.prod .univ) fun p h => by simp only [hχ1 p.1 h.1, one_mul]]
    exact setIntegral_mono_set (hb hν) ((ae_restrict_iff' hDm).2 (.of_forall fun p h =>
      mul_nonneg (hχ01 _).1 (hp p (hmem h)).horizontal_nonneg)) hD1.eventuallyLE
  have h2 : ∫ p in D, χ p.1 * (τ p ![(1, 0), (I, 0)] + e p) =
      (∫ p in D, χ p.1 * τ p ![(1, 0), (I, 0)]) + ∫ p in D, χ p.1 * e p := by
    simp only [mul_add]
    exact integral_add (hb (hτ.integrableOn_apply htr _ _)) (hb he)
  have h3 : ∫ p in D, χ p.1 * e p ≤ ∫ p in D, e p :=
    setIntegral_mono_on (hb he) he hDm fun p h =>
      mul_le_of_le_one_left (hp p (hmem h)).nonneg (hχ01 _).2
  have h4 : ∫ p in D, χ p.1 * τ p ![(1, 0), (I, 0)] = ∫ p in D, (p.2 - c).re *
      (fderiv ℝ χ p.1 I * τ p ![(1, 0), (0, 1)] - fderiv ℝ χ p.1 1 * τ p ![(I, 0), (0, 1)]) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p h => by rw [h0 h, zero_mul],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun p h => ?_]
    · exact hτ.integral_energy_eq hχ (hχs.trans (ball_subset_ball htr.le)) hχc c
    · rw [fderiv_of_notMem_tsupport ℝ fun h' => h ⟨hχs h', mem_univ _⟩]
      simp
  have h5 : ∫ p in D, (p.2 - c).re * (fderiv ℝ χ p.1 I * τ p ![(1, 0), (0, 1)] -
      fderiv ℝ χ p.1 1 * τ p ![(I, 0), (0, 1)]) ≤ ∫ p in D, 2 * M / t *
        (A * l * (τ p ![(1, 0), (I, 0)] + e p) +
          l⁻¹ * (‖p.2 - c‖ * (τ p ![(0, 1), (0, I)] + e p)) + A * e p) := by
    refine (Real.le_norm_self _).trans (norm_integral_le_of_norm_le ((((hν.const_mul _).add
      (hX.const_mul _)).add (he.const_mul _)).const_mul _) ((ae_restrict_iff' hDm).2
        (.of_forall fun p h => ?_)))
    rcases lt_or_ge A ‖p.2 - c‖ with h6 | h6
    · obtain ⟨h7, h8⟩ := hA p (hmem h) h6
      simp [h7, h8]
    have hP := hp p (hmem h)
    have h7 (v : ℂ) (hv : ‖v‖ = 1) : |fderiv ℝ χ p.1 v| ≤ M / t := by
      simpa [hv] using hχd p.1 v
    set Y := l * (τ p ![(1, 0), (I, 0)] + e p) + l⁻¹ * (τ p ![(0, 1), (0, I)] + e p) + e p with hY
    have h8 : |fderiv ℝ χ p.1 I * τ p ![(1, 0), (0, 1)] -
        fderiv ℝ χ p.1 1 * τ p ![(I, 0), (0, 1)]| ≤ M / t * Y + M / t * Y := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
      · exact mul_le_mul (h7 I norm_I) (hP.abs_mixed_le (.inl rfl) hl) (abs_nonneg _)
          (by positivity)
      · exact mul_le_mul (h7 1 norm_one) (hP.abs_mixed_le (.inr rfl) hl) (abs_nonneg _)
          (by positivity)
    have h9 := mul_le_mul_of_nonneg_right h6 (mul_nonneg hl.le hP.horizontal_nonneg)
    have h10 := mul_le_mul_of_nonneg_right h6 hP.nonneg
    rw [norm_mul]
    refine (mul_le_mul (Complex.abs_re_le_norm _) h8 (abs_nonneg _) (norm_nonneg _)).trans ?_
    calc ‖p.2 - c‖ * (M / t * Y + M / t * Y) = 2 * M / t * (‖p.2 - c‖ * Y) := by ring
      _ ≤ _ := by
        gcongr
        rw [hY]
        linarith
  have h6 := (integral_add ((hν.const_mul (A * l)).add (hX.const_mul l⁻¹)) (he.const_mul A)).trans
    (congrArg (· + _) (integral_add (hν.const_mul (A * l)) (hX.const_mul l⁻¹)))
  rw [integral_const_mul, integral_const_mul, integral_const_mul] at h6
  rw [integral_const_mul] at h5
  refine h1.trans (h2.trans_le (add_le_add (h4.trans_le (h5.trans_eq ?_)) h3))
  exact congrArg _ h6

end IsStripForm

end EmbeddedContact
