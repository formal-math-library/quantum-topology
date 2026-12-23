/-
Nearly holomorphic functions change slowly near the centre of a disc.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.NearlyHolomorphic
import Canon.Lemmas.MeasurableRiemannMapping.UniformTransform
import Canon.Lemmas.SeibergWitten.PlaneVortex.DiscCutoff

/-!
# Nearly holomorphic functions change slowly

The difference of the values of a function at two points near the centre of a disc is bounded by
their distance, compared with the radius, and by the derivative `∂̄`: the formula of Cauchy and
Pompeiu for the function, cut off near the circle.

## Main result

* `EmbeddedContact.exists_norm_sub_centre_le`
-/

open Complex MeasureTheory Metric
open MeasurableRiemann StableMappingClass.Moduli
open scoped ContDiff Real Topology

noncomputable section

namespace EmbeddedContact

/-- A nearly holomorphic function on the unit disc changes little near the centre. -/
private theorem exists_norm_sub_zero_le : ∃ C, 0 ≤ C ∧ ∀ {f : ℂ → ℂ} {M m : ℝ},
    ContDiffOn ℝ 1 f (ball 0 1) → (∀ x ∈ ball (0 : ℂ) 1, ‖f x‖ ≤ M ∧ ‖wirtingerBar f x‖ ≤ m) →
      ∀ x, ‖x‖ ≤ 1 / 2 → ‖f x - f 0‖ ≤ C * (M * ‖x‖ + m) := by
  let β : ContDiffBump (0 : ℂ) := ⟨3 / 4, 7 / 8, by norm_num, by norm_num⟩
  let χ : ℂ → ℂ := fun ζ => (β ζ : ℂ)
  have hχ : ContDiff ℝ ∞ χ := ofRealCLM.contDiff.comp β.contDiff
  have hχc : HasCompactSupport χ :=
    β.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero
  have hχs : tsupport χ ⊆ closedBall 0 (7 / 8) := (closure_mono fun ζ (h : (β ζ : ℂ) ≠ 0) =>
    show β ζ ≠ 0 from fun h0 => h (by rw [h0, ofReal_zero])).trans β.tsupport_eq.subset
  obtain ⟨N, hN⟩ := (contDiff_wirtinger hχ).2.continuous.bounded_above_of_compact_support
    (hasCompactSupport_wirtinger hχc).2
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0)
  have hk := kernelBound_nonneg 1
  refine ⟨π⁻¹ * (16 * N * π + 2 * kernelBound 1), by positivity, fun {f M m} hf h x hx => ?_⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans (h 0 (mem_ball_self one_pos)).1
  have hm : 0 ≤ m := (norm_nonneg _).trans (h 0 (mem_ball_self one_pos)).2
  have h78 : closedBall (0 : ℂ) (7 / 8) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hfd : ∀ ζ ∈ ball (0 : ℂ) 1, ContDiffAt ℝ 1 f ζ := fun ζ hζ =>
    hf.contDiffAt (isOpen_ball.mem_nhds hζ)
  let φ : ℂ → ℂ := fun y => χ y * f y
  have hφs : tsupport φ ⊆ closedBall 0 (7 / 8) := tsupport_mul_subset_left.trans hχs
  have hφ : ContDiff ℝ 1 φ := contMDiff_iff_contDiff.1 (contMDiff_of_tsupport fun ζ hζ =>
    ((hχ.of_le (by simp)).contDiffAt.mul (hfd ζ (h78 (hφs hζ)))).contMDiffAt)
  have hφc : HasCompactSupport φ := hχc.mul_right
  have hφ1 : ∀ y, ‖y‖ ≤ 3 / 4 → χ y = 1 := fun y hy => by
    simp [χ, β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy)]
  have hg : Continuous (wirtingerBar φ) := by
    have hd := hφ.continuous_fderiv one_ne_zero
    exact ((hd.clm_apply continuous_const).add
      (continuous_const.mul (hd.clm_apply continuous_const))).div_const 2
  have hg0 : ∀ y ∉ closedBall (0 : ℂ) 1, wirtingerBar φ y = 0 := fun y hy =>
    (wirtinger_of_notMem_tsupport fun h => hy (ball_subset_closedBall (h78 (hφs h)))).2
  have e (y : ℂ) (hy : ‖y‖ ≤ 1 / 2) : f y = (π : ℂ)⁻¹ * ∫ z, wirtingerBar φ z / (y - z) := by
    rw [← cauchyTransform_apply, cauchyTransform_wirtingerBar hφ hφc]
    simp [φ, hφ1 y (by linarith)]
  rw [e x hx, e 0 (by simp), ← mul_sub, ← integral_sub (integrable_div_sub hg hg0 x)
    (integrable_div_sub hg hg0 0), norm_mul, norm_inv, norm_real, Real.norm_of_nonneg
      Real.pi_pos.le, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall 0 1) fun y hy => by
    simp [hg0 y hy]]
  have hx' := setIntegral_norm_inv_sub_le 1 x
  have h0' := setIntegral_norm_inv_sub_le 1 0
  have hone : IntegrableOn (fun _ : ℂ => 16 * N * M * ‖x‖) (closedBall 0 1) :=
    integrableOn_const measure_closedBall_lt_top.ne
  have hi : IntegrableOn (fun y => m * (‖(y - x)⁻¹‖ + ‖(y - 0)⁻¹‖)) (closedBall 0 1) :=
    (hx'.1.add h0'.1).const_mul m
  refine (norm_integral_le_of_norm_le (g := fun y => 16 * N * M * ‖x‖ +
    m * (‖(y - x)⁻¹‖ + ‖(y - 0)⁻¹‖)) (hone.add hi)
      (ae_restrict_of_forall_mem measurableSet_closedBall fun y _ => ?_)).trans ?_
  · rw [← mul_one_div, ← mul_one_div (wirtingerBar φ y), ← mul_sub, norm_mul]
    have h1 : ‖1 / (x - y) - 1 / (0 - y)‖ ≤ ‖(y - x)⁻¹‖ + ‖(y - 0)⁻¹‖ := by
      refine (norm_sub_le _ _).trans_eq ?_
      simp only [one_div, norm_inv, norm_sub_rev]
    by_cases hy : y ∈ ball (0 : ℂ) 1
    swap
    · rw [(wirtinger_of_notMem_tsupport fun h => hy (h78 (hφs h))).2, norm_zero, zero_mul]
      positivity
    rw [(wirtinger_mul (hχ.differentiable (by simp) y)
      ((hfd y hy).differentiableAt one_ne_zero)).2]
    have hχy : ‖χ y‖ ≤ 1 := by
      rw [norm_real, Real.norm_of_nonneg β.nonneg]
      exact β.le_one
    have hb : ‖χ y * wirtingerBar f y‖ ≤ m :=
      (norm_mul _ _).trans_le ((mul_le_of_le_one_left (norm_nonneg _) hχy).trans (h y hy).2)
    rcases lt_or_ge ‖y‖ (3 / 4) with h34 | h34
    · have h2 : wirtingerBar χ y = 0 := by
        have h3 : χ =ᶠ[𝓝 y] fun _ => 1 := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h34)] with z hz using
            hφ1 z (mem_ball_zero_iff.1 hz).le
        simp [wirtingerBar, h3.fderiv_eq]
      rw [h2, zero_mul, zero_add]
      exact (mul_le_mul hb h1 (norm_nonneg _) hm).trans (le_add_of_nonneg_left (by positivity))
    · have hy0 : y ≠ 0 := norm_pos_iff.1 (by linarith)
      have h2 : 1 / 4 ≤ ‖x - y‖ := by
        have := norm_sub_norm_le y x
        rw [norm_sub_rev] at this
        linarith
      have h3 : ‖1 / (x - y) - 1 / (0 - y)‖ ≤ 16 * ‖x‖ := by
        have h4 : 1 / (x - y) - 1 / (0 - y) = x / ((x - y) * y) := by
          have : x - y ≠ 0 := norm_pos_iff.1 (by linarith)
          rw [zero_sub]
          field_simp
          ring
        rw [h4, norm_div, norm_mul, div_le_iff₀ (by positivity)]
        have h5 : 1 / 4 * (3 / 4) ≤ ‖x - y‖ * ‖y‖ := mul_le_mul h2 h34 (by norm_num) (by linarith)
        nlinarith [norm_nonneg x]
      refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)).trans ?_
      rw [add_mul]
      refine add_le_add ?_ (mul_le_mul hb h1 (norm_nonneg _) hm)
      refine (mul_le_mul ((norm_mul _ _).trans_le (mul_le_mul (hN y) (h y hy).1 (norm_nonneg _)
        hN0)) h3 (norm_nonneg _) (by positivity)).trans_eq ?_
      ring
  · rw [integral_add hone hi, setIntegral_const, smul_eq_mul, integral_const_mul,
      integral_add hx'.1 h0'.1]
    have hvol : volume.real (closedBall (0 : ℂ) 1) = π := by
      simp [Measure.real, Complex.volume_closedBall]
    rw [hvol]
    have h1 := mul_le_mul_of_nonneg_left (add_le_add hx'.2 h0'.2) hm
    have h2 : 0 ≤ 16 * N * π * m := by positivity
    have h3 : 0 ≤ kernelBound 1 * (M * ‖x‖) := by positivity
    linarith

/-- **Nearly holomorphic functions change slowly** near the centre of a disc. -/
theorem exists_norm_sub_centre_le : ∃ C, 0 ≤ C ∧ ∀ {f : ℂ → ℂ} {ζ c : ℂ} {t M m : ℝ}, 0 < t →
    ContDiffOn ℝ 1 f (ball ζ t) →
    (∀ x ∈ ball ζ t, ‖f x - c‖ ≤ M ∧ ‖wirtingerBar f x‖ ≤ m) →
      ∀ x, ‖x - ζ‖ ≤ t / 2 → ‖f x - f ζ‖ ≤ C * (M * (‖x - ζ‖ / t) + t * m) := by
  obtain ⟨C, hC, h⟩ := exists_norm_sub_zero_le
  refine ⟨C, hC, fun {f ζ c t M m} ht hf hfM x hx => ?_⟩
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  let g : ℂ → ℂ := fun y => ζ + t * y
  have hg (y : ℂ) (hy : y ∈ ball (0 : ℂ) 1) : g y ∈ ball ζ t := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg ht.le]
    exact mul_lt_of_lt_one_right ht (mem_ball_zero_iff.1 hy)
  have hgd : ContDiff ℝ 1 g := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hF := h (f := fun y => f (g y) - c) (M := M) (m := t * m)
    ((hf.comp hgd.contDiffOn hg).sub contDiffOn_const) (fun y hy => ⟨(hfM _ (hg y hy)).1, ?_⟩)
    ((x - ζ) / t) ?_
  · have e1 : g ((x - ζ) / t) = x := by
      simp only [g]
      rw [mul_div_cancel₀ _ ht', add_sub_cancel]
    have e2 : g 0 = ζ := by simp [g]
    rw [e1, e2, sub_sub_sub_cancel_right, norm_div, norm_real, Real.norm_of_nonneg ht.le] at hF
    exact hF
  · have e1 : wirtingerBar (fun y => f (g y) - c) y = wirtingerBar (f ∘ g) y := by
      simp only [wirtingerBar, fderiv_sub_const]
      rfl
    have e2 : deriv g y = t :=
      ((((hasDerivAt_id y).const_mul (t : ℂ)).const_add ζ).deriv).trans (mul_one _)
    rw [e1, (wirtinger_comp_holomorphic ((hf.contDiffAt (isOpen_ball.mem_nhds
      (hg y hy))).differentiableAt one_ne_zero) (by fun_prop)).2, e2, conj_ofReal, norm_mul,
      norm_real, Real.norm_of_nonneg ht.le, mul_comm]
    exact mul_le_mul_of_nonneg_left (hfM _ (hg y hy)).2 ht.le
  · rw [norm_div, norm_real, Real.norm_of_nonneg ht.le, div_le_iff₀ ht]
    linarith

end EmbeddedContact
