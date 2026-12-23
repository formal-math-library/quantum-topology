/-
The energy of weak curves with a weight.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.Isoperimetric

/-!
# The energy of weak curves

The standard symplectic form is positive on complex lines, and Stokes' theorem bounds the energy of
a weak curve with a weight by an integral over the derivative of the weight.

## Main results

* `EmbeddedContact.IsNearlyStandard.sq_norm_le`: the slope of complex lines.
* `EmbeddedContact.exists_abs_setIntegral_le`: the isoperimetric inequality on annuli.
* `EmbeddedContact.IsWeakCurve.setIntegral_mul_sum_le`: the energy with a weight.
-/

open Complex MeasureTheory Metric Real Set
open scoped ContDiff

namespace EmbeddedContact

variable {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K R : ℝ} {N : ℕ} {y : ℂ → Fin N → ℂ}
  {y' : ℂ → Fin N → ℂ →L[ℝ] ℂ} {U : Set (ℂ × ℂ)} {p : ℂ × ℂ}

/-- The standard symplectic form is positive on complex lines. -/
theorem IsNearlyStandard.le_im_add_im (hK : IsNearlyStandard J K U) (hp : p ∈ U)
    (hv : ∀ z, J p (0, z) = (0, I * z)) (u : ℂ × ℂ) :
    (‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) / 2 ≤ (u.1.re * (J p u).1.im - (J p u).1.re * u.1.im) +
      (u.2.re * (J p u).2.im - (J p u).2.re * u.2.im) := by
  obtain ⟨v, w⟩ := u
  have h1 : J p (v, w) = J p (v, 0) + (0, I * w) := by
    rw [← hv, ← map_add]
    simp
  have h2 := hK.norm_sub_smul_le p hp (v, 0)
  set a := (J p (v, 0)).1 - I * v with ha
  set c := (J p (v, 0)).2 with hc
  have h3 : ‖a‖ ≤ ‖v‖ / 8 := (norm_fst_le (J p (v, 0) - I • (v, (0 : ℂ)))).trans (by simpa using h2)
  have h4 : ‖c‖ ≤ ‖v‖ / 8 := by
    refine le_trans ?_ ((norm_snd_le (J p (v, 0) - I • (v, (0 : ℂ)))).trans (by simpa using h2))
    simp [hc]
  have h5 : (J p (v, w)).1 = a + I * v := by simp [h1, ha]
  have h6 : (J p (v, w)).2 = c + I * w := by simp [h1, hc]
  have h7 (v a : ℂ) : -(‖v‖ * ‖a‖) ≤ v.re * a.im - a.re * v.im := by
    have h8 : v.re * a.im - a.re * v.im = (starRingEnd ℂ v * a).im := by
      simp
      ring
    rw [h8, ← norm_conj v, ← norm_mul]
    exact neg_le_of_abs_le (abs_im_le_norm _)
  have h8 := h7 v a
  have h9 := h7 w c
  have h10 : ‖v‖ ^ 2 = v.re * v.re + v.im * v.im := by rw [Complex.sq_norm, normSq_apply]
  have h11 : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by rw [Complex.sq_norm, normSq_apply]
  rw [h5, h6]
  simp only [add_re, add_im, mul_re, mul_im, I_re, I_im, zero_mul, one_mul, zero_sub, zero_add]
  have h12 : ‖v‖ * ‖a‖ ≤ ‖v‖ ^ 2 / 8 := by nlinarith [norm_nonneg v]
  have h13 : ‖w‖ * ‖c‖ ≤ (‖v‖ ^ 2 + ‖w‖ ^ 2) / 16 := by
    nlinarith [norm_nonneg v, norm_nonneg w, sq_nonneg (‖v‖ - ‖w‖)]
  nlinarith [sq_nonneg ‖v‖, sq_nonneg ‖w‖]

/-- The slope of a complex line is controlled by its symplectic area. -/
theorem IsNearlyStandard.sq_norm_le (hK : IsNearlyStandard J K U) (hp : p ∈ U)
    (hv : ∀ z, J p (0, z) = (0, I * z)) {A : ℂ →L[ℝ] ℂ}
    (hA : ∀ v, (J p (v, A v)).2 = A (J p (v, A v)).1) :
    ‖A‖ ^ 2 ≤ 9 * ((A 1).re * (A I).im - (A I).re * (A 1).im + 1) := by
  have h1 (v : ℂ) : A v = v.re • A 1 + v.im • A I := by
    conv_lhs => rw [← re_add_im v]
    rw [map_add, ← mul_one (v.re : ℂ), ← real_smul, ← real_smul, map_smul, map_smul]
  have h2 (v : ℂ) : ‖(J p (v, A v)).1 - I * v‖ ≤ ‖v‖ / 8 := by
    have h3 := hK.norm_sub_smul_le p hp (v, 0)
    have h4 : J p (v, A v) = J p (v, 0) + (0, I * A v) := by
      rw [← hv, ← map_add]
      simp
    rw [h4]
    exact (norm_fst_le (J p (v, 0) - I • (v, (0 : ℂ)))).trans (by simpa using h3)
      |>.trans' (by simp)
  set D := (A 1).re * (A I).im - (A I).re * (A 1).im + 1 with hD
  have h3 := hK.le_im_add_im hp hv (1, A 1)
  have h4 := hK.le_im_add_im hp hv (I, A I)
  have h5 := h2 1
  have h6 := h2 I
  rw [hA] at h3 h4
  set v₁ := (J p (1, A 1)).1
  set v₂ := (J p (I, A I)).1
  have h7 : (1 + ‖A 1‖ ^ 2) / 2 ≤ v₁.im * D := by
    rw [h1 v₁] at h3
    simp only [norm_one, one_pow, one_re, one_im, mul_zero, sub_zero, one_mul, add_re, add_im,
      real_smul, re_ofReal_mul, im_ofReal_mul] at h3
    rw [hD]
    linarith
  have h8 : (1 + ‖A I‖ ^ 2) / 2 ≤ -v₂.re * D := by
    rw [h1 v₂] at h4
    simp only [norm_I, one_pow, I_re, I_im, zero_mul, mul_one, zero_sub, add_re, add_im,
      real_smul, re_ofReal_mul, im_ofReal_mul] at h4
    rw [hD]
    linarith
  have h9 : |v₁.im - 1| ≤ 1 / 8 := by
    have h12 := (abs_im_le_norm (v₁ - I * 1)).trans h5
    simpa using h12
  have h10 : |v₂.re + 1| ≤ 1 / 8 := by
    have h12 := (abs_re_le_norm (v₂ - I * I)).trans h6
    simpa using h12
  have h11 : ‖A‖ ≤ ‖A 1‖ + ‖A I‖ := by
    refine A.opNorm_le_bound (by positivity) fun v => ?_
    rw [h1 v]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, add_mul, mul_comm, mul_comm ‖v.im‖]
    gcongr
    · exact abs_re_le_norm v
    · exact abs_im_le_norm v
  rw [abs_le] at h9 h10
  have h12 : 0 < D := by
    by_contra h13
    nlinarith [sq_nonneg ‖A 1‖]
  have h13 : ‖A 1‖ ^ 2 ≤ 9 / 4 * D := by nlinarith
  have h14 : ‖A I‖ ^ 2 ≤ 9 / 4 * D := by nlinarith
  calc ‖A‖ ^ 2 ≤ (‖A 1‖ + ‖A I‖) ^ 2 := by gcongr
    _ ≤ 9 * D := by nlinarith [sq_nonneg (‖A 1‖ - ‖A I‖)]

/-- **The isoperimetric inequality** on annuli. -/
theorem exists_abs_setIntegral_le (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {R : ℝ} {y : ℂ → Fin N → ℂ} {y' : ℂ → Fin N → ℂ →L[ℝ] ℂ},
      IsWeakCurve J R y y' → ∀ {x₀ : ℂ} {r : ℝ}, ball x₀ r ⊆ ball 0 2 → ∀ w : ℝ → ℝ,
        Continuous w → |∫ x in ball x₀ r, w ‖x - x₀‖ *
            ∑ i, (y x i).re * (y' x i ((x - x₀) * I)).im| ≤
          C * ∫ x in ball x₀ r, |w ‖x - x₀‖| * ‖x - x₀‖ ^ 2 * ∑ i, ‖y' x i‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_isoperimetric N
  refine ⟨C, hC0, fun {J R y y'} h {x₀ r} hr w hw => ?_⟩
  have h0 {f : ℂ → ℝ} {χ : ℂ → ℝ} (hf : IntegrableOn f (ball x₀ r)) (hχ : Continuous χ) :
      IntegrableOn (fun x => χ x * f x) (ball x₀ r) := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn hχ.continuousOn
    refine hf.bdd_mul hχ.aestronglyMeasurable (c := C) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hC x (ball_subset_closedBall hx)
  have h1 := h0 ((h.integrableOn_sum_apply_mul (G := fun z => z.re • imCLM)
    (by fun_prop) x₀).mono_set hr) (χ := fun x => w ‖x - x₀‖) (by fun_prop)
  simp only [smul_apply, imCLM_apply, smul_eq_mul] at h1
  have h2 := h0 (h.integrableOn.mono_set hr) (χ := fun x => |w ‖x - x₀‖| * ‖x - x₀‖ ^ 2)
    (by fun_prop)
  rw [setIntegral_ball_eq h1, setIntegral_ball_eq h2, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrableOn_integral_circleMap h2).const_mul C) ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hC h hr] with s hs hsr
  specialize hs hsr
  simp only [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hsr.1,
    intervalIntegral.integral_const_mul, smul_eq_mul, norm_mul, Real.norm_eq_abs]
  calc s * (|w s| * _) ≤ s * (|w s| * (C * s ^ 2 *
        ∫ t in (-π)..π, ∑ i, ‖y' (circleMap x₀ s t) i‖ ^ 2)) := by
        have := hsr.1
        gcongr
    _ = _ := by ring

/-- The energy of a weak curve with a weight is at most an integral over the derivative of the
weight. -/
theorem IsWeakCurve.setIntegral_mul_sum_le (h : IsWeakCurve J R y y') (hR : 1 < R)
    (hK : IsNearlyStandard J K (ball 0 2 ×ˢ ball 0 R))
    (hv : ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R, ∀ z, J p (0, z) = (0, I * z)) {ζ : ℂ → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ) (h2 : tsupport ζ ⊆ ball 0 2)
    (h0 : ∀ x, 0 ≤ ζ x) (x₀ : ℂ) :
    ∫ x in ball 0 2, ζ x * ∑ i, ‖y' x i‖ ^ 2 ≤
      9 * ∫ x in ball 0 2, ∑ i, (fderiv ℝ ζ x I * ((y x i).re * (y' x i 1).im) -
        fderiv ℝ ζ x 1 * ((y x i).re * (y' x i I).im + (x - x₀).re)) := by
  set L₁ : ℂ × ℂ →L[ℝ] ℝ := imCLM.comp (.fst ℝ ℂ ℂ) with hL₁
  set L₂ : ℂ × ℂ →L[ℝ] ℝ := imCLM.comp (.snd ℝ ℂ ℂ) with hL₂
  set M : ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ := (reCLM.comp (.snd ℝ ℂ ℂ)).smulRight L₂ +
    (reCLM.comp (.fst ℝ ℂ ℂ)).smulRight L₁ with hM
  have hM' (u u' : ℂ × ℂ) : M u u' = u.2.re * u'.2.im + u.1.re * u'.1.im := by
    simp [hM, hL₁, hL₂]
  have hΘ (p : ℂ × ℂ) : fderiv ℝ (fun p => M (p - (x₀, 0))) p = M :=
    (M.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const (x₀, 0))).fderiv
  have h3 := h.integral_le (fun p => M (p - (x₀, 0)))
    (M.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn ζ hζ hc h2 h0
    (fun p hp u => by
      have h4 : p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R := ⟨h2 hp.1, hp.2⟩
      have h5 := hK.le_im_add_im h4 (hv p h4) u
      rw [hΘ, hM', hM']
      nlinarith [sq_nonneg ‖u.1‖, sq_nonneg ‖u.2‖])
  simp only [hΘ, hM', one_re, one_im, I_re, I_im, mul_one, mul_zero, add_zero,
    Prod.fst_sub, Prod.snd_sub, sub_zero] at h3
  have h4 : IntegrableOn (fun x => ∑ i, ((y' x i 1).re * (y' x i I).im + 1 -
      (y' x i I).re * (y' x i 1).im)) (ball 0 2) := by
    refine h.integrableOn_sum (g := fun _ A => (A 1).re * (A I).im + 1 - (A I).re * (A 1).im)
      (C := 2) (by fun_prop) fun z A _ => ?_
    have h5 : ‖A 1‖ ≤ ‖A‖ := by simpa using A.le_opNorm 1
    have h6 : ‖A I‖ ≤ ‖A‖ := by simpa using A.le_opNorm I
    have h7 : |(A 1).re * (A I).im| ≤ ‖A‖ ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul ((abs_re_le_norm _).trans h5) ((abs_im_le_norm _).trans h6) (abs_nonneg _)
        (norm_nonneg _)
    have h8 : |(A I).re * (A 1).im| ≤ ‖A‖ ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul ((abs_re_le_norm _).trans h6) ((abs_im_le_norm _).trans h5) (abs_nonneg _)
        (norm_nonneg _)
    rw [abs_le] at h7 h8 ⊢
    constructor <;> linarith
  obtain ⟨C, hC⟩ := hζ.continuous.bounded_above_of_compact_support hc
  calc ∫ x in ball 0 2, ζ x * ∑ i, ‖y' x i‖ ^ 2 ≤ ∫ x in ball 0 2, 9 * (ζ x *
        ∑ i, ((y' x i 1).re * (y' x i I).im + 1 - (y' x i I).re * (y' x i 1).im)) := by
        refine integral_mono_ae (h.integrableOn.bdd_mul hζ.continuous.aestronglyMeasurable
          (.of_forall hC)) ((h4.bdd_mul hζ.continuous.aestronglyMeasurable
          (.of_forall hC)).const_mul 9) ?_
        rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_ball]
        filter_upwards [h.apply_eq] with x hx hx2
        have h5 (i : Fin N) : ‖y' x i‖ ^ 2 ≤
            9 * ((y' x i 1).re * (y' x i I).im + 1 - (y' x i I).re * (y' x i 1).im) := by
          have h6 : (x, y x i) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R :=
            ⟨hx2, by rw [mem_ball_zero_iff]; linarith [h.norm_le_one x i]⟩
          linarith [hK.sq_norm_le h6 (hv _ h6) (hx hx2 i)]
        calc ζ x * ∑ i, ‖y' x i‖ ^ 2 ≤ ζ x * ∑ i, 9 * ((y' x i 1).re * (y' x i I).im + 1 -
              (y' x i I).re * (y' x i 1).im) := by
              have := h0 x
              gcongr with i _
              exact h5 i
          _ = _ := by
              rw [← Finset.mul_sum]
              ring
    _ = 9 * ∫ x in ball 0 2, ζ x *
        ∑ i, ((y' x i 1).re * (y' x i I).im + 1 - (y' x i I).re * (y' x i 1).im) :=
        integral_const_mul _ _
    _ ≤ _ := by gcongr

/-- A radial cut-off function and its derivative. -/
theorem exists_radial_cutoff : ∃ B : ℝ, 0 ≤ B ∧ ∀ (x₀ : ℂ) (s : ℝ), 0 < s →
    ∃ (ζ : ℂ → ℝ) (w : ℝ → ℝ), ContDiff ℝ ∞ ζ ∧ (∀ x, 0 ≤ ζ x) ∧ (∀ x ∈ ball x₀ s, ζ x = 1) ∧
      tsupport ζ ⊆ closedBall x₀ (2 * s) ∧ Continuous w ∧
        (∀ x, fderiv ℝ ζ x 1 = -(w ‖x - x₀‖ * (x - x₀).re)) ∧
          (∀ x, fderiv ℝ ζ x I = -(w ‖x - x₀‖ * (x - x₀).im)) ∧
            (∀ t, 0 ≤ t → t < s → w t = 0) ∧ (∀ t, 2 * s ≤ t → w t = 0) ∧
              ∀ t, |w t| * t ^ 2 ≤ B := by
  set g : ContDiffBump (0 : ℝ) := ⟨1, 3, by norm_num, by norm_num⟩ with hg
  have hg' : Continuous (deriv g) := g.contDiff.continuous_deriv (n := 1) (by simp)
  obtain ⟨B, hB⟩ := hg'.bounded_above_of_compact_support g.hasCompactSupport.deriv
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hg0 (u : ℝ) (hu : 3 < u) : deriv g u = 0 := by
    by_contra h1
    have h2 := support_deriv_subset (f := g) h1
    rw [g.tsupport_eq, mem_closedBall_zero_iff, Real.norm_eq_abs] at h2
    exact absurd (le_abs_self u) (not_le.2 (h2.trans_lt hu))
  have hd (x₀ : ℂ) (s : ℝ) (x v : ℂ) : fderiv ℝ (fun x => g (‖x - x₀‖ ^ 2 / s ^ 2)) x v =
      deriv g (‖x - x₀‖ ^ 2 / s ^ 2) * (2 / s ^ 2) * (v * (starRingEnd ℂ) (x - x₀)).re := by
    have h0 : HasFDerivAt (fun x => ‖x - x₀‖ ^ 2)
        (2 • (innerSL ℝ (x - x₀)).comp (ContinuousLinearMap.id ℝ ℂ)) x :=
      ((hasFDerivAt_id x).sub_const x₀).norm_sq
    have h1 : HasFDerivAt (fun x => ‖x - x₀‖ ^ 2 / s ^ 2)
        ((s ^ 2)⁻¹ • 2 • (innerSL ℝ (x - x₀)).comp (ContinuousLinearMap.id ℝ ℂ)) x := by
      simp only [div_eq_mul_inv]
      exact h0.mul_const (s ^ 2)⁻¹
    have h2 : HasFDerivAt (fun x => g (‖x - x₀‖ ^ 2 / s ^ 2)) _ x :=
      HasDerivAt.comp_hasFDerivAt (h₂ := g) x
        (g.contDiff.differentiable (n := 1) (by simp)).differentiableAt.hasDerivAt h1
    rw [h2.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, Complex.inner,
      ContinuousLinearMap.id_apply, smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  refine ⟨B * 8, by positivity, fun x₀ s hs => ⟨fun x => g (‖x - x₀‖ ^ 2 / s ^ 2),
    fun t => -(deriv g (t ^ 2 / s ^ 2) * (2 / s ^ 2)), ?_, fun x => g.nonneg, fun x hx => ?_, ?_,
    by fun_prop, fun x => ?_, fun x => ?_, fun t ht0 ht => ?_, fun t ht => ?_, fun t => ?_⟩⟩
  · exact g.contDiff.comp (((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _)
  · refine g.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_le_one (by positivity)]
    rw [mem_ball, dist_eq_norm] at hx
    gcongr
  · refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    by_contra h1
    rw [mem_closedBall, dist_eq_norm, not_le] at h1
    refine hx (g.zero_of_le_dist ?_)
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      le_div_iff₀ (by positivity)]
    nlinarith
  · rw [hd]
    simp
  · rw [hd]
    simp only [mul_re, I_re, zero_mul, I_im, one_mul, conj_im, sub_im]
    ring
  · have h1 : g =ᶠ[nhds (t ^ 2 / s ^ 2)] fun _ => 1 := by
      filter_upwards [isOpen_ball.mem_nhds (show t ^ 2 / s ^ 2 ∈ ball (0 : ℝ) 1 by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          div_lt_one (by positivity)]
        gcongr)] with u hu
      exact g.one_of_mem_closedBall (ball_subset_closedBall hu)
    simp [h1.deriv_eq]
  · beta_reduce
    rw [hg0, zero_mul, neg_zero]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · beta_reduce
    rcases le_or_gt (t ^ 2 / s ^ 2) 3 with h1 | h1
    · rw [abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 / s ^ 2)]
      calc |deriv g (t ^ 2 / s ^ 2)| * (2 / s ^ 2) * t ^ 2 =
            |deriv g (t ^ 2 / s ^ 2)| * (2 * (t ^ 2 / s ^ 2)) := by ring
        _ ≤ B * 8 := by
            gcongr
            · exact hB _
            · linarith
    · rw [hg0 _ h1, zero_mul, neg_zero, abs_zero, zero_mul]
      positivity

end EmbeddedContact
