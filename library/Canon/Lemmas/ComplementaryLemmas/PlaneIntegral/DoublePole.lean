import Canon.Lemmas.ComplementaryLemmas.PlaneIntegral.Kernel

/-!
# The integral of a holomorphic times an antiholomorphic double pole

The integral of `1 / ((z - a) ^ 2 (z̄ - b̄) ^ 2)` over the part of an annulus about `a` outside a
disc about `b`, through the average of simple poles over the boundary of that disc.
-/

open MeasureTheory Set Real Metric

open scoped ComplexConjugate

noncomputable section

namespace ComplementaryLemmas.PlaneIntegral

variable {a b z : ℂ} {δ R : ℝ}

theorem mul_conj_of_mem_sphere {β : ℂ} (hδ : 0 < δ) (hβ : β ∈ sphere b |δ|) :
    (β - b) * conj (β - b) = (δ : ℂ) ^ 2 := by
  rw [mem_sphere_iff_norm, abs_of_pos hδ] at hβ
  rw [Complex.mul_conj', hβ]

theorem sub_ne_zero_of_mem_sphere {β : ℂ} (hδ : 0 < δ) (hβ : β ∈ sphere b |δ|) : β - b ≠ 0 := by
  rw [mem_sphere_iff_norm, abs_of_pos hδ] at hβ
  exact fun h => hδ.ne (by rw [← hβ, h, norm_zero])

/-- The average of an inverse over a circle. -/
theorem circleAverage_inv_sub_self (b : ℂ) (hδ : 0 < δ) :
    circleAverage (fun β => (β - b)⁻¹) b δ = 0 := by
  rw [circleAverage_congr_sphere (f₂ := fun β => ((δ : ℂ) ^ 2)⁻¹ • conj (β - b)) fun β hβ => ?_,
    circleAverage_fun_smul, circleAverage_conj, DiffContOnCl.circleAverage
      (by fun_prop : Differentiable ℂ fun β : ℂ => β - b).diffContOnCl, sub_self, map_zero,
    smul_zero]
  have h1 := mul_conj_of_mem_sphere hδ hβ
  have h2 := sub_ne_zero_of_mem_sphere hδ hβ
  have h3 : conj (β - b) ≠ 0 := (map_ne_zero _).2 h2
  dsimp only
  rw [← h1, smul_eq_mul]
  field_simp

/-- Averages of simple poles over a circle not enclosing `z` give a double pole. -/
theorem circleAverage_pole_of_gt (hδ : 0 < δ) (h : δ < ‖z - b‖) :
    circleAverage (fun β => (z - β)⁻¹ * (β - b)⁻¹) b δ = ((z - b) ^ 2)⁻¹ := by
  have hzb : z - b ≠ 0 := norm_pos_iff.1 (hδ.trans h)
  have hne : ∀ β ∈ closedBall b |δ|, z - β ≠ 0 := fun β hβ h0 => by
    rw [mem_closedBall_iff_norm, abs_of_pos hδ, ← sub_eq_zero.1 h0] at hβ
    exact h.not_ge hβ
  have hd : DifferentiableOn ℂ (fun β => (z - β)⁻¹) (closedBall b |δ|) :=
    (by fun_prop : DifferentiableOn ℂ (fun β => z - β) _).inv hne
  rw [circleAverage_congr_sphere
    (f₂ := fun β => (z - b)⁻¹ • ((β - b)⁻¹ + (z - β)⁻¹)) fun β hβ => ?_, circleAverage_fun_smul,
    circleAverage_fun_add, circleAverage_inv_sub_self b hδ, zero_add,
    DiffContOnCl.circleAverage (hd.mono closure_ball_subset_closedBall).diffContOnCl, smul_eq_mul,
    ← mul_inv, pow_two]
  · exact ContinuousOn.circleIntegrable' ((by fun_prop : ContinuousOn (fun β : ℂ => β - b) _).inv₀
      fun β hβ => sub_ne_zero_of_mem_sphere hδ hβ)
  · exact ContinuousOn.circleIntegrable' (hd.continuousOn.mono sphere_subset_closedBall)
  · have h1 := sub_ne_zero_of_mem_sphere hδ hβ
    have h2 := hne β (sphere_subset_closedBall hβ)
    dsimp only
    rw [smul_eq_mul]
    field_simp
    ring

/-- Averages of simple poles over a circle enclosing `z` vanish. -/
theorem circleAverage_pole_of_lt (h : ‖z - b‖ < δ) :
    circleAverage (fun β => (z - β)⁻¹ * (β - b)⁻¹) b δ = 0 := by
  have hδ : 0 < δ := (norm_nonneg _).trans_lt h
  have hne : ∀ β ∈ closedBall b |δ|, (conj (z - b) * (β - b) - (δ : ℂ) ^ 2) * (δ : ℂ) ^ 2 ≠ 0 :=
    fun β hβ h0 => by
      have hδ' : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
      have h1 := sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right (pow_ne_zero 2 hδ'))
      have h2 := congrArg norm h1
      rw [mem_closedBall_iff_norm, abs_of_pos hδ] at hβ
      rw [norm_mul, RCLike.norm_conj, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ.le] at h2
      nlinarith [norm_nonneg (z - b), norm_nonneg (β - b)]
  have hd : DifferentiableOn ℂ (fun β => (β - b) ^ 2 /
      ((conj (z - b) * (β - b) - (δ : ℂ) ^ 2) * (δ : ℂ) ^ 2)) (closedBall b |δ|) :=
    (by fun_prop : DifferentiableOn ℂ (fun β => (β - b) ^ 2) _).div (by fun_prop) hne
  rw [circleAverage_congr_sphere (f₂ := fun β => conj ((β - b) ^ 2 /
      ((conj (z - b) * (β - b) - (δ : ℂ) ^ 2) * (δ : ℂ) ^ 2))) fun β hβ => ?_, circleAverage_conj,
    DiffContOnCl.circleAverage (hd.mono closure_ball_subset_closedBall).diffContOnCl]
  · simp
  · have h1 := mul_conj_of_mem_sphere hδ hβ
    have h2 := sub_ne_zero_of_mem_sphere hδ hβ
    have h3 : conj (β - b) ≠ 0 := (map_ne_zero _).2 h2
    have h4 : z - β ≠ 0 := fun h0 => by
      rw [mem_sphere_iff_norm, abs_of_pos hδ, ← sub_eq_zero.1 h0] at hβ
      exact h.ne hβ
    have h5 : (z - b) * conj (β - b) - (δ : ℂ) ^ 2 = (z - β) * conj (β - b) := by
      rw [← h1]
      ring
    have h6 : conj ((β - b) ^ 2 / ((conj (z - b) * (β - b) - (δ : ℂ) ^ 2) * (δ : ℂ) ^ 2)) =
        conj (β - b) ^ 2 / (((z - b) * conj (β - b) - (δ : ℂ) ^ 2) * (δ : ℂ) ^ 2) := by
      simp only [map_div₀, map_pow, map_mul, map_sub, Complex.conj_conj, Complex.conj_ofReal]
    dsimp only
    rw [h6, h5, ← h1]
    field_simp

/-- The integral of a simple pole over a disc is bounded, uniformly in the pole. -/
theorem setIntegral_inv_norm_sub_le (a β : ℂ) {R S : ℝ} (hS : R + ‖a‖ + ‖β‖ ≤ S) :
    ∫ z in ball a R, ‖z - β‖⁻¹ ≤ ∫ w in ball (0 : ℂ) S, ‖w‖⁻¹ := by
  have h0 : IntegrableOn (fun w : ℂ => ‖w‖⁻¹) (ball 0 S) := by
    simpa using integrableOn_inv_norm_sub 0 0 S
  have h1 := (integrable_indicator_iff measurableSet_ball).2 h0
  calc ∫ z in ball a R, ‖z - β‖⁻¹
      = ∫ z in ball a R, (ball (0 : ℂ) S).indicator (fun w => ‖w‖⁻¹) (z - β) := by
        refine setIntegral_congr_fun measurableSet_ball fun z hz =>
          (indicator_of_mem (a := z - β) ?_ fun w : ℂ => ‖w‖⁻¹).symm
        rw [mem_ball_iff_norm] at hz
        rw [mem_ball_zero_iff]
        calc ‖z - β‖ = ‖(z - a) + a - β‖ := by ring_nf
          _ ≤ ‖z - a‖ + ‖a‖ + ‖β‖ := (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
          _ < S := by linarith
    _ ≤ ∫ z, (ball (0 : ℂ) S).indicator (fun w => ‖w‖⁻¹) (z - β) :=
        setIntegral_le_integral (h1.comp_sub_right β) (Filter.Eventually.of_forall fun z =>
          indicator_nonneg (fun w _ => by positivity) _)
    _ = ∫ w in ball (0 : ℂ) S, ‖w‖⁻¹ := by
        rw [integral_sub_right_eq_self fun w => (ball (0 : ℂ) S).indicator (fun w => ‖w‖⁻¹) w,
          integral_indicator measurableSet_ball]

/-- The simple poles on a circle are integrable jointly in the pole and the point. -/
theorem integrable_inv_norm_sub_circleMap (a b : ℂ) (δ R : ℝ) :
    Integrable (fun p : ℝ × ℂ => ‖p.2 - circleMap b δ p.1‖⁻¹)
      ((volume.restrict (Ioc 0 (2 * π))).prod (volume.restrict (ball a R))) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℂ => ‖p.2 - circleMap b δ p.1‖⁻¹)
      ((volume.restrict (Ioc 0 (2 * π))).prod (volume.restrict (ball a R))) :=
    (by fun_prop : Measurable fun p : ℝ × ℂ => ‖p.2 - circleMap b δ p.1‖⁻¹).aestronglyMeasurable
  rw [integrable_prod_iff hm]
  refine ⟨Filter.Eventually.of_forall fun t => integrableOn_inv_norm_sub (circleMap b δ t) a R,
    Integrable.of_bound (hm.norm.integral_prod_right')
      (∫ w in ball (0 : ℂ) (R + ‖a‖ + (‖b‖ + |δ|)), ‖w‖⁻¹) (ae_of_all _ fun t => ?_)⟩
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [norm_inv, norm_norm]
  refine setIntegral_inv_norm_sub_le a _ ?_
  gcongr
  calc ‖circleMap b δ t‖ = ‖b + (circleMap b δ t - b)‖ := by rw [add_sub_cancel]
    _ ≤ ‖b‖ + ‖circleMap b δ t - b‖ := norm_add_le _ _
    _ = ‖b‖ + |δ| := by rw [circleMap_sub_center, norm_circleMap_zero]


/-- The integrand of the double integral over the poles on a circle and the points. -/
def poleKernel (a b : ℂ) (δ : ℝ) (p : ℝ × ℂ) : ℂ :=
  ((p.2 - a) ^ 2)⁻¹ * conj ((p.2 - circleMap b δ p.1)⁻¹ * (circleMap b δ p.1 - b)⁻¹)

theorem integrable_poleKernel (a b : ℂ) (hδ : 0 < δ) (R : ℝ) : Integrable (poleKernel a b δ)
    ((volume.restrict (Ioc 0 (2 * π))).prod (volume.restrict (annulus a δ R))) := by
  have hsub : annulus a δ R ⊆ ball a R := fun z hz => mem_ball_iff_norm.2 hz.2
  have hm : Measurable (poleKernel a b δ) := by
    unfold poleKernel
    exact (by fun_prop : Measurable fun p : ℝ × ℂ => ((p.2 - a) ^ 2)⁻¹).mul
      (Complex.continuous_conj.measurable.comp (by fun_prop))
  have h1 := ((integrable_inv_norm_sub_circleMap a b δ R).const_mul ((δ ^ 2)⁻¹ * δ⁻¹)).mono_measure
    (Measure.prod_mono le_rfl (Measure.restrict_mono hsub le_rfl))
  refine h1.mono' hm.aestronglyMeasurable ?_
  rw [Measure.prod_restrict]
  refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod (measurableSet_annulus a δ R))
    fun p hp => ?_
  have h2 : δ < ‖p.2 - a‖ := hp.2.1
  rw [poleKernel, norm_mul, norm_inv, norm_pow, RCLike.norm_conj, norm_mul, norm_inv, norm_inv,
    circleMap_sub_center, norm_circleMap_zero, abs_of_pos hδ, mul_comm _ δ⁻¹, ← mul_assoc]
  gcongr

/-- Integrating over the poles on the circle about `b` cuts out the disc. -/
theorem integral_poleKernel_fst (hδ : 0 < δ) (hz : z ∉ sphere b δ) :
    ∫ t in Ioc 0 (2 * π), poleKernel a b δ (t, z) =
      ((2 * π : ℝ) : ℂ) * (closedBall b δ)ᶜ.indicator (kernel 2 2 a b) z := by
  have h2 : ∫ t in Ioc 0 (2 * π), poleKernel a b δ (t, z) = ((2 * π : ℝ) : ℂ) *
      (((z - a) ^ 2)⁻¹ * conj (circleAverage (fun β => (z - β)⁻¹ * (β - b)⁻¹) b δ)) := by
    simp only [poleKernel]
    rw [integral_const_mul, integral_conj, circleAverage_def, Complex.real_smul, map_mul,
      Complex.conj_ofReal, intervalIntegral.integral_of_le two_pi_pos.le]
    have : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 two_pi_pos.ne'
    push_cast at *
    field_simp
  rw [h2]
  congr 1
  rcases lt_or_gt_of_ne (show ‖z - b‖ ≠ δ from fun h => hz (mem_sphere_iff_norm.2 h)) with h | h
  · rw [circleAverage_pole_of_lt h, map_zero, mul_zero,
      indicator_of_notMem (notMem_compl_iff.2 (mem_closedBall_iff_norm.2 h.le))]
  · rw [circleAverage_pole_of_gt hδ h, indicator_of_mem
      (mem_compl fun h' => h.not_ge (mem_closedBall_iff_norm.1 h')), kernel]

/-- Integrating over the annulus leaves a function of the pole. -/
theorem integral_poleKernel_snd (hδ : 0 < δ) (hab : 2 * δ < ‖b - a‖) (hR : ‖b - a‖ + δ ≤ R)
    (t : ℝ) : ∫ z in annulus a δ R, poleKernel a b δ (t, z) =
      (π : ℂ) * (((δ : ℂ) ^ 2)⁻¹ * ((circleMap b δ t - b) / (circleMap b δ t - a)) -
        ((R : ℂ) ^ 2)⁻¹ * conj ((circleMap b δ t - a) * (circleMap b δ t - b)⁻¹)) := by
  have hβ : circleMap b δ t ∈ sphere b |δ| := circleMap_mem_sphere' b δ t
  generalize hβ' : circleMap b δ t = β at hβ
  have h1 := mul_conj_of_mem_sphere hδ hβ
  have h2 := sub_ne_zero_of_mem_sphere hδ hβ
  rw [mem_sphere_iff_norm, abs_of_pos hδ] at hβ
  have h3 : δ ≤ ‖β - a‖ := by
    have := norm_sub_norm_le (b - a) (b - β)
    rw [norm_sub_rev b β, hβ, sub_sub_sub_cancel_left] at this
    linarith
  have h4 : ‖β - a‖ ≤ R := by
    have := norm_add_le (β - b) (b - a)
    rw [sub_add_sub_cancel, hβ] at this
    linarith
  have h5 : β - a ≠ 0 := norm_pos_iff.1 (hδ.trans_le h3)
  have h6 : (β - a) * conj (β - a) = (‖β - a‖ : ℂ) ^ 2 := Complex.mul_conj' _
  have h7 : conj (β - b) ≠ 0 := (map_ne_zero _).2 h2
  have h8 : conj (β - a) ≠ 0 := (map_ne_zero _).2 h5
  have h := setIntegral_kernel_two a β hδ (max_le (h3.trans h4) h4)
  rw [max_eq_right h3] at h
  calc ∫ z in annulus a δ R, poleKernel a b δ (t, z)
      = ∫ z in annulus a δ R, kernel 2 1 a β z * conj (β - b)⁻¹ := by
        simp only [poleKernel, kernel, hβ', map_mul, pow_one, mul_assoc]
    _ = _ := by
        rw [integral_mul_const, h]
        push_cast
        rw [← h6, ← h1, map_mul, map_inv₀]
        field_simp

/-- The integral of a holomorphic times an antiholomorphic double pole over the part of an annulus
about the first pole that lies outside a disc about the second. -/
theorem setIntegral_kernel_two_two (hδ : 0 < δ) (hab : 2 * δ < ‖b - a‖) (hR : ‖b - a‖ + δ ≤ R) :
    ∫ z in annulus a δ R \ closedBall b δ, kernel 2 2 a b z = -((π / R ^ 2 : ℝ) : ℂ) := by
  have hne : ∀ β ∈ closedBall b |δ|, β - a ≠ 0 := fun β hβ h0 => by
    rw [mem_closedBall_iff_norm, abs_of_pos hδ, sub_eq_zero.1 h0, norm_sub_rev] at hβ
    linarith
  have hd : DifferentiableOn ℂ (fun β => (β - b) / (β - a)) (closedBall b |δ|) :=
    (by fun_prop : DifferentiableOn ℂ (fun β => β - b) _).div (by fun_prop) hne
  have hi : ContinuousOn (fun β => (β - b)⁻¹) (sphere b |δ|) :=
    (by fun_prop : ContinuousOn (fun β : ℂ => β - b) _).inv₀
      fun β hβ => sub_ne_zero_of_mem_sphere hδ hβ
  have hc : circleAverage (fun β => (β - a) * (β - b)⁻¹) b δ = 1 := by
    rw [circleAverage_congr_sphere (f₂ := fun β => 1 + (b - a) • (β - b)⁻¹) fun β hβ => ?_,
      circleAverage_fun_add (circleIntegrable_const _ _ _)
        (f₂ := fun β => (b - a) • (β - b)⁻¹) (hi.const_smul (b - a)).circleIntegrable',
      circleAverage_const, circleAverage_fun_smul, circleAverage_inv_sub_self b hδ, smul_zero,
      add_zero]
    have := sub_ne_zero_of_mem_sphere hδ hβ
    dsimp only
    rw [smul_eq_mul]
    field_simp
    ring
  have h1 : ∫ z in annulus a δ R, ∫ t in Ioc 0 (2 * π), poleKernel a b δ (t, z) =
      ((2 * π : ℝ) : ℂ) * ∫ z in annulus a δ R \ closedBall b δ, kernel 2 2 a b z := by
    rw [Set.sdiff_eq, ← setIntegral_indicator isClosed_closedBall.measurableSet.compl,
      ← integral_const_mul]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [compl_mem_ae_iff.2 (Measure.addHaar_sphere volume b δ)] with z hz
    exact integral_poleKernel_fst hδ hz
  have h2 : circleAverage (fun β => ((δ : ℂ) ^ 2)⁻¹ * ((β - b) / (β - a)) -
      ((R : ℂ) ^ 2)⁻¹ * conj ((β - a) * (β - b)⁻¹)) b δ = -((R : ℂ) ^ 2)⁻¹ := by
    have h3 : ContinuousOn (fun β => ((δ : ℂ) ^ 2)⁻¹ * ((β - b) / (β - a))) (sphere b |δ|) :=
      (hd.continuousOn.mono sphere_subset_closedBall).const_smul ((δ : ℂ) ^ 2)⁻¹
    have h4 : ContinuousOn (fun β => ((R : ℂ) ^ 2)⁻¹ * conj ((β - a) * (β - b)⁻¹)) (sphere b |δ|) :=
      (Complex.continuous_conj.comp_continuousOn
        ((by fun_prop : ContinuousOn (fun β : ℂ => β - a) _).mul hi)).const_smul ((R : ℂ) ^ 2)⁻¹
    rw [circleAverage_fun_sub h3.circleIntegrable' h4.circleIntegrable']
    simp only [← smul_eq_mul]
    rw [circleAverage_fun_smul, circleAverage_fun_smul, circleAverage_conj]
    simp only [smul_eq_mul]
    rw [hc, DiffContOnCl.circleAverage (hd.mono closure_ball_subset_closedBall).diffContOnCl]
    simp
  have h3 : ∫ t in Ioc 0 (2 * π), ∫ z in annulus a δ R, poleKernel a b δ (t, z) =
      ((2 * π : ℝ) : ℂ) * (π * -((R : ℂ) ^ 2)⁻¹) := by
    simp only [integral_poleKernel_snd hδ hab hR]
    rw [integral_const_mul, ← h2, circleAverage_def, Complex.real_smul,
      intervalIntegral.integral_of_le two_pi_pos.le]
    have : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 two_pi_pos.ne'
    push_cast at *
    field_simp
  have h4 : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 two_pi_pos.ne'
  rw [← mul_left_cancel₀ h4 (h3.symm.trans ((integral_integral_swap
    (f := fun t z => poleKernel a b δ (t, z)) (integrable_poleKernel a b hδ R)).trans h1))]
  push_cast
  ring

end ComplementaryLemmas.PlaneIntegral
