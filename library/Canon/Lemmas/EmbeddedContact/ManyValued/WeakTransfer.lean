/-
The equation of many-valued functions and weakly differentiable maps of the variable.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.StrongApproximation
import Canon.Lemmas.EmbeddedContact.ManyValued.Transfer

/-!
# Weakly differentiable maps of the variable

The equation of a many-valued function in a new variable holds for continuous maps with square
integrable weak derivatives: such a map is a limit of smooth ones.

## Main results

* `EmbeddedContact.IsManyValued.integral_weak_comp_eq_zero`: the equation.
-/

open Complex MeasureTheory Metric Set Filter Topology
open MeasurableRiemann StableMappingClass.Moduli
open scoped ContDiff ComplexConjugate

noncomputable section

namespace EmbeddedContact

variable {N : ℕ} {K r : ℝ} {D : Set ℂ} {g : ℂ → ℝ} {a c : ℂ → ℂ → ℂ →L[ℝ] ℂ} {y : ℂ → Fin N → ℂ}
  {y' : ℂ → Fin N → ℂ →L[ℝ] ℂ} {f : ℂ × ℂ → ℂ}

private theorem adjugate_sub (L L' : ℂ →L[ℝ] ℂ) (v : ℂ) :
    adjugate (L - L') v = adjugate L v - adjugate L' v := by
  apply Complex.ext <;> simp [adjugate] <;> ring

private theorem norm_adjugate_le (L : ℂ →L[ℝ] ℂ) (v : ℂ) : ‖adjugate L v‖ ≤ 2 * ‖v‖ * ‖L‖ := by
  have h1 : ‖conj v * L I‖ ≤ ‖v‖ * ‖L‖ := by
    rw [norm_mul, norm_conj]
    exact mul_le_mul_of_nonneg_left (by simpa using L.le_opNorm I) (norm_nonneg v)
  have h2 : ‖conj v * L 1‖ ≤ ‖v‖ * ‖L‖ := by
    rw [norm_mul, norm_conj]
    exact mul_le_mul_of_nonneg_left (by simpa using L.le_opNorm 1) (norm_nonneg v)
  have h3 := norm_le_abs_re_add_abs_im (adjugate L v)
  simp only [adjugate, abs_neg] at h3
  exact h3.trans (by linarith [(abs_im_le_norm _).trans h1, (abs_im_le_norm _).trans h2])

private theorem continuous_adjugate (v : ℂ) : Continuous fun L => adjugate L v := by
  have h : (fun L => adjugate L v) =
      fun L => ((conj v * L I).im : ℂ) + (-(conj v * L 1).im : ℝ) * I := by
    ext L
    exact (re_add_im (adjugate L v)).symm
  rw [h]
  fun_prop

/-- The integrand of the equation in a new variable. -/
private def integrand (f : ℂ × ℂ → ℂ) (v x : ℂ) (L : ℂ →L[ℝ] ℂ) (z : ℂ) (T : ℂ →L[ℝ] ℂ) : ℂ :=
  fderiv ℝ f (x, z) (L (adjugate L v), T (adjugate L v))

private theorem continuous_integrand (hf : ContDiff ℝ ∞ f) (v : ℂ) :
    Continuous fun p : (ℂ × (ℂ →L[ℝ] ℂ)) × ℂ × (ℂ →L[ℝ] ℂ) =>
      integrand f v p.1.1 p.1.2 p.2.1 p.2.2 := by
  have h1 := hf.continuous_fderiv (by simp)
  have h2 := (continuous_adjugate v).comp
    (continuous_snd.comp (continuous_fst (X := ℂ × (ℂ →L[ℝ] ℂ)) (Y := ℂ × (ℂ →L[ℝ] ℂ))))
  simp only [Function.comp_def] at h2
  unfold integrand
  fun_prop

/-- The integrand is nearly constant. -/
private theorem exists_norm_integrand_sub_le (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (v : ℂ) : ∃ C, 0 ≤ C ∧ ∀ x x' L L' z T, ‖integrand f v x L z T - integrand f v x' L' z T‖ ≤
      C * (‖x - x'‖ * (‖L‖ * (‖L‖ + ‖T‖)) + ‖L - L'‖ * (‖L‖ + ‖L'‖ + ‖T‖)) := by
  have hf' : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right le_rfl
  obtain ⟨C₁, hC₁⟩ := hf'.continuous.bounded_above_of_compact_support (hc.fderiv ℝ)
  obtain ⟨C₂, hC₂⟩ := hf'.lipschitzWith_of_hasCompactSupport (hc.fderiv ℝ) (by simp)
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  refine ⟨(C₁ + C₂) * (2 * ‖v‖), by positivity, fun x x' L L' z T => ?_⟩
  have h1 := norm_adjugate_le L v
  have h2 := norm_adjugate_le (L - L') v
  have h3 : ‖(L (adjugate L v), T (adjugate L v))‖ ≤ 2 * ‖v‖ * (‖L‖ * (‖L‖ + ‖T‖)) := by
    refine max_le ((L.le_opNorm_of_le h1).trans ?_) ((T.le_opNorm_of_le h1).trans ?_)
    · linarith [show 0 ≤ 2 * ‖v‖ * (‖L‖ * ‖T‖) by positivity]
    · linarith [show 0 ≤ 2 * ‖v‖ * (‖L‖ * ‖L‖) by positivity]
  have h4 : ‖(L (adjugate L v), T (adjugate L v)) - (L' (adjugate L' v), T (adjugate L' v))‖ ≤
      2 * ‖v‖ * (‖L - L'‖ * (‖L‖ + ‖L'‖ + ‖T‖)) := by
    have e1 : L (adjugate L v) - L' (adjugate L' v) =
        (L - L') (adjugate L v) + L' (adjugate (L - L') v) := by
      rw [adjugate_sub, map_sub, sub_apply]
      ring
    rw [Prod.mk_sub_mk, e1, ← map_sub, ← adjugate_sub]
    refine max_le ((norm_add_le_of_le ((L - L').le_opNorm_of_le h1)
      (L'.le_opNorm_of_le h2)).trans ?_) ((T.le_opNorm_of_le h2).trans ?_)
    · linarith [show 0 ≤ 2 * ‖v‖ * (‖L - L'‖ * ‖T‖) by positivity]
    · linarith [show 0 ≤ 2 * ‖v‖ * (‖L - L'‖ * (‖L‖ + ‖L'‖)) by positivity]
  have h5 : ‖fderiv ℝ f (x, z) - fderiv ℝ f (x', z)‖ ≤ C₂ * ‖x - x'‖ := by
    refine (hC₂.norm_sub_le _ _).trans_eq ?_
    simp [Prod.norm_def]
  have h6 : integrand f v x L z T - integrand f v x' L' z T =
      (fderiv ℝ f (x, z) - fderiv ℝ f (x', z)) (L (adjugate L v), T (adjugate L v)) +
        fderiv ℝ f (x', z)
          ((L (adjugate L v), T (adjugate L v)) - (L' (adjugate L' v), T (adjugate L' v))) := by
    rw [map_sub, sub_apply]
    simp only [integrand]
    ring
  rw [h6]
  refine (norm_add_le_of_le (ContinuousLinearMap.le_of_opNorm_le_of_le _ h5 h3)
    (ContinuousLinearMap.le_of_opNorm_le_of_le _ (hC₁ _) h4)).trans ?_
  have h7 : 0 ≤ C₁ * (2 * ‖v‖ * (‖x - x'‖ * (‖L‖ * (‖L‖ + ‖T‖)))) := by positivity
  have h8 : 0 ≤ C₂ * (2 * ‖v‖ * (‖L - L'‖ * (‖L‖ + ‖L'‖ + ‖T‖))) := by positivity
  linarith

private theorem norm_le_norm_one_add_norm_I (L : ℂ →L[ℝ] ℂ) : ‖L‖ ≤ ‖L 1‖ + ‖L I‖ := by
  refine L.opNorm_le_bound (by positivity) fun u => ?_
  rw [apply_eq_re_im, add_mul]
  refine norm_add_le_of_le ?_ ?_
  · rw [norm_mul, norm_real, mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_re_le_norm u) (norm_nonneg _)
  · rw [norm_mul, norm_real, mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_im_le_norm u) (norm_nonneg _)

/-- **The equation in a new variable** that is only weakly differentiable. -/
theorem IsManyValued.integral_weak_comp_eq_zero (h : IsManyValued K D g a c y y')
    (hD : MeasurableSet D) {F p q : ℂ → ℂ} (hF : Continuous F) (hp : HasWeakWirtinger F p q)
    {P : ℂ → ℂ →L[ℝ] ℂ} (hP : ∀ w v, P w v = p w * v + q w * conj v) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) {θ : ℂ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hθD : tsupport θ ⊆ D) (hθf : ∀ w ∈ tsupport (fderiv ℝ θ), ∀ z, (F w, z) ∉ tsupport f)
    (v : ℂ) : ∫ w in D, θ w * ∑ i, fderiv ℝ f (F w, y w i)
      (P w (adjugate (P w) v), y' w i (adjugate (P w) v)) = 0 := by
  set S := tsupport θ
  have hS : IsCompact S := hθc
  obtain ⟨G, hG, hGF, hGd⟩ := exists_smooth_approx hF hp hS
  obtain ⟨C, hC, hCf⟩ := exists_norm_integrand_sub_le hf hc v
  obtain ⟨M, hM⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hPm : AEStronglyMeasurable P (volume.restrict S) := by
    have h1 : P = fun w => p w • .id ℝ ℂ + q w • (conjCLE : ℂ →L[ℝ] ℂ) := by
      ext w v
      simp [hP]
    rw [h1]
    exact ((hp.memLp_left S hS).1.smul_const _).add ((hp.memLp_right S hS).1.smul_const _)
  have hP2 : MemLp (fun w => ‖P w‖) 2 (volume.restrict S) := by
    refine ((hp.memLp_left S hS).norm.add (hp.memLp_right S hS).norm).mono' hPm.norm
      (.of_forall fun w => ?_)
    rw [norm_norm]
    refine (P w).opNorm_le_bound (add_nonneg (norm_nonneg _) (norm_nonneg _)) fun u => ?_
    rw [hP]
    refine (norm_add_le _ _).trans_eq ?_
    simp [add_mul]
  have hg2 : MemLp (fun w => |g w|) 2 (volume.restrict S) := by
    obtain ⟨R, hR, hSR⟩ := hS.isBounded.subset_ball_lt 0 0
    obtain ⟨δ, -, he⟩ := h.exists_integral_le
    refine MemLp.norm ((memLp_two_iff_integrable_sq h.measurable_bound.aestronglyMeasurable).2
      ⟨(h.measurable_bound.pow_const 2).aestronglyMeasurable, ?_⟩)
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => sq_nonneg _)]
    exact (lintegral_mono_set (subset_inter hθD hSR)).trans_lt
      ((he 0 R hR).trans_lt ENNReal.ofReal_lt_top)
  have hn : ∀ᵐ w ∂volume.restrict S, ∀ i, ‖y' w i‖ ≤ |g w| := by
    filter_upwards [ae_restrict_mem hS.measurableSet, ae_restrict_of_ae h.norm_le] with w hw h1 i
    exact (h1 (hθD hw) i).trans (le_abs_self _)
  have hint : ∀ (E : ℂ → ℂ) (L : ℂ → ℂ →L[ℝ] ℂ), Continuous E →
      AEStronglyMeasurable L (volume.restrict S) → MemLp (fun w => ‖L w‖) 2 (volume.restrict S) →
      IntegrableOn (fun w => θ w * ∑ i, integrand f v (E w) (L w) (y w i) (y' w i)) S := by
    intro E L hE hL hL2
    have h1 : Integrable (fun w => ‖L w‖ * (‖L w‖ + |g w|)) (volume.restrict S) :=
      hL2.integrable_mul (hL2.add hg2)
    refine (((h1.const_mul C).const_mul (N : ℝ)).const_mul M).mono'
      ((continuous_ofReal.comp hθ.continuous).aestronglyMeasurable.mul
        (aestronglyMeasurable_sum (fun φ hφ => (h.measurable φ hφ).mono_measure
          (Measure.restrict_mono hθD le_rfl)) (hE.aestronglyMeasurable.prodMk hL)
          (H := fun p z T => integrand f v p.1 p.2 z T) (continuous_integrand hf v))) ?_
    filter_upwards [hn] with w hw
    rw [norm_mul, norm_real]
    refine mul_le_mul (hM w) ((norm_sum_le_of_le (n := fun _ => C * (‖L w‖ * (‖L w‖ + |g w|))) _
      fun i _ => ?_).trans_eq (by simp)) (norm_nonneg _) hM0
    have h2 := hCf (E w) (E w) (L w) 0 (y w i) (y' w i)
    have h3 : integrand f v (E w) 0 (y w i) (y' w i) = 0 := by
      have h4 : adjugate (0 : ℂ →L[ℝ] ℂ) v = 0 := by apply Complex.ext <;> simp [adjugate]
      simp [integrand, h4, Prod.mk_zero_zero]
    rw [h3, sub_zero, sub_self, norm_zero, zero_mul, zero_add, sub_zero, norm_zero, add_zero] at h2
    exact h2.trans (by gcongr; exact hw i)
  have hfin : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.2 hS.measure_lt_top.ne
  have hG' : ∀ n, Continuous (fderiv ℝ (G n)) := fun n => (hG n).continuous_fderiv (by simp)
  have hG2 : ∀ n, MemLp (fderiv ℝ (G n)) 2 (volume.restrict S) := fun n => by
    obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (hG' n).continuousOn
    exact MemLp.of_bound (hG' n).aestronglyMeasurable B
      ((ae_restrict_mem hS.measurableSet).mono hB)
  set s : ℂ → ℝ := fun w => ‖P w‖ + |g w|
  have hs2 : MemLp s 2 (volume.restrict S) := hP2.add hg2
  set e : ℕ → ℂ → ℝ := fun n w => ‖fderiv ℝ (G n) w - P w‖
  have he2 : ∀ n, MemLp (e n) 2 (volume.restrict S) := fun n =>
    ((hG2 n).sub ((memLp_norm_iff hPm).1 hP2)).norm
  have het : Tendsto (fun n => ∫ w in S, e n w ^ 2) atTop (𝓝 0) := by
    have h1 : ∀ n u, Integrable (fun w => ‖fderiv ℝ (G n) w u - (p w * u + q w * conj u)‖ ^ 2)
        (volume.restrict S) := fun n u => by
      have h2 := ((ContinuousLinearMap.apply ℝ ℂ u).comp_memLp'
        ((hG2 n).sub ((memLp_norm_iff hPm).1 hP2))).norm.integrable_sq
      refine h2.congr (.of_forall fun w => ?_)
      simp [hP]
    have h2 := ((hGd 1).const_mul 2).add ((hGd I).const_mul 2)
    rw [mul_zero, add_zero] at h2
    refine squeeze_zero (fun n => integral_nonneg fun w => sq_nonneg _) (fun n => ?_) h2
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((h1 n 1).const_mul 2)
      ((h1 n I).const_mul 2)]
    refine integral_mono (he2 n).integrable_sq (((h1 n 1).const_mul 2).add ((h1 n I).const_mul 2))
      fun w => ?_
    have h3 := norm_le_norm_one_add_norm_I (fderiv ℝ (G n) w - P w)
    simp only [sub_apply, hP] at h3
    simp only [e]
    nlinarith [norm_nonneg (fderiv ℝ (G n) w - P w), sq_nonneg (‖fderiv ℝ (G n) w 1 -
      (p w * 1 + q w * conj 1)‖ - ‖fderiv ℝ (G n) w I - (p w * I + q w * conj I)‖)]
  have hse : Tendsto (fun n => ∫ w in S, s w * e n w) atTop (𝓝 0) := by
    have h1 := DiracSystem.tendsto_integral_inner hs2 (w := fun _ => (0 : ℝ)) MemLp.zero' he2
      (by simpa using het)
    simpa [mul_comm] using h1
  set B : ℕ → ℂ → ℝ := fun n w =>
    M * (N * (C * (1 / (n + 1) * s w ^ 2 + 4 * (s w * e n w) + 2 * e n w ^ 2)))
  have i1 := hs2.integrable_sq
  have i2 : ∀ n, Integrable (fun w => s w * e n w) (volume.restrict S) := fun n =>
    hs2.integrable_mul (he2 n)
  have i3 := fun n => (he2 n).integrable_sq
  have hBi : ∀ n, Integrable (B n) (volume.restrict S) := fun n =>
    ((((i1.const_mul _).add ((i2 n).const_mul 4)).add ((i3 n).const_mul 2)).const_mul _).const_mul _
      |>.const_mul _
  have hBt : Tendsto (fun n => ∫ w in S, B n w) atTop (𝓝 0) := by
    have h1 : ∀ n, ∫ w in S, B n w = M * (N * (C * (1 / (n + 1) * (∫ w in S, s w ^ 2) +
        4 * (∫ w in S, s w * e n w) + 2 * ∫ w in S, e n w ^ 2))) := fun n => by
      simp only [B]
      rw [integral_const_mul, integral_const_mul, integral_const_mul,
        integral_add (f := fun w => 1 / ((n : ℝ) + 1) * s w ^ 2 + 4 * (s w * e n w))
          ((i1.const_mul _).add ((i2 n).const_mul 4)) ((i3 n).const_mul 2),
        integral_add (i1.const_mul _) ((i2 n).const_mul 4), integral_const_mul, integral_const_mul,
        integral_const_mul]
    simp only [h1]
    simpa using (((((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
      (∫ w in S, s w ^ 2)).add (hse.const_mul 4)).add (het.const_mul 2)).const_mul C).const_mul
        (N : ℝ) |>.const_mul M
  have hzero : ∀ᶠ n in atTop, ∫ w in S, θ w *
      ∑ i, integrand f v (G n w) (fderiv ℝ (G n) w) (y w i) (y' w i) = 0 := by
    have hTS : tsupport (fderiv ℝ θ) ⊆ S := tsupport_fderiv_subset ℝ
    have h0 : Disjoint (F '' tsupport (fderiv ℝ θ)) (Prod.fst '' tsupport f) := by
      refine disjoint_left.2 ?_
      rintro - ⟨w, hw, rfl⟩ ⟨⟨x, z⟩, hz, hx⟩
      exact hθf w hw z (hx ▸ hz)
    obtain ⟨δ, hδ, hdisj⟩ := h0.exists_thickenings
      ((hS.of_isClosed_subset (isClosed_tsupport _) hTS).image hF)
      (hc.isCompact.image continuous_fst).isClosed
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)] with n hn
    rw [← h.integral_comp_eq_zero hD (hG n) hf hc hθ hθc hθD (fun w z => ?_) v]
    · refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD hθD fun w hw => ?_).symm
      rw [image_eq_zero_of_notMem_tsupport hw.2, ofReal_zero, zero_mul]
    · by_cases hw : w ∈ tsupport (fderiv ℝ θ)
      · refine .inr (image_eq_zero_of_notMem_tsupport fun h2 => disjoint_left.1 hdisj ?_
          (self_subset_thickening hδ _ ⟨_, h2, rfl⟩))
        exact mem_thickening_iff.2 ⟨F w, ⟨w, hw, rfl⟩, by
          rw [dist_eq_norm]
          exact (hGF n w (hTS hw)).trans_lt hn⟩
      · exact .inl (image_eq_zero_of_notMem_tsupport hw)
  have hdiff : ∀ n, ‖(∫ w in S, θ w * ∑ i, integrand f v (F w) (P w) (y w i) (y' w i)) -
      ∫ w in S, θ w * ∑ i, integrand f v (G n w) (fderiv ℝ (G n) w) (y w i) (y' w i)‖ ≤
        ∫ w in S, B n w := fun n => by
    rw [← integral_sub (hint F P hF hPm hP2)
      (hint (G n) _ (hG n).continuous (hG' n).aestronglyMeasurable (hG2 n).norm)]
    refine norm_integral_le_of_norm_le (hBi n) ?_
    filter_upwards [hn, ae_restrict_mem hS.measurableSet] with w hw hwS
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_real]
    refine mul_le_mul (hM w) ((norm_sum_le_of_le (n := fun _ => C * (1 / (n + 1) * s w ^ 2 +
      4 * (s w * e n w) + 2 * e n w ^ 2)) _ fun i _ => ?_).trans_eq (by simp)) (norm_nonneg _) hM0
    rw [norm_sub_rev]
    refine (hCf _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have h1 : ‖fderiv ℝ (G n) w‖ ≤ ‖P w‖ + e n w := norm_le_norm_add_norm_sub' _ _
    have h2 : (1 : ℝ) / (n + 1) ≤ 1 := (div_le_one₀ (by positivity)).2 (by simp)
    have h3 : ‖fderiv ℝ (G n) w‖ * (‖fderiv ℝ (G n) w‖ + ‖y' w i‖) ≤ (s w + e n w) ^ 2 := by
      rw [sq]
      have h4 := hw i
      exact mul_le_mul (by simp only [s]; linarith [abs_nonneg (g w)])
        (by simp only [s]; linarith) (by positivity) (by positivity)
    have h5 : e n w * (‖fderiv ℝ (G n) w‖ + ‖P w‖ + ‖y' w i‖) ≤ e n w * (2 * s w + e n w) :=
      mul_le_mul_of_nonneg_left (by simp only [s]; linarith [hw i, abs_nonneg (g w)])
        (norm_nonneg _)
    have h6 := mul_le_mul (hGF n w hwS) h3 (by positivity) (by positivity)
    have h7 : 0 ≤ 2 * (s w * e n w) + e n w ^ 2 := by positivity
    have h8 := mul_le_mul_of_nonneg_right h2 h7
    nlinarith
  have hJ : ∫ w in S, θ w * ∑ i, integrand f v (F w) (P w) (y w i) (y' w i) = 0 :=
    norm_le_zero_iff.1 (ge_of_tendsto hBt (hzero.mono fun n hn => by
      have h1 := hdiff n
      rwa [hn, sub_zero] at h1))
  rw [← hJ]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD hθD fun w hw => ?_
  rw [image_eq_zero_of_notMem_tsupport hw.2, ofReal_zero, zero_mul]

end EmbeddedContact
