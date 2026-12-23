/-
Holomorphy and additivity of integrals along segments.
-/
import Canon.KnotResurgence.Proofs.Continuation.SegmentIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrals along segments of holomorphic functions

An integral over `[0, 1]` of a kernel that is jointly continuous and holomorphic in the parameter
is holomorphic in the parameter, by the Cauchy estimate.  So integrals along segments are
holomorphic in their end point, and on a convex set they are additive.

## Main statements

* `ConjectureProofs.Resurgence.differentiableOn_intervalIntegral`
* `ConjectureProofs.Resurgence.segmentIntegral_add`
* `ConjectureProofs.Resurgence.differentiableOn_segmentIntegral`
-/

noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped Topology

namespace ConjectureProofs.Resurgence

/-- The derivative of an integral over `[0, 1]` in a holomorphic parameter. -/
theorem hasDerivAt_intervalIntegral_of_holomorphic {U : Set ℂ} (hU : IsOpen U) {k : ℂ → ℝ → ℂ}
    (hc : ContinuousOn (fun p : ℂ × ℝ => k p.1 p.2) (U ×ˢ Icc (0 : ℝ) 1))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableOn ℂ (fun z => k z t) U) {z₀ : ℂ} (hz : z₀ ∈ U) :
    HasDerivAt (fun z => ∫ t in (0 : ℝ)..1, k z t)
      (∫ t in (0 : ℝ)..1, deriv (fun z => k z t) z₀) z₀ := by
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall z₀ r).prod isCompact_Icc).exists_bound_of_continuousOn
    (hc.mono (prod_mono hsub Subset.rfl))
  have hsec : ∀ z ∈ U, ContinuousOn (fun t => k z t) (Icc (0 : ℝ) 1) := fun z hzU =>
    hc.comp (by fun_prop) fun t ht => mk_mem_prod hzU ht
  have hmeas : ∀ z ∈ U,
      AEStronglyMeasurable (k z) (volume.restrict (Ioc (0 : ℝ) 1)) := fun z hzU =>
    ((hsec z hzU).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  let s : ℕ → ℂ := fun n => z₀ + ((r / (n + 1) : ℝ) : ℂ)
  have hsU : ∀ n, s n ∈ U := fun n => hsub <| by
    have : r / ((n : ℝ) + 1) ≤ r := div_le_self hr.le (by simp)
    rwa [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hderiv : AEStronglyMeasurable (fun t => deriv (fun z => k z t) z₀)
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n t => (s n - z₀)⁻¹ * (k (s n) t - k z₀ t))
      (fun n => ((hmeas _ (hsU n)).sub (hmeas _ hz)).const_mul _) ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
    have hlim : Tendsto s atTop (𝓝[≠] z₀) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have : Tendsto (fun n : ℕ => ((r / (n + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
          (continuous_ofReal.tendsto 0).comp
            (Tendsto.div_atTop tendsto_const_nhds
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        simpa [s] using this.const_add z₀
      · simp [s, hr.ne', Nat.cast_add_one_ne_zero]
    exact ((hasDerivAt_iff_tendsto_slope.1 (((hd t (Ioc_subset_Icc_self ht)).differentiableAt
      (hU.mem_nhds hz)).hasDerivAt)).comp hlim).congr fun n => by
        rw [Function.comp_apply, slope_def_field]
        ring
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun z t => deriv (fun w => k w t) z) (bound := fun _ => M / (r / 2))
    (ball_mem_nhds z₀ (half_pos hr))
    ?_ ((hsec z₀ hz).intervalIntegrable_of_Icc zero_le_one) (by rwa [uIoc_of_le zero_le_one])
    (ae_of_all _ fun t ht z hz' => ?_) intervalIntegrable_const
    (ae_of_all _ fun t ht z hz' => ?_)).2
  · filter_upwards [hU.mem_nhds hz] with z hzU
    rw [uIoc_of_le zero_le_one]
    exact hmeas z hzU
  all_goals rw [uIoc_of_le zero_le_one] at ht
  · have hb : closedBall z (r / 2) ⊆ closedBall z₀ r := by
      refine closedBall_subset_closedBall' ?_
      rw [mem_ball] at hz'
      linarith
    exact norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr)
      ((hd t (Ioc_subset_Icc_self ht)).mono ((closure_ball_subset_closedBall).trans
        (hb.trans hsub))).diffContOnCl
      fun w hw => hM (w, t) (mk_mem_prod (hb (sphere_subset_closedBall hw))
        (Ioc_subset_Icc_self ht))
  · exact ((hd t (Ioc_subset_Icc_self ht)).differentiableAt (hU.mem_nhds (hsub
      (ball_subset_closedBall (ball_subset_ball (by linarith) hz'))))).hasDerivAt

/-- An integral over `[0, 1]` of a jointly continuous kernel that is holomorphic in the parameter
is holomorphic in the parameter. -/
theorem differentiableOn_intervalIntegral {U : Set ℂ} (hU : IsOpen U) {k : ℂ → ℝ → ℂ}
    (hc : ContinuousOn (fun p : ℂ × ℝ => k p.1 p.2) (U ×ˢ Icc (0 : ℝ) 1))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableOn ℂ (fun z => k z t) U) :
    DifferentiableOn ℂ (fun z => ∫ t in (0 : ℝ)..1, k z t) U := fun _ hz =>
  (hasDerivAt_intervalIntegral_of_holomorphic hU hc hd hz).differentiableAt
    |>.differentiableWithinAt

/-- The point at the parameter `t` of a segment is on it. -/
theorem lineParam_mem_segment (a b : ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    a + (t : ℂ) * (b - a) ∈ segment ℝ a b := by
  rw [segment_eq_image']
  exact ⟨t, ht, by simp [Complex.real_smul]⟩

/-- Integrals along a segment of two functions that agree on it are equal. -/
theorem segmentIntegral_congr {k k' : ℂ → ℂ} {a b : ℂ} (h : EqOn k k' (segment ℝ a b)) :
    segmentIntegral k a b = segmentIntegral k' a b := by
  unfold segmentIntegral
  congr 1
  refine intervalIntegral.integral_congr fun t ht => h (lineParam_mem_segment a b ?_)
  rwa [uIcc_of_le zero_le_one] at ht

/-- An integral along a segment is holomorphic in the end point and the parameter. -/
theorem differentiableOn_segmentIntegral {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    {a : ℂ} {b : ℂ → ℂ} (hb : DifferentiableOn ℂ b U) (hseg : ∀ z ∈ U, segment ℝ a (b z) ⊆ V)
    {k : ℂ → ℂ → ℂ} (hk : DifferentiableOn ℂ (fun p : ℂ × ℂ => k p.1 p.2) (U ×ˢ V)) :
    DifferentiableOn ℂ (fun z => segmentIntegral (k z) a (b z)) U := by
  refine (hb.sub_const a).mul (differentiableOn_intervalIntegral hU ?_ fun t ht z hz => ?_)
  · have hγ : ContinuousOn (fun p : ℂ × ℝ => a + (p.2 : ℂ) * (b p.1 - a))
        (U ×ˢ Icc (0 : ℝ) 1) :=
      continuousOn_const.add ((continuous_ofReal.comp continuous_snd).continuousOn.mul
        ((hb.continuousOn.comp continuousOn_fst fun p hp => hp.1).sub continuousOn_const))
    exact hk.continuousOn.comp (continuousOn_fst.prodMk hγ) fun p hp =>
      mk_mem_prod hp.1 (hseg _ hp.1 (lineParam_mem_segment a _ hp.2))
  · refine DifferentiableAt.differentiableWithinAt ?_
    have hbd := hb.differentiableAt (hU.mem_nhds hz)
    exact (hk.differentiableAt ((hU.prod hV).mem_nhds
      (mk_mem_prod hz (hseg z hz (lineParam_mem_segment a _ ht))))).comp z
      (differentiableAt_id.prodMk ((differentiableAt_const a).add ((hbd.sub_const a).const_mul _)))

/-- On a convex open set the integral along the segment from a point is a primitive. -/
theorem hasDerivAt_segmentIntegral {U : Set ℂ} (hU : IsOpen U) (hc : Convex ℝ U) {k : ℂ → ℂ}
    (hk : DifferentiableOn ℂ k U) {a z : ℂ} (ha : a ∈ U) (hz : z ∈ U) :
    HasDerivAt (segmentIntegral k a) (k z) z := by
  have hmem : ∀ w ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, a + (t : ℂ) * (w - a) ∈ U := fun w hw t ht =>
    hc.segment_subset ha hw (lineParam_mem_segment a w ht)
  have hk' : ContinuousOn (deriv k) U := (hk.analyticOnNhd hU).deriv.continuousOn
  have hγ : ∀ w t, HasDerivAt (fun v => a + (t : ℂ) * (v - a)) (t : ℂ) w := fun w t => by
    simpa using (((hasDerivAt_id w).sub_const a).const_mul (t : ℂ)).const_add a
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ U, HasDerivAt (fun v => k (a + (t : ℂ) * (v - a)))
      (deriv k (a + (t : ℂ) * (w - a)) * t) w := fun t ht w hw =>
    ((hk.differentiableAt (hU.mem_nhds (hmem w hw t ht))).hasDerivAt).comp w (hγ w t)
  have hint := hasDerivAt_intervalIntegral_of_holomorphic hU
    (k := fun w t => k (a + (t : ℂ) * (w - a)))
    (hk.continuousOn.comp (by fun_prop) fun p hp => hmem p.1 hp.1 p.2 hp.2)
    (fun t ht w hw => (hd t ht w hw).differentiableAt.differentiableWithinAt) hz
  rw [intervalIntegral.integral_congr (g := fun t : ℝ => deriv k (a + (t : ℂ) * (z - a)) * t)
    fun t ht => (hd t (by rwa [uIcc_of_le zero_le_one] at ht) z hz).deriv] at hint
  have hline : ContinuousOn (fun t : ℝ => a + (t : ℂ) * (z - a)) (Icc 0 1) := by fun_prop
  have hi₁ : IntervalIntegrable (fun t : ℝ => k (a + (t : ℂ) * (z - a))) volume 0 1 :=
    (hk.continuousOn.comp hline (hmem z hz)).intervalIntegrable_of_Icc zero_le_one
  have hi₂ : IntervalIntegrable
      (fun t : ℝ => deriv k (a + (t : ℂ) * (z - a)) * t * (z - a)) volume 0 1 :=
    (((hk'.comp hline (hmem z hz)).mul continuous_ofReal.continuousOn).mul
      continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have hfund : ∫ t in (0 : ℝ)..1, (k (a + (t : ℂ) * (z - a)) +
      deriv k (a + (t : ℂ) * (z - a)) * t * (z - a)) = k z := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => (t : ℂ) * k (a + (t : ℂ) * (z - a))) (fun t ht => ?_) (hi₁.add hi₂)]
    · simp
    rw [uIcc_of_le zero_le_one] at ht
    have ht' : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    refine (ht'.mul (((hk.differentiableAt (hU.mem_nhds (hmem z hz t ht))).hasDerivAt).comp t
      ((ht'.mul_const (z - a)).const_add a))).congr_deriv ?_
    simp only [Function.comp_apply]
    ring
  rw [← hfund, intervalIntegral.integral_add hi₁ hi₂, intervalIntegral.integral_mul_const]
  refine (((hasDerivAt_id z).sub_const a).mul hint).congr_deriv ?_
  simp only [id]
  ring

/-- **Integrals along segments are additive** on a convex open set. -/
theorem segmentIntegral_add {U : Set ℂ} (hU : IsOpen U) (hc : Convex ℝ U) {k : ℂ → ℂ}
    (hk : DifferentiableOn ℂ k U) {a b c : ℂ} (ha : a ∈ U) (hb : b ∈ U) (hc' : c ∈ U) :
    segmentIntegral k a b + segmentIntegral k b c = segmentIntegral k a c := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, b + (t : ℂ) * (c - b) ∈ U := fun t ht =>
    hc.segment_subset hb hc' (lineParam_mem_segment b c ht)
  have hi : IntervalIntegrable (fun t : ℝ => k (b + (t : ℂ) * (c - b)) * (c - b)) volume 0 1 :=
    ((hk.continuousOn.comp (by fun_prop) hmem).mul
      continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have h : ∫ t in (0 : ℝ)..1, k (b + (t : ℂ) * (c - b)) * (c - b) =
      segmentIntegral k a c - segmentIntegral k a b := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => segmentIntegral k a (b + (t : ℂ) * (c - b))) (fun t ht => ?_) hi]
    · simp
    · rw [uIcc_of_le zero_le_one] at ht
      have ht' : HasDerivAt (fun s : ℝ => b + (s : ℂ) * (c - b)) (c - b) t := by
        simpa using (((hasDerivAt_id t).ofReal_comp).mul_const (c - b)).const_add b
      exact (hasDerivAt_segmentIntegral hU hc hk ha (hmem t ht)).comp t ht'
  rw [intervalIntegral.integral_mul_const, mul_comm] at h
  have : segmentIntegral k b c = segmentIntegral k a c - segmentIntegral k a b := h
  rw [this]
  ring

end ConjectureProofs.Resurgence

end
