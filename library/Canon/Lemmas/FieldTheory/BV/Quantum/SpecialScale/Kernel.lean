/-
The smooth kernels of the means and potentials over balls.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.SpecialScale.Ball

/-!
# The kernels of means and potentials over balls

The mean over the ball of radius `r` is the convolution with a smooth kernel supported in this
ball, and so is the difference of two potentials, with their partial derivatives.

## Main definitions and results

* `BVTheory.ballMeanKernel`, `BVTheory.ballPotentialKernel`: the kernels.
* `BVTheory.ballMean_eq_integral`, `BVTheory.ballPotential_sub_eq_integral`,
  `BVTheory.partialDeriv_ballPotential_sub_eq_integral`: the convolutions.
-/

open scoped ContDiff
open MeasureTheory Set Metric FurtherTheory.BVExamples

noncomputable section

namespace BVTheory

variable {n : ℕ} {r s : ℝ}

/-- The function `ρ(z / r) / r ^ n`. -/
def ballMeanKernel (r : ℝ) (z : Rn n) : ℝ := r⁻¹ ^ n * ballDensity n (r⁻¹ • z)

/-- The function `∫_r^s t^(1 - n) σ(z / t) dt`, `σ` the bump function. -/
def ballPotentialKernel (r s : ℝ) (z : Rn n) : ℝ :=
  ∫ t in r..s, t * t⁻¹ ^ n * ballBump n (t⁻¹ • z)

theorem contDiff_ballMeanKernel (r : ℝ) : ContDiff ℝ ∞ (ballMeanKernel (n := n) r) :=
  contDiff_const.mul (contDiff_ballDensity.comp (contDiff_id.const_smul r⁻¹))

theorem ballMeanKernel_neg (r : ℝ) (z : Rn n) : ballMeanKernel r (-z) = ballMeanKernel r z := by
  rw [ballMeanKernel, smul_neg, ballDensity_neg, ballMeanKernel]

private theorem inv_smul_notMem_closedBall (hr : 0 < r) {z : Rn n} (hz : r < ‖z‖) :
    r⁻¹ • z ∉ closedBall 0 1 := by
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, not_le,
    inv_mul_eq_div, one_lt_div hr]
  exact hz

/-- The kernel of the mean is supported in the ball. -/
theorem ballMeanKernel_eq_zero (hr : 0 < r) {z : Rn n} (hz : r < ‖z‖) : ballMeanKernel r z = 0 := by
  rw [ballMeanKernel, ballDensity_eq_zero (inv_smul_notMem_closedBall hr hz), mul_zero]

theorem ballPotentialKernel_neg (r s : ℝ) (z : Rn n) :
    ballPotentialKernel r s (-z) = ballPotentialKernel r s z := by
  simp only [ballPotentialKernel, smul_neg, ballBump_neg]

private theorem pos_of_mem_uIcc (hr : 0 < r) (hs : 0 < s) {t : ℝ} (ht : t ∈ uIcc r s) : 0 < t :=
  (lt_min hr hs).trans_le ht.1

/-- The kernel of the difference of two potentials is supported in the larger ball. -/
theorem ballPotentialKernel_eq_zero (hr : 0 < r) (hs : 0 < s) {z : Rn n} (hz : max r s < ‖z‖) :
    ballPotentialKernel r s z = 0 := by
  refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
  change _ * _ = (0 : ℝ)
  rw [ballBump_eq_zero (inv_smul_notMem_closedBall (pos_of_mem_uIcc hr hs ht)
    ((ht.2.trans_lt hz))), mul_zero]

/-- The kernel of the difference of two potentials is smooth. -/
theorem contDiff_ballPotentialKernel (hr : 0 < r) (hs : 0 < s) :
    ContDiff ℝ ∞ (ballPotentialKernel (n := n) r s) := by
  have h : ballPotentialKernel (n := n) r s = fun z => (if r ≤ s then 1 else -1 : ℝ) •
      ∫ t in uIcc r s, (t * t⁻¹ ^ n) • ballBump n (t⁻¹ • z) := funext fun z => by
    rw [ballPotentialKernel, intervalIntegral.intervalIntegral_eq_integral_uIoc, uIoc, uIcc,
      integral_Icc_eq_integral_Ioc]
    rfl
  rw [h]
  refine ContDiff.const_smul _ (contDiffOn_univ.1
    (ParametricSetIntegral.contDiffOn_setIntegral (μ := volume) (S := Ioi 0)
      (w := fun t => t * t⁻¹ ^ n) (f := fun p : Rn n × ℝ => ballBump n (p.2⁻¹ • p.1)) isOpen_univ
      isOpen_Ioi.uniqueDiffOn isCompact_uIcc (fun t ht => pos_of_mem_uIcc hr hs ht) ?_ ?_))
  · exact continuousOn_id.mul ((continuousOn_id.inv₀ fun t ht => (mem_Ioi.1 ht).ne').pow n)
  · exact contDiff_ballBump.comp_contDiffOn
      ((contDiffOn_snd.inv fun p hp => (mem_Ioi.1 hp.2).ne').smul contDiffOn_fst)

section Operators

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- An integral over translates of a map as a convolution. -/
private theorem integral_smul_translate (φ : Rn n → ℝ) (hr : 0 < r) (u : Rn n → V) (x : Rn n) :
    ∫ z, φ z • u (x + r • z) = ∫ y, (r⁻¹ ^ n * φ (r⁻¹ • (y - x))) • u y := by
  rw [← integral_add_left_eq_self (fun y => (r⁻¹ ^ n * φ (r⁻¹ • (y - x))) • u y) x]
  have h := Measure.integral_comp_smul volume (fun y : Rn n => φ (r⁻¹ • y) • u (x + y)) r
  simp only [inv_smul_smul₀ hr.ne', finrank_euclideanSpace_fin, ← inv_pow,
    abs_of_pos (pow_pos (inv_pos.2 hr) n)] at h
  rw [h, ← integral_smul]
  simp only [add_sub_cancel_left, smul_smul]

/-- **The mean is a convolution.** -/
theorem ballMean_eq_integral (hr : 0 < r) (u : Rn n → V) (x : Rn n) :
    ballMean r u x = ∫ y, ballMeanKernel r (x - y) • u y := by
  rw [ballMean, superpose, setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
    simp [ballDensity_eq_zero hz], integral_smul_translate _ hr]
  exact integral_congr_ae (.of_forall fun y => congrArg (· • u y)
    ((ballMeanKernel_neg r (x - y)).symm.trans (congrArg _ (neg_sub x y))).symm)

variable [CompleteSpace V] {u : Rn n → V}

omit [CompleteSpace V] in
/-- The potential as an integral over the radius. -/
theorem ballPotential_eq_integral (hu : Continuous u) (r : ℝ) (x : Rn n) :
    ballPotential r u x = ∫ t in (0 : ℝ)..r, t • ∫ z, ballBump n z • u (x + t • z) := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun t => t • ∫ z, ballBump n z • u (x + t • z)) r
  rw [mul_zero, mul_one, ← intervalIntegral.integral_smul] at h
  rw [ballPotential_apply hu, ← h]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [smul_smul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by simp [ballBump_eq_zero hz]]
  ring_nf

/-- **The difference of two potentials is a convolution.** -/
theorem ballPotential_sub_eq_integral (hr : 0 < r) (hs : 0 < s) (hu : ContDiff ℝ ∞ u)
    (x : Rn n) : ballPotential s u x - ballPotential r u x =
      ∫ y, ballPotentialKernel r s (x - y) • u y := by
  have hJ : Continuous fun t : ℝ => t • ∫ z, ballBump n z • u (x + t • z) := by
    simp only [fun t : ℝ => (setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall 0 1)
      (f := fun z => ballBump n z • u (x + t • z)) (μ := volume) fun z hz => by
        simp [ballBump_eq_zero hz]).symm]
    exact continuous_id.smul (contDiff_setIntegral (μ := volume) (isCompact_closedBall (0 : Rn n) 1)
      contDiff_ballBump.continuous (f := fun p : ℝ × Rn n => u (x + p.1 • p.2))
      (hu.comp (contDiff_const.add (contDiff_fst.smul contDiff_snd)))).continuous
  rw [ballPotential_eq_integral hu.continuous, ballPotential_eq_integral hu.continuous,
    intervalIntegral.integral_interval_sub_left (hJ.intervalIntegrable _ _)
      (hJ.intervalIntegrable _ _)]
  let F : ℝ → Rn n → V := fun t y => (t * t⁻¹ ^ n * ballBump n (t⁻¹ • (y - x))) • u y
  have hF : Integrable (Function.uncurry F) ((volume.restrict (uIoc r s)).prod volume) := by
    have hK : IntegrableOn (Function.uncurry F) (uIcc r s ×ˢ closedBall x (max r s))
        (volume.prod volume) := by
      refine ContinuousOn.integrableOn_compact (isCompact_uIcc.prod (isCompact_closedBall _ _)) ?_
      have h0 : ∀ p ∈ uIcc r s ×ˢ closedBall x (max r s), p.1 ≠ 0 := fun p hp =>
        (pos_of_mem_uIcc hr hs hp.1).ne'
      exact ((continuousOn_fst.mul ((continuousOn_fst.inv₀ h0).pow n)).mul
        (contDiff_ballBump.continuous.comp_continuousOn ((continuousOn_fst.inv₀ h0).smul
          (continuousOn_snd.sub continuousOn_const)))).smul
            (hu.continuous.comp_continuousOn continuousOn_snd)
    rw [← Measure.restrict_univ (μ := (volume : Measure (Rn n))), Measure.prod_restrict]
    refine (hK.of_forall_sdiff_eq_zero (measurableSet_uIcc.prod MeasurableSet.univ)
      fun p hp => ?_).mono_set (prod_mono uIoc_subset_uIcc subset_rfl)
    have hp' : max r s < ‖p.2 - x‖ := not_le.1 fun h => hp.2 ⟨hp.1.1, mem_closedBall_iff_norm.2 h⟩
    change (_ * ballBump n (p.1⁻¹ • (p.2 - x))) • _ = (0 : V)
    rw [ballBump_eq_zero (inv_smul_notMem_closedBall (pos_of_mem_uIcc hr hs hp.1.1)
      (hp.1.1.2.trans_lt hp')), mul_zero, zero_smul]
  calc ∫ t in r..s, t • ∫ z, ballBump n z • u (x + t • z)
      = ∫ t in r..s, ∫ y, F t y := intervalIntegral.integral_congr fun t ht => by
        rw [integral_smul_translate _ (pos_of_mem_uIcc hr hs ht), ← integral_smul]
        simp only [F, smul_smul, mul_assoc]
    _ = ∫ y, ∫ t in r..s, F t y := intervalIntegral_integral_swap hF
    _ = _ := integral_congr_ae (.of_forall fun y => (intervalIntegral.integral_smul_const _ _).trans
        (congrArg (· • u y) ((ballPotentialKernel_neg r s (x - y)).symm.trans
          (congrArg _ (neg_sub x y))).symm))

/-- The difference of the partial derivatives of two potentials is a convolution. -/
theorem partialDeriv_ballPotential_sub_eq_integral (hr : 0 < r) (hs : 0 < s)
    (hu : ContDiff ℝ ∞ u) (i : Fin n) (x : Rn n) :
    partialDeriv i (ballPotential s u) x - partialDeriv i (ballPotential r u) x =
      ∫ y, partialDeriv i (ballPotentialKernel r s) (x - y) • u y := by
  let k : Rn n → ℝ := fun y => ballPotentialKernel r s (x - y)
  have hk : ContDiff ℝ ∞ k :=
    (contDiff_ballPotentialKernel hr hs).comp (contDiff_const.sub contDiff_id)
  have hkc : HasCompactSupport k := .intro (isCompact_closedBall x (max r s)) fun y hy =>
    ballPotentialKernel_eq_zero hr hs (by simpa [dist_eq_norm'] using hy)
  have hv : Continuous fun y => fderiv ℝ u y (EuclideanSpace.single i 1) :=
    (contDiff_partialDeriv hu i).continuous
  have hk' : Continuous fun y => fderiv ℝ k y (EuclideanSpace.single i 1) :=
    (contDiff_partialDeriv hk i).continuous
  have e := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume) (f := k) (g := u)
    (v := EuclideanSpace.single i 1)
    ((hk'.smul hu.continuous).integrable_of_hasCompactSupport
      (hkc.fderiv_apply ℝ (EuclideanSpace.single i 1)).smul_right)
    ((hk.continuous.smul hv).integrable_of_hasCompactSupport hkc.smul_right)
    ((hk.continuous.smul hu.continuous).integrable_of_hasCompactSupport hkc.smul_right)
    (fun y _ => hk.differentiable (by simp) y) fun y _ => hu.differentiable (by simp) y
  rw [partialDeriv_ballPotential hu, partialDeriv_ballPotential hu,
    ballPotential_sub_eq_integral hr hs (contDiff_partialDeriv hu i)]
  refine e.trans ?_
  rw [← integral_neg]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have h : HasFDerivAt k ((fderiv ℝ (ballPotentialKernel r s) (x - y)).comp
      (-ContinuousLinearMap.id ℝ (Rn n))) y :=
    ((contDiff_ballPotentialKernel hr hs).differentiable (by simp) (x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_sub x)
  simp [h.fderiv, partialDeriv]

end Operators

end BVTheory
