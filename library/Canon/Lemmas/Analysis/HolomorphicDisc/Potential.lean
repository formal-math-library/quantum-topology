/-
Solutions of the Cauchy-Riemann equation near a point, translation invariant and bounded on `L⁴`.
-/
import Canon.Lemmas.FloerAnalysis.TR.DbarEstimates
import Canon.Lemmas.RiemannSurface.Similarity.CauchyTransform

/-!
# The cut-off Cauchy kernel

Convolution with the Cauchy kernel `1 / (2π z)`, cut off outside the disc of radius four, solves the
Cauchy-Riemann equation near a point, commutes with translations and is bounded on `L⁴`.

## Main results

* `HolomorphicDisc.dbar_convolution`: the Cauchy-Riemann operator of a potential.
* `HolomorphicDisc.exists_eLpNorm_fderiv_convolution_le`: the bound for the derivative of a
  potential in `L⁴`.
* `HolomorphicDisc.exists_enorm_convolution_le`: the bound for the values of a potential.
-/

open MeasureTheory Filter Metric ContinuousLinearMap Complex
open scoped NNReal Topology Convolution ContDiff

noncomputable section

namespace HolomorphicDisc

/-- A smooth function that is one on the disc of radius four. -/
def cutoff : ContDiffBump (0 : ℂ) := ⟨4, 5, by norm_num, by norm_num⟩

/-- The Cauchy kernel `1 / (2π z)`, cut off. -/
def kernel (z : ℂ) : ℂ := cutoff z • CauchyTransform.kernel z

/-- What the Cauchy-Riemann operator makes of the kernel off the origin. -/
def tail (z : ℂ) : ℂ := CauchyTransform.dbar (fun z => (cutoff z : ℂ)) z * CauchyTransform.kernel z

theorem integrable_kernel : Integrable kernel :=
  CauchyTransform.locallyIntegrable_kernel.integrable_smul_left_of_hasCompactSupport
    cutoff.continuous cutoff.hasCompactSupport

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W]

/-- The derivative of the potential of a test function is the potential of its derivative. -/
theorem fderiv_convolution {σ : ℂ → W} (hσ : ContDiff ℝ 1 σ) (hc : HasCompactSupport σ) (z v : ℂ) :
    fderiv ℝ (kernel ⋆[lsmul ℝ ℂ, volume] σ) z v =
      (kernel ⋆[lsmul ℝ ℂ, volume] fun ζ => fderiv ℝ σ ζ v) z := by
  rw [(hc.hasFDerivAt_convolution_right (lsmul ℝ ℂ) integrable_kernel.locallyIntegrable hσ
      z).fderiv,
    convolution_precompR_apply _ integrable_kernel.locallyIntegrable (hc.fderiv ℝ)
      (hσ.continuous_fderiv one_ne_zero)]

/-- The potential of a test function nearly solves the Cauchy-Riemann equation. -/
theorem dbar_convolution {σ : ℂ → ℂ} (hσ : ContDiff ℝ 1 σ) (hc : HasCompactSupport σ) (z : ℂ) :
    CauchyTransform.dbar (kernel ⋆[lsmul ℝ ℂ, volume] σ) z =
      σ z + (tail ⋆[lsmul ℝ ℂ, volume] σ) z := by
  have hχ : ContDiff ℝ 1 fun z => (cutoff z : ℂ) := ofRealCLM.contDiff.comp cutoff.contDiff
  have hχc : HasCompactSupport fun z => (cutoff z : ℂ) :=
    cutoff.hasCompactSupport.comp_left ofReal_zero
  set φ : ℂ → ℂ := fun ζ => (cutoff ζ : ℂ) * σ (z - ζ) with hφ
  have hσz : ContDiff ℝ 1 fun ζ => σ (z - ζ) := hσ.comp (contDiff_const.sub contDiff_id)
  have hφd : ContDiff ℝ 1 φ := hχ.mul hσz
  have h := CauchyTransform.integral_dbar_mul_inv hφd hχc.mul_right
  have hd : ∀ ζ v, fderiv ℝ φ ζ v =
      fderiv ℝ (fun z => (cutoff z : ℂ)) ζ v * σ (z - ζ) - cutoff ζ * fderiv ℝ σ (z - ζ) v := by
    intro ζ v
    have h1 : HasFDerivAt (fun ζ => σ (z - ζ)) _ ζ :=
      (hσ.differentiable one_ne_zero (z - ζ)).hasFDerivAt.comp ζ ((hasFDerivAt_id ζ).const_sub z)
    have h2 : HasFDerivAt φ _ ζ := (hχ.differentiable one_ne_zero ζ).hasFDerivAt.mul h1
    rw [h2.fderiv]
    simp
    ring
  have hi1 : Integrable fun ζ => tail ζ * σ (z - ζ) := by
    have h1 : Continuous fun ζ => CauchyTransform.dbar (fun z => (cutoff z : ℂ)) ζ * σ (z - ζ) :=
      (((hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const).add
        (continuous_const.mul ((hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const))).mul
        hσz.continuous
    refine (CauchyTransform.locallyIntegrable_kernel.integrable_smul_right_of_hasCompactSupport h1
      (hc.comp_homeomorph (Homeomorph.subLeft z)).mul_left).congr (ae_of_all _ fun ζ => ?_)
    simp only [tail, smul_eq_mul]
    ring
  have hi2 : ∀ v, Integrable fun ζ => kernel ζ * fderiv ℝ σ (z - ζ) v := fun v => by
    refine integrable_kernel.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      (((hσ.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)).clm_apply
        continuous_const) ?_
    exact ((hc.fderiv ℝ).comp_left (g := fun T : ℂ →L[ℝ] ℂ => T v) rfl).comp_homeomorph
      (Homeomorph.subLeft z)
  have e : ∀ ζ, tail ζ * σ (z - ζ) - (kernel ζ * fderiv ℝ σ (z - ζ) 1 +
      I * (kernel ζ * fderiv ℝ σ (z - ζ) I)) =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (CauchyTransform.dbar φ ζ * ζ⁻¹) := fun ζ => by
    simp only [CauchyTransform.dbar, hd, tail, kernel, CauchyTransform.kernel, real_smul, mul_inv]
    ring
  have h2 : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have h3 : (cutoff 0 : ℂ) = 1 := by
    rw [cutoff.one_of_mem_closedBall (mem_closedBall_self (by norm_num [cutoff])), ofReal_one]
  have h4 := integral_sub hi1 ((hi2 1).add ((hi2 I).const_mul I))
  simp only [Pi.add_apply, e] at h4
  rw [integral_const_mul, h, integral_add (hi2 1) ((hi2 I).const_mul I), integral_const_mul] at h4
  simp only [CauchyTransform.dbar, fderiv_convolution hσ hc, convolution_def, lsmul_apply,
    smul_eq_mul]
  have h5 : φ 0 = σ z := by simp only [hφ, h3, one_mul, sub_zero]
  rw [h5, neg_mul, mul_neg, ← mul_assoc, inv_mul_cancel₀ h2, one_mul] at h4
  linear_combination h4

theorem tail_eq_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) 4) : tail z = 0 := by
  have h : (fun z => (cutoff z : ℂ)) =ᶠ[𝓝 z] fun _ => 1 := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    rw [cutoff.one_of_mem_closedBall (ball_subset_closedBall hw), ofReal_one]
  simp [tail, CauchyTransform.dbar, h.fderiv_eq]

theorem continuous_tail : Continuous tail := by
  have hχ : ContDiff ℝ 1 fun z => (cutoff z : ℂ) := ofRealCLM.contDiff.comp cutoff.contDiff
  have h1 : Continuous (CauchyTransform.dbar fun z => (cutoff z : ℂ)) :=
    ((hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const).add
      (continuous_const.mul ((hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const))
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · exact continuousAt_const.congr (EventuallyEq.symm ((ball_mem_nhds (0 : ℂ)
      (show (0 : ℝ) < 4 by norm_num)) |> eventually_of_mem <| fun _ h => tail_eq_zero h))
  · refine h1.continuousAt.mul ?_
    unfold CauchyTransform.kernel
    exact (continuousAt_const.mul continuousAt_id).inv₀
      (mul_ne_zero (ofReal_ne_zero.2 (by positivity)) hz)

theorem hasCompactSupport_tail : HasCompactSupport tail := by
  have hχc : HasCompactSupport fun z => (cutoff z : ℂ) :=
    cutoff.hasCompactSupport.comp_left ofReal_zero
  have h1 : ∀ v : ℂ, HasCompactSupport fun z => fderiv ℝ (fun z => (cutoff z : ℂ)) z v := fun v =>
    (hχc.fderiv ℝ).comp_left (g := fun T : ℂ →L[ℝ] ℂ => T v) rfl
  exact HasCompactSupport.mul_right ((h1 1).add (h1 I).mul_left)

/-- Convolution with a continuous function of compact support is bounded on `L⁴`. -/
theorem exists_eLpNorm_convolution_le {h : ℂ → ℂ} (hh : Continuous h) (hc : HasCompactSupport h) :
    ∃ C : ℝ≥0, ∀ σ : ℂ → ℂ, Continuous σ → HasCompactSupport σ →
      eLpNorm (h ⋆[lsmul ℝ ℂ, volume] σ) 4 volume ≤ C * eLpNorm σ 4 volume := by
  set m := ∫ z, ‖h z‖ with hm
  have hm0 : 0 ≤ m := integral_nonneg fun z => norm_nonneg _
  set k : ℂ → ℝ := fun z => (‖h z‖ + cutoff.normed volume z) / (m + 1) with hk
  have hkc : Continuous k := (hh.norm.add cutoff.continuous_normed).div_const _
  have hks : HasCompactSupport k := by
    simp only [hk, div_eq_mul_inv]
    exact (hc.norm.add cutoff.hasCompactSupport_normed).mul_right
  have hk0 : ∀ z, 0 ≤ k z := fun z =>
    div_nonneg (add_nonneg (norm_nonneg _) (cutoff.nonneg_normed z)) (by linarith)
  have hk1 : ∫ z, k z = 1 := by
    simp only [hk]
    rw [integral_div, integral_add (hh.norm.integrable_of_hasCompactSupport hc.norm)
      cutoff.integrable_normed, cutoff.integral_normed, ← hm, div_self (by linarith)]
  refine ⟨(m + 1).toNNReal, fun σ hσ hσc => ?_⟩
  have h1 := FloerAnalysis.LP.eLpNorm_convolution_le_of_integral_eq_one (p := 4) (by norm_num)
    (by norm_num) (μ := (volume : Measure ℂ)) (f := fun z => ‖σ z‖) hσ.norm.aestronglyMeasurable
    hkc hks hk0 hk1
  rw [eLpNorm_norm] at h1
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun z => ?_) _).trans
    (mul_le_mul_right h1 _)
  have hσz : Continuous fun ζ => ‖σ (z - ζ)‖ := (hσ.comp (continuous_const.sub continuous_id)).norm
  have hi : Integrable fun ζ => k ζ * ‖σ (z - ζ)‖ :=
    (hkc.mul hσz).integrable_of_hasCompactSupport hks.mul_right
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith))
  rw [convolution_def, convolution_def, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul _) (ae_of_all _ fun ζ => ?_)
  rw [lsmul_apply, norm_smul, lsmul_apply, smul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  simp only [hk]
  rw [mul_div_cancel₀ _ (by linarith)]
  exact le_add_of_nonneg_right (cutoff.nonneg_normed ζ)

theorem hasCompactSupport_kernel : HasCompactSupport kernel :=
  cutoff.hasCompactSupport.smul_right

theorem support_kernel_subset : kernel.support ⊆ closedBall 0 5 := fun z hz => by
  refine ball_subset_closedBall (?_ : z ∈ ball 0 cutoff.rOut)
  rw [← cutoff.support_eq]
  exact fun h => hz (by simp [kernel, h])

/-- Potentials of test functions are test functions. -/
theorem contDiff_convolution {σ : ℂ → W} (hσ : ContDiff ℝ ∞ σ) (hc : HasCompactSupport σ) :
    ContDiff ℝ ∞ (kernel ⋆[lsmul ℝ ℂ, volume] σ) ∧
      HasCompactSupport (kernel ⋆[lsmul ℝ ℂ, volume] σ) :=
  ⟨hc.contDiff_convolution_right _ integrable_kernel.locallyIntegrable hσ,
    hasCompactSupport_kernel.convolution _ hc⟩

/-- The Cauchy-Riemann operator of a potential is bounded on `L⁴`. -/
theorem exists_eLpNorm_dbar_convolution_le : ∃ C : ℝ≥0, ∀ σ : ℂ → ℂ, ContDiff ℝ ∞ σ →
    HasCompactSupport σ → eLpNorm (fun z => fderiv ℝ (kernel ⋆[lsmul ℝ ℂ, volume] σ) z 1 +
      I * fderiv ℝ (kernel ⋆[lsmul ℝ ℂ, volume] σ) z I) 4 volume ≤ C * eLpNorm σ 4 volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_convolution_le continuous_tail hasCompactSupport_tail
  refine ⟨1 + C, fun σ hσ hc => ?_⟩
  have e : (fun z => fderiv ℝ (kernel ⋆[lsmul ℝ ℂ, volume] σ) z 1 +
      I * fderiv ℝ (kernel ⋆[lsmul ℝ ℂ, volume] σ) z I) = σ + (tail ⋆[lsmul ℝ ℂ, volume] σ) :=
    funext fun z => dbar_convolution (hσ.of_le (by simp)) hc z
  rw [e, ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
  refine (eLpNorm_add_le hσ.continuous.aestronglyMeasurable ?_ (by norm_num)).trans
    (add_le_add le_rfl (hC σ hσ.continuous hc))
  exact (hc.continuous_convolution_right _ continuous_tail.locallyIntegrable
    hσ.continuous).aestronglyMeasurable

/-- The derivative of a potential is bounded on `L⁴`. -/
theorem exists_eLpNorm_fderiv_convolution_le : ∃ C : ℝ≥0, ∀ σ : ℂ → ℂ, ContDiff ℝ ∞ σ →
    HasCompactSupport σ → eLpNorm (fderiv ℝ (kernel ⋆[lsmul ℝ ℂ, volume] σ)) 4 volume ≤
      C * eLpNorm σ 4 volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_dbar_convolution_le
  obtain ⟨C', hC'⟩ := FloerAnalysis.LP.exists_eLpNorm_fderiv_le (p := 4) (by norm_num) (by norm_num)
  refine ⟨C' * C, fun σ hσ hc => ?_⟩
  obtain ⟨h1, h2⟩ := contDiff_convolution hσ hc
  rw [ENNReal.coe_mul, mul_assoc]
  exact (hC' _ h1 h2).trans (mul_le_mul_right (hC σ hσ hc) _)

/-- Potentials are bounded by the norm in `L⁴`. -/
theorem exists_enorm_convolution_le : ∃ C : ℝ≥0, ∀ σ : ℂ → ℂ, ContDiff ℝ ∞ σ →
    HasCompactSupport σ → ∀ z, ‖(kernel ⋆[lsmul ℝ ℂ, volume] σ) z‖ₑ ≤ C * eLpNorm σ 4 volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_dbar_convolution_le
  obtain ⟨C', hC'⟩ := FloerAnalysis.exists_enorm_le_dbar_four 11
  let θ : ContDiffBump (0 : ℂ) := ⟨5, 6, by norm_num, by norm_num⟩
  refine ⟨C' * C, fun σ hσ hc z => ?_⟩
  set τ : ℂ → ℂ := fun x => θ x • σ (x + z) with hτ
  have hτs : ContDiff ℝ ∞ τ := θ.contDiff.smul (hσ.comp (contDiff_id.add contDiff_const))
  have hτc : HasCompactSupport τ := θ.hasCompactSupport.smul_right
  have h1 : (kernel ⋆[lsmul ℝ ℂ, volume] σ) z = (kernel ⋆[lsmul ℝ ℂ, volume] τ) 0 := by
    rw [convolution_def, convolution_def]
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    by_cases h : ζ ∈ closedBall (0 : ℂ) 5
    · have h' : θ (0 - ζ) = 1 := θ.one_of_mem_closedBall (by simpa using h)
      simp only [hτ, h', one_smul, sub_add_eq_add_sub, zero_add]
    · have h' : kernel ζ = 0 := by_contra fun h' => h (support_kernel_subset h')
      simp [h']
  have h2 : (kernel ⋆[lsmul ℝ ℂ, volume] τ).support ⊆ closedBall 0 11 := by
    refine (support_convolution_subset _).trans ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have ha' := support_kernel_subset ha
    have hb' : b ∈ ball (0 : ℂ) 6 := by
      rw [← show θ.rOut = 6 from rfl, ← θ.support_eq]
      exact fun h => hb (by simp [hτ, h])
    rw [mem_ball_zero_iff] at hb'
    rw [mem_closedBall_zero_iff] at ha' ⊢
    exact (norm_add_le _ _).trans (by linarith)
  have h3 : eLpNorm τ 4 volume ≤ eLpNorm σ 4 volume := by
    rw [← eLpNorm_comp_measurePreserving (p := 4) hσ.continuous.aestronglyMeasurable
      (measurePreserving_add_right volume z)]
    refine eLpNorm_mono fun x => ?_
    rw [hτ, norm_smul, Real.norm_of_nonneg θ.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) θ.le_one
  rw [h1, ENNReal.coe_mul, mul_assoc]
  exact (hC' _ (contDiff_convolution hτs hτc).1 h2 0).trans
    (mul_le_mul_right ((hC τ hτs hτc).trans (mul_le_mul_right h3 _)) _)

end HolomorphicDisc
