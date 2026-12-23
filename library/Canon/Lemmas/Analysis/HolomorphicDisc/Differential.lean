/-
The differential of a potential.
-/
import Canon.Lemmas.Analysis.HolomorphicDisc.Operators
import Canon.Lemmas.FloerAnalysis.LP.Reflection

/-!
# The differential of a potential

A Lipschitz map with support in the unit disc is there the potential of its Cauchy-Riemann
derivative.

## Main definitions

* `HolomorphicDisc.potentialFDeriv`: the differential of the potential of a map in `L⁴`.

## Main result

* `HolomorphicDisc.potential_of_lipschitz`: the potential of the Cauchy-Riemann derivative and its
  differential.
-/

open Complex ContinuousLinearMap Filter MeasureTheory Metric Set Topology
open scoped ContDiff Convolution ENNReal NNReal

noncomputable section

namespace HolomorphicDisc

private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W]

/-- The Cauchy-Riemann operator on differentials. -/
def dbar : (ℂ →L[ℝ] W) →L[ℝ] W := apply ℝ W 1 + lsmul ℝ ℂ I ∘L apply ℝ W I

theorem dbar_apply (A : ℂ →L[ℝ] W) : dbar A = A 1 + I • A I := rfl

/-- The Cauchy-Riemann derivative of a test function. -/
def testDbar (σ : testFunctions W) : testFunctions W :=
  ⟨fun z => dbar (fderiv ℝ (σ : ℂ → W) z),
    dbar.contDiff.comp (σ.2.1.fderiv_right (by simp)), (σ.2.2.fderiv ℝ).comp_left (map_zero dbar)⟩

variable [FiniteDimensional ℝ W]

/-- A test function is the potential of its Cauchy-Riemann derivative. -/
theorem potential_testDbar {σ : testFunctions W} (hσ : (σ : ℂ → W).support ⊆ closedBall 0 2) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : testPotential (testDbar σ) z = (σ : ℂ → W) z := by
  have hc := σ.2.1.of_le (m := 1) (by simp)
  have h (v : ℂ) : Integrable fun ζ => kernel ζ • fderiv ℝ (σ : ℂ → W) (z - ζ) v :=
    integrable_kernel.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      (((σ.2.1.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)).clm_apply
        continuous_const)
      (((σ.2.2.fderiv ℝ).comp_left (g := fun T : ℂ →L[ℝ] W => T v) rfl).comp_homeomorph
        (Homeomorph.subLeft z))
  rw [← fderiv_convolution_add σ.2.1 σ.2.2 hσ hz, fderiv_convolution hc σ.2.2,
    fderiv_convolution hc σ.2.2, convolution_def, convolution_def, ← integral_smul]
  refine (integral_congr_ae (ae_of_all _ fun ζ => ?_)).trans (integral_add (h 1) ((h I).smul I))
  simp [testDbar, dbar_apply, smul_comm I]

/-- The differential of the potential of a map in `L⁴`. -/
def potentialFDeriv : Lp W 4 (volume : Measure ℂ) →L[ℝ] Lp (ℂ →L[ℝ] W) 4 (volume : Measure ℂ) :=
  (lsmul ℝ ℂ : ℂ →L[ℝ] W →L[ℝ] W).flip.compLpL 4 volume ∘L potentialDeriv -
    (smulRightL ℝ ℂ W imCLM ∘L lsmul ℝ ℂ I).compLpL 4 volume

theorem coeFn_potentialFDeriv (f : Lp W 4 (volume : Measure ℂ)) :
    ∀ᵐ t, ∀ z, potentialFDeriv f t z = z • potentialDeriv f t - z.im • I • f t := by
  filter_upwards [Lp.coeFn_sub ((lsmul ℝ ℂ : ℂ →L[ℝ] W →L[ℝ] W).flip.compLpL 4 volume
    (potentialDeriv f)) ((smulRightL ℝ ℂ W imCLM ∘L lsmul ℝ ℂ I).compLpL 4 volume f),
    coeFn_compLpL (lsmul ℝ ℂ : ℂ →L[ℝ] W →L[ℝ] W).flip (potentialDeriv f),
    coeFn_compLpL (smulRightL ℝ ℂ W imCLM ∘L lsmul ℝ ℂ I) f] with t h1 h2 h3 z
  show ((lsmul ℝ ℂ : ℂ →L[ℝ] W →L[ℝ] W).flip.compLpL 4 volume (potentialDeriv f) -
    (smulRightL ℝ ℂ W imCLM ∘L lsmul ℝ ℂ I).compLpL 4 volume f : Lp _ 4 volume) t z = _
  rw [h1, Pi.sub_apply, h2, h3]
  rfl

/-- The differential of a test function in the disc. -/
theorem potentialFDeriv_testDbar {σ : testFunctions W}
    (hσ : (σ : ℂ → W).support ⊆ closedBall 0 2) :
    ∀ᵐ t, t ∈ ball (0 : ℂ) 1 → potentialFDeriv (toL4 (testDbar σ)) t = fderiv ℝ (σ : ℂ → W) t := by
  have h1 := potentialDeriv_toL4 (testDbar σ)
  filter_upwards [coeFn_potentialFDeriv (toL4 (testDbar σ)),
    (memLp_testFunctions (testDbar σ)).coeFn_toLp,
    (memLp_fderiv_convolution (testDbar σ)).coeFn_toLp] with t h2 h3 h4 ht
  have h5 : (kernel ⋆[lsmul ℝ ℂ, volume] (testDbar σ : ℂ → W)) =ᶠ[𝓝 t] σ := by
    filter_upwards [isOpen_ball.mem_nhds ht] with z hz using potential_testDbar hσ hz
  have h6 : potentialDeriv (toL4 (testDbar σ)) t = fderiv ℝ (σ : ℂ → W) t 1 := by
    rw [h1, ← h5.fderiv_eq]
    exact h4
  have h7 : toL4 (testDbar σ) t = dbar (fderiv ℝ (σ : ℂ → W) t) := h3
  ext z
  have h8 : fderiv ℝ (σ : ℂ → W) t z =
      z.re • fderiv ℝ (σ : ℂ → W) t 1 + z.im • fderiv ℝ (σ : ℂ → W) t I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp
  have h9 (r : ℝ) (x : W) : (r : ℂ) • x = r • x := IsScalarTower.algebraMap_smul ℂ r x
  rw [h2, h6, h7, dbar_apply, h8]
  nth_rw 1 [← re_add_im z]
  rw [add_smul, mul_smul, smul_add, smul_add, smul_smul I I, I_mul_I, neg_one_smul, smul_neg,
    h9, h9]
  abel

/-- A Lipschitz map with support in the disc is the potential of its Cauchy-Riemann derivative. -/
theorem potential_of_lipschitz {u : ℂ → W} {K : ℝ≥0} (hu : LipschitzWith K u)
    (hs : tsupport u ⊆ ball 0 1) {f : Lp W 4 (volume : Measure ℂ)}
    (hf : ∀ᵐ t, f t = dbar (fderiv ℝ u t)) :
    (∀ t ∈ ball (0 : ℂ) 1, potential f t = u t) ∧
      ∀ᵐ t, t ∈ ball (0 : ℂ) 1 → potentialFDeriv f t = fderiv ℝ u t := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  have hc : HasCompactSupport u := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℂ) 1) ((subset_tsupport u).trans (hs.trans ball_subset_closedBall))
  let φ (n : ℕ) : ContDiffBump (0 : ℂ) := ⟨1 / (2 * (n + 1)), 1 / (n + 1), by positivity, by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith⟩
  have hφ0 : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hφ1 (n : ℕ) : (φ n).rOut ≤ 1 := by
    show (1 : ℝ) / (n + 1) ≤ 1
    rw [div_le_one (by positivity)]
    simp
  let σ (n : ℕ) : testFunctions W := ⟨(φ n).normed volume ⋆[lsmul ℝ ℝ, volume] u,
    (φ n).hasCompactSupport_normed.contDiff_convolution_left _ (φ n).contDiff_normed
      hu.continuous.locallyIntegrable, (φ n).hasCompactSupport_normed.convolution _ hc⟩
  have hσ (n : ℕ) : (σ n : ℂ → W).support ⊆ closedBall 0 2 := by
    refine (support_convolution_subset _).trans ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [(φ n).support_normed_eq, mem_ball_zero_iff] at hx
    have hy' := mem_ball_zero_iff.1 (hs (subset_tsupport u hy))
    exact mem_closedBall_zero_iff.2 ((norm_add_le x y).trans (by linarith [hφ1 n]))
  have hσd (n : ℕ) : fderiv ℝ (σ n : ℂ → W) =
      (φ n).normed volume ⋆[lsmul ℝ ℝ, volume] fderiv ℝ u :=
    funext fun x => (FloerAnalysis.LP.hasFDerivAt_normed_convolution_of_lipschitz (φ n) hu x).fderiv
  have hm : MemLp (fderiv ℝ u) 4 (volume : Measure ℂ) := (hc.fderiv ℝ).memLp_of_bound
    (measurable_fderiv ℝ u).aestronglyMeasurable K (ae_of_all _ fun _ =>
      norm_fderiv_le_of_lipschitz ℝ hu)
  have hmσ (n : ℕ) : MemLp (fderiv ℝ (σ n : ℂ → W)) 4 (volume : Measure ℂ) :=
    ((σ n).2.1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport ((σ n).2.2.fderiv ℝ)
  have hlim : Tendsto (fun n => (hmσ n).toLp _) atTop (𝓝 (hm.toLp _)) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hmσ _ hm).2 ?_
    simp only [hσd]
    exact FloerAnalysis.LP.tendsto_eLpNorm_normed_convolution_sub hφ0 (by norm_num) (by norm_num) hm
  have hdb : Tendsto (fun n => toL4 (testDbar (σ n))) atTop (𝓝 f) := by
    have h1 : f = (dbar (W := W)).compLpL 4 volume (hm.toLp _) := by
      refine Lp.ext ?_
      filter_upwards [hf, hm.coeFn_toLp, coeFn_compLpL (dbar (W := W)) (hm.toLp _)] with t h3 h4 h5
      rw [h5, h4, h3]
    have h2 (n : ℕ) : toL4 (testDbar (σ n)) =
        (dbar (W := W)).compLpL 4 volume ((hmσ n).toLp _) := by
      refine Lp.ext ?_
      filter_upwards [(memLp_testFunctions (testDbar (σ n))).coeFn_toLp, (hmσ n).coeFn_toLp,
        coeFn_compLpL (dbar (W := W)) ((hmσ n).toLp _)] with t h3 h4 h5
      rw [h5, h4]
      exact h3
    simp only [h1, h2]
    exact ((dbar (W := W)).compLpL 4 (volume : Measure ℂ)).continuous.continuousAt.tendsto.comp hlim
  refine ⟨fun t ht => ?_, ?_⟩
  · have h1 : Tendsto (fun n => potential (toL4 (testDbar (σ n))) t) atTop (𝓝 (potential f t)) :=
      ((continuous_eval_const t).comp potential.continuous).continuousAt
        |>.tendsto.comp hdb
    refine tendsto_nhds_unique h1 ?_
    have h2 (n : ℕ) : potential (toL4 (testDbar (σ n))) t = (σ n : ℂ → W) t := by
      rw [potential_toL4, potential_testDbar (hσ n) ht]
    simp only [h2]
    exact ContDiffBump.convolution_tendsto_right_of_continuous hφ0 hu.continuous t
  · have h1 := (LpToLpRestrictCLM ℂ (ℂ →L[ℝ] W) ℝ volume 4 (ball 0 1)).continuous
    have h2 := tendsto_nhds_unique ((h1.comp potentialFDeriv.continuous).continuousAt.tendsto.comp
      hdb) ((h1.continuousAt.tendsto.comp hlim).congr fun n => Lp.ext ?_)
    · refine (ae_restrict_iff' measurableSet_ball).1 ?_
      have h3 := LpToLpRestrictCLM_coeFn ℝ (ball (0 : ℂ) 1) (potentialFDeriv f)
      have h4 := LpToLpRestrictCLM_coeFn ℝ (ball (0 : ℂ) 1) (hm.toLp _)
      filter_upwards [h3, h4, ae_restrict_of_ae hm.coeFn_toLp] with t h5 h6 h7
      rw [← h5, ← h7, ← h6]
      exact congrArg (fun g : Lp (ℂ →L[ℝ] W) 4 (volume.restrict (ball (0 : ℂ) 1)) => g t) h2
    · have h3 := LpToLpRestrictCLM_coeFn ℝ (ball (0 : ℂ) 1)
        (potentialFDeriv (toL4 (testDbar (σ n))))
      have h4 := LpToLpRestrictCLM_coeFn ℝ (ball (0 : ℂ) 1) ((hmσ n).toLp _)
      refine h4.trans (EventuallyEq.trans ?_ h3.symm)
      filter_upwards [(ae_restrict_iff' measurableSet_ball).2 (potentialFDeriv_testDbar (hσ n)),
        ae_restrict_of_ae (hmσ n).coeFn_toLp] with t h5 h6
      rw [h5, h6]

end HolomorphicDisc
