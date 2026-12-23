/-
Mollification of functions with weak derivatives on a finite-dimensional vector space.
-/
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Mollification and weak derivatives

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`.  The
convolution of a locally integrable function with a test function is smooth, and its derivative
along `v` is the convolution with a weak derivative along `v`, the latter being spelled out as
integration by parts against all test functions.  Convolution with a probability density does not
increase an `L^p` norm, and mollifiers converge in `L^p`.

## Main results

* `FloerAnalysis.LP.fderiv_convolution_eq_convolution_of_weak`
* `FloerAnalysis.LP.eLpNorm_convolution_le_of_integral_eq_one`
* `FloerAnalysis.LP.tendsto_eLpNorm_normed_convolution_sub`
-/

open MeasureTheory Measure Filter Set Metric ContinuousLinearMap
open scoped Topology ENNReal ContDiff Convolution

noncomputable section

namespace FloerAnalysis.LP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- If `g` is a weak derivative of `f` along `v`, then the derivative along `v` of the convolution
of `f` with a test function is the convolution of `g` with the test function. -/
theorem fderiv_convolution_eq_convolution_of_weak {f g : E → F} {v : E}
    (hf : LocallyIntegrable f μ)
    (hweak : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, φ x • g x ∂μ = -∫ x, fderiv ℝ φ x v • f x ∂μ)
    {k : E → ℝ} (hk : ContDiff ℝ ∞ k) (hck : HasCompactSupport k) (x : E) :
    fderiv ℝ (k ⋆[lsmul ℝ ℝ, μ] f) x v = (k ⋆[lsmul ℝ ℝ, μ] g) x := by
  have hk1 : ContDiff ℝ 1 k := hk.of_le (by exact_mod_cast le_top)
  set L : (E →L[ℝ] ℝ) →L[ℝ] F →L[ℝ] E →L[ℝ] F := (lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompL E
    with hL
  have hd : HasFDerivAt (k ⋆[lsmul ℝ ℝ, μ] f) ((fderiv ℝ k ⋆[L, μ] f) x) x :=
    hck.hasFDerivAt_convolution_left (lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) hk1 hf x
  have hi : Integrable (fun t => L (fderiv ℝ k (x - t)) (f t)) μ :=
    ((hck.fderiv ℝ).convolutionExists_left L (hk1.continuous_fderiv one_ne_zero) hf x).integrable_swap
  rw [hd.fderiv, convolution_eq_swap, convolution_lsmul_swap, ContinuousLinearMap.integral_apply hi]
  have hcs : HasCompactSupport fun y => k (x - y) :=
    hck.comp_homeomorph (Homeomorph.subLeft x)
  rw [hweak (fun y => k (x - y)) (hk.comp (contDiff_const.sub contDiff_id)) hcs,
    ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h2 : HasFDerivAt (fun y => k (x - y))
      ((fderiv ℝ k (x - y)).comp (-ContinuousLinearMap.id ℝ E)) y :=
    ((hk1.differentiable one_ne_zero) (x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_sub x)
  simp [h2.fderiv, hL, precompL_apply]

/-- Convolution with a continuous probability density of compact support does not increase the
`L^p` norm. -/
theorem eLpNorm_convolution_le_of_integral_eq_one {f : E → F} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ (⊤ : ℝ≥0∞)) (hf : AEStronglyMeasurable f μ) {k : E → ℝ} (hk : Continuous k)
    (hck : HasCompactSupport k) (hk0 : ∀ x, 0 ≤ k x) (hk1 : ∫ x, k x ∂μ = 1) :
    eLpNorm (k ⋆[lsmul ℝ ℝ, μ] f) p μ ≤ eLpNorm f p μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  set r := p.toReal with hr
  have hr1 : 1 ≤ r := by
    simpa using ENNReal.toReal_mono hp' hp
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  set w : E → ℝ≥0∞ := fun t => ENNReal.ofReal (k t) with hw
  have hwm : Measurable w := (ENNReal.continuous_ofReal.comp hk).measurable
  have hw1 : ∫⁻ t, w t ∂μ = 1 := by
    rw [hw, ← ofReal_integral_eq_lintegral_ofReal (hk.integrable_of_hasCompactSupport hck)
      (Eventually.of_forall hk0), hk1, ENNReal.ofReal_one]
  set ν := μ.withDensity w with hν
  have : IsProbabilityMeasure ν := ⟨by rw [hν, withDensity_apply _ .univ, setLIntegral_univ, hw1]⟩
  have hνμ : ν ≪ μ := withDensity_absolutelyContinuous μ w
  have key : ∀ x, ‖(k ⋆[lsmul ℝ ℝ, μ] f) x‖ₑ ^ r ≤ ∫⁻ t, w t * ‖f (x - t)‖ₑ ^ r ∂μ := by
    intro x
    have hm : AEStronglyMeasurable (fun t => f (x - t)) μ :=
      hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left μ x)
    have h1 : ‖(k ⋆[lsmul ℝ ℝ, μ] f) x‖ₑ ≤ eLpNorm' (fun t => f (x - t)) 1 ν := by
      rw [convolution_def]
      refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
      simp only [eLpNorm', ENNReal.rpow_one, div_one]
      rw [hν, lintegral_withDensity_eq_lintegral_mul₀ hwm.aemeasurable hm.enorm]
      refine lintegral_congr fun t => ?_
      simp [enorm_smul, Real.enorm_eq_ofReal (hk0 t), hw]
    have h2 : eLpNorm' (fun t => f (x - t)) 1 ν ≤ eLpNorm' (fun t => f (x - t)) r ν :=
      eLpNorm'_le_eLpNorm'_of_exponent_le one_pos hr1 ν (hm.mono_ac hνμ)
    refine (ENNReal.rpow_le_rpow (h1.trans h2) hr0.le).trans (le_of_eq ?_)
    rw [eLpNorm', ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hr0.ne', ENNReal.rpow_one, hν,
      lintegral_withDensity_eq_lintegral_mul₀ hwm.aemeasurable (hm.enorm.pow_const r)]
    rfl
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp',
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp']
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  refine (lintegral_mono key).trans (le_of_eq ?_)
  rw [lintegral_lintegral_swap]
  · have hi : ∀ t, ∫⁻ x, w t * ‖f (x - t)‖ₑ ^ r ∂μ = w t * ∫⁻ x, ‖f x‖ₑ ^ r ∂μ := fun t => by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_sub_right_eq_self (fun y => ‖f y‖ₑ ^ r) t]
    simp_rw [hi]
    rw [lintegral_mul_const _ hwm, hw1, one_mul]
  · exact (hwm.comp measurable_snd).aemeasurable.mul
      ((hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub μ μ)).enorm.pow_const r)

/-- Mollifiers converge uniformly on a continuous function of compact support, hence in `L^p`,
and therefore converge in `L^p` on every `L^p` function, for finite `p`. -/
theorem tendsto_eLpNorm_normed_convolution_sub [CompleteSpace F] {ι : Type*} {φ : ι → ContDiffBump (0 : E)}
    {l : Filter ι} (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0)) {f : E → F} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≠ (⊤ : ℝ≥0∞)) (hf : MemLp f p μ) :
    Tendsto (fun i => eLpNorm (((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] f) - f) p μ) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε3 : ε / 3 ≠ 0 := (ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top).ne'
  obtain ⟨g, hcg, hfg, hg, hgp⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le hp' hε3
  set K := cthickening 1 (tsupport g) with hK
  have hKc : IsCompact K := hcg.isCompact.cthickening
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ : ℝ, 0 < δ ∧ (μ K) ^ p.toReal⁻¹ * ENNReal.ofReal δ ≤ ε / 3 := by
    have hfin : (μ K) ^ p.toReal⁻¹ ≠ (⊤ : ℝ≥0∞) :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hKc.measure_lt_top.ne
    have : Tendsto (fun δ : ℝ => (μ K) ^ p.toReal⁻¹ * ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto ENNReal.ofReal (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using ENNReal.Tendsto.const_mul h0 (Or.inr hfin)
    obtain ⟨δ, h1, h2⟩ := ((ENNReal.tendsto_nhds_zero.1 this (ε / 3)
      (pos_iff_ne_zero.2 hε3)).and self_mem_nhdsWithin).exists
    exact ⟨δ, h2, h1⟩
  obtain ⟨η, hη, hgη⟩ := Metric.uniformContinuous_iff.1
    (hcg.uniformContinuous_of_continuous hg) δ hδ
  filter_upwards [hφ.eventually (eventually_le_nhds (lt_min hη one_pos))] with i hi
  set k := (φ i).normed μ with hk
  have hmf : LocallyIntegrable f μ := hf.locallyIntegrable hp
  have hconv : ∀ h : E → F, LocallyIntegrable h μ → Continuous (k ⋆[lsmul ℝ ℝ, μ] h) := fun h hh =>
    (((φ i).hasCompactSupport_normed (μ := μ)).contDiff_convolution_left (lsmul ℝ ℝ)
      ((φ i).contDiff_normed (n := 1)) hh).continuous
  have e1 : eLpNorm ((k ⋆[lsmul ℝ ℝ, μ] f) - (k ⋆[lsmul ℝ ℝ, μ] g)) p μ ≤ ε / 3 := by
    have hsub : ((k ⋆[lsmul ℝ ℝ, μ] f) - (k ⋆[lsmul ℝ ℝ, μ] g)) =
        k ⋆[lsmul ℝ ℝ, μ] (f - g) := by
      funext x
      have hef := ((φ i).hasCompactSupport_normed (μ := μ)).convolutionExists_left (μ := μ)
        (lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) ((φ i).continuous_normed (μ := μ)) hmf x
      have heg := ((φ i).hasCompactSupport_normed (μ := μ)).convolutionExists_left (μ := μ)
        (lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) ((φ i).continuous_normed (μ := μ)) hg.locallyIntegrable x
      simp only [Pi.sub_apply, convolution_def]
      rw [← integral_sub hef.integrable heg.integrable]
      exact integral_congr_ae (Eventually.of_forall fun t => by simp [smul_sub, hk])
    rw [hsub]
    exact (eLpNorm_convolution_le_of_integral_eq_one hp hp'
      (hf.1.sub hg.aestronglyMeasurable) ((φ i).continuous_normed (μ := μ))
      ((φ i).hasCompactSupport_normed (μ := μ)) ((φ i).nonneg_normed (μ := μ)) ((φ i).integral_normed (μ := μ))).trans hfg
  have e2 : eLpNorm ((k ⋆[lsmul ℝ ℝ, μ] g) - g) p μ ≤ ε / 3 := by
    have hpt : ∀ x, ‖((k ⋆[lsmul ℝ ℝ, μ] g) - g) x‖ ≤ δ := fun x => by
      rw [Pi.sub_apply, ← dist_eq_norm]
      exact (φ i).dist_normed_convolution_le hg.aestronglyMeasurable fun y hy =>
        (hgη (lt_of_lt_of_le (mem_ball.1 hy) (hi.trans (min_le_left _ _)))).le
    have hsupp : ∀ x ∉ K, ((k ⋆[lsmul ℝ ℝ, μ] g) - g) x = 0 := fun x hx => by
      have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hx (self_subset_cthickening _ h)
      rw [Pi.sub_apply, (φ i).normed_convolution_eq_right, sub_self]
      intro y hy
      rw [hgx]
      refine image_eq_zero_of_notMem_tsupport fun h => hx ?_
      refine mem_cthickening_of_dist_le x y 1 _ h ?_
      rw [dist_comm]
      exact (mem_ball.1 hy).le.trans (hi.trans (min_le_right _ _))
    rw [← eLpNorm_restrict_eq_of_support_subset (s := K) fun x hx => by_contra fun h => hx (hsupp x h)]
    refine (eLpNorm_le_of_ae_bound (Eventually.of_forall hpt)).trans ?_
    rwa [restrict_apply_univ]
  have e3 : eLpNorm (g - f) p μ ≤ ε / 3 := by rwa [eLpNorm_sub_comm]
  have hsplit : (k ⋆[lsmul ℝ ℝ, μ] f) - f = ((k ⋆[lsmul ℝ ℝ, μ] f) - (k ⋆[lsmul ℝ ℝ, μ] g)) +
      (((k ⋆[lsmul ℝ ℝ, μ] g) - g) + (g - f)) := by abel
  rw [hsplit]
  have m1 : AEStronglyMeasurable ((k ⋆[lsmul ℝ ℝ, μ] f) - (k ⋆[lsmul ℝ ℝ, μ] g)) μ :=
    ((hconv f hmf).sub (hconv g hg.locallyIntegrable)).aestronglyMeasurable
  have m2 : AEStronglyMeasurable ((k ⋆[lsmul ℝ ℝ, μ] g) - g) μ :=
    ((hconv g hg.locallyIntegrable).sub hg).aestronglyMeasurable
  have m3 : AEStronglyMeasurable (g - f) μ := hg.aestronglyMeasurable.sub hf.1
  refine (eLpNorm_add_le m1 (m2.add m3) hp).trans ?_
  refine (add_le_add e1 ((eLpNorm_add_le m2 m3 hp).trans (add_le_add e2 e3))).trans (le_of_eq ?_)
  rw [← add_assoc, ENNReal.add_thirds]

end FloerAnalysis.LP
