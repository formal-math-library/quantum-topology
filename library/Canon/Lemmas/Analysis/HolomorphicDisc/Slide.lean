/-
Slides of a half disc along its edge.
-/
import Canon.Lemmas.Analysis.HolomorphicDisc.HalfDisc

/-!
# Slides of a half disc along its edge

The maps `t ↦ t + τ θ(t) i`, for a smooth function `θ` with compact support and small real `τ`, move
the points of the half plane `0 ≤ re t` along its edge.

## Main definitions

* `HolomorphicDisc.slide θ τ`: this map.
-/

open Complex ContinuousLinearMap Filter MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace HolomorphicDisc

private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- A map that does not contract distances too much does not expand volumes too much. -/
theorem map_le_of_antilipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {f : E → E} {K : ℝ≥0} (hf : AntilipschitzWith K f) (hm : Measurable f) :
    μ.map f ≤ (K : ℝ≥0∞) ^ finrank ℝ E • μ := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.map_apply hm hs, Measure.smul_apply, smul_eq_mul,
    Measure.isAddLeftInvariant_eq_smul μ (Measure.hausdorffMeasure (finrank ℝ E)),
    Measure.smul_apply, Measure.smul_apply, mul_smul_comm]
  gcongr
  simpa using hf.hausdorffMeasure_preimage_le (Nat.cast_nonneg (finrank ℝ E)) s

/-- The point `t + τ θ(t) i`. -/
def slide (θ : ℂ → ℝ) (τ : ℝ) (t : ℂ) : ℂ := t + (τ * θ t) • I

variable {θ : ℂ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)

theorem slide_re (τ : ℝ) (t : ℂ) : (slide θ τ t).re = t.re := by simp [slide]

theorem slide_of_notMem (τ : ℝ) {t : ℂ} (ht : t ∉ tsupport θ) : slide θ τ t = t := by
  simp [slide, image_eq_zero_of_notMem_tsupport ht]

/-- The differential of a slide. -/
def slideDeriv (θ : ℂ → ℝ) (τ : ℝ) (t : ℂ) : ℂ →L[ℝ] ℂ := .id ℝ ℂ + (τ • fderiv ℝ θ t).smulRight I

include hθ in
theorem hasFDerivAt_slide (τ : ℝ) (t : ℂ) : HasFDerivAt (slide θ τ) (slideDeriv θ τ t) t :=
  (hasFDerivAt_id t).add (((hθ.differentiable (by simp) t).hasFDerivAt.const_mul τ).smul_const I)

include hθ in
theorem continuous_slideDeriv (τ : ℝ) : Continuous (slideDeriv θ τ) := continuous_const.add
  (((smulRightL ℝ ℂ ℂ).flip I).continuous.comp ((hθ.continuous_fderiv (by simp)).const_smul τ))

include hθ hc in
/-- Small slides are injective, with bounds, and preserve a neighbourhood of the support. -/
theorem eventually_slide {K : Set ℂ} (hK : IsOpen K) (hθK : tsupport θ ⊆ K) : ∀ᶠ τ in 𝓝 (0 : ℝ),
    AntilipschitzWith 2 (slide θ τ) ∧ (∀ t, ‖slideDeriv θ τ t - .id ℝ ℂ‖ ≤ 1 / 2) ∧
      MapsTo (slide θ τ) K K := by
  obtain ⟨L, hL⟩ := (hθ.of_le (m := 1) (by simp)).lipschitzWith_of_hasCompactSupport hc one_ne_zero
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hθ.continuous
  obtain ⟨d, hd, hdK⟩ := hc.isCompact.exists_thickening_subset_open hK hθK
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  filter_upwards [ball_mem_nhds (0 : ℝ) (lt_min (by positivity : 0 < 1 / (2 * (L + 1) : ℝ))
    (by positivity : 0 < d / (M + 1)))] with τ hτ
  rw [mem_ball_zero_iff, lt_min_iff, Real.norm_eq_abs] at hτ
  have hτL : |τ| * L ≤ 1 / 2 := by
    have h1 := (lt_div_iff₀ (by positivity)).1 hτ.1
    nlinarith [abs_nonneg τ]
  have hτM : |τ| * M < d := by
    have h1 := (lt_div_iff₀ (by positivity)).1 hτ.2
    nlinarith [abs_nonneg τ]
  refine ⟨AntilipschitzWith.of_le_mul_dist fun t s => ?_, fun t => ?_, fun t ht => ?_⟩
  · have h1 : slide θ τ t - slide θ τ s = t - s + (τ * (θ t - θ s)) • I := by
      simp only [slide, mul_sub, sub_smul]
      abel
    have h2 : ‖(τ * (θ t - θ s)) • I‖ ≤ 1 / 2 * ‖t - s‖ := by
      rw [norm_smul, norm_I, mul_one, norm_mul, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left (hL.norm_sub_le t s) (abs_nonneg τ)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hτL (norm_nonneg _)
    have h3 := norm_sub_le (t - s + (τ * (θ t - θ s)) • I) ((τ * (θ t - θ s)) • I)
    rw [add_sub_cancel_right] at h3
    rw [dist_eq_norm, dist_eq_norm, h1, NNReal.coe_ofNat]
    linarith
  · have h1 := norm_fderiv_le_of_lipschitz ℝ hL (x₀ := t)
    rw [slideDeriv, add_sub_cancel_left, norm_smulRight_apply, norm_I, mul_one, norm_smul,
      Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg τ)).trans hτL
  · by_cases h : t ∈ tsupport θ
    · refine hdK (mem_thickening_iff.2 ⟨t, h, ?_⟩)
      rw [dist_eq_norm, slide, add_sub_cancel_left, norm_smul, norm_I, mul_one, norm_mul,
        Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hM t) (abs_nonneg τ)).trans_lt hτM
    · rwa [slide_of_notMem τ h]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The pullback of a form by a slide. -/
def pull (θ : ℂ → ℝ) (τ : ℝ) (ξ : ℂ → ℂ →L[ℝ] W) (t : ℂ) : ℂ →L[ℝ] W :=
  ξ (slide θ τ t) ∘L slideDeriv θ τ t

theorem pull_of_notMem (τ : ℝ) (ξ : ℂ → ℂ →L[ℝ] W) {t : ℂ} (ht : t ∉ tsupport θ) :
    pull θ τ ξ t = ξ t := by
  ext v
  simp [pull, slideDeriv, slide_of_notMem τ ht, fderiv_of_notMem_tsupport ℝ ht]

include hθ in
/-- The size of the pullback. -/
theorem eLpNorm_pull_le {τ : ℝ} (h1 : AntilipschitzWith 2 (slide θ τ))
    (h2 : ∀ t, ‖slideDeriv θ τ t - .id ℝ ℂ‖ ≤ 1 / 2) {ξ : ℂ → ℂ →L[ℝ] W}
    (hξ : AEStronglyMeasurable ξ) :
    AEStronglyMeasurable (pull θ τ ξ) ∧ eLpNorm (pull θ τ ξ) 4 volume ≤ 4 * eLpNorm ξ 4 volume := by
  have hs : Continuous (slide θ τ) := by
    unfold slide
    have := hθ.continuous
    fun_prop
  have hm := map_le_of_antilipschitz (μ := volume) h1 hs.measurable
  have h3 : AEStronglyMeasurable ξ (volume.map (slide θ τ)) := hξ.mono_ac
    ((Measure.absolutelyContinuous_of_le hm).trans Measure.smul_absolutelyContinuous)
  have h4 := h3.comp_measurable hs.measurable
  refine ⟨(compL ℝ ℂ ℂ W).aestronglyMeasurable_comp₂ h4
    (continuous_slideDeriv hθ τ).aestronglyMeasurable, ?_⟩
  have h5 : eLpNorm (ξ ∘ slide θ τ) 4 volume ≤ 2 * eLpNorm ξ 4 volume := by
    rw [← eLpNorm_map_measure h3 hs.aemeasurable]
    refine (eLpNorm_mono_measure _ hm).trans ((eLpNorm_smul_measure_le _ _ _ _).trans ?_)
    rw [smul_eq_mul]
    gcongr
    rw [finrank_real_complex]
    calc ((2 : ℝ≥0∞) ^ 2) ^ (1 / (4 : ℝ≥0∞)).toReal ≤ ((2 : ℝ≥0∞) ^ 2) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          norm_num
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := 2) (g := ξ ∘ slide θ τ) (ae_of_all _ fun t =>
    ?_) 4).trans ((mul_le_mul_right h5 _).trans_eq ?_)
  · rw [mul_comm]
    refine (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have h6 := norm_add_le (slideDeriv θ τ t - .id ℝ ℂ) (.id ℝ ℂ)
    rw [sub_add_cancel] at h6
    linarith [h2 t, norm_id_le (𝕜 := ℝ) (E := ℂ)]
  · rw [← mul_assoc]
    norm_num

include hθ in
theorem eLpNorm_pull_sub_le {τ : ℝ} (h1 : AntilipschitzWith 2 (slide θ τ))
    (h2 : ∀ t, ‖slideDeriv θ τ t - .id ℝ ℂ‖ ≤ 1 / 2) {e : ℂ → ℂ →L[ℝ] W}
    (he : AEStronglyMeasurable e) :
    AEStronglyMeasurable (pull θ τ e - e) ∧
      eLpNorm (pull θ τ e - e) 4 volume ≤ 5 * eLpNorm e 4 volume := by
  obtain ⟨h4, h5⟩ := eLpNorm_pull_le hθ h1 h2 he
  refine ⟨h4.sub he, (eLpNorm_sub_le h4 he (by norm_num)).trans ?_⟩
  calc eLpNorm (pull θ τ e) 4 volume + eLpNorm e 4 volume
      ≤ 4 * eLpNorm e 4 volume + eLpNorm e 4 volume := by gcongr
    _ = 5 * eLpNorm e 4 volume := by
        rw [← add_one_mul]
        norm_num

include hθ hc in
theorem memLp_pull_sub (τ : ℝ) {e : ℂ → ℂ →L[ℝ] W} (he : Continuous e) :
    MemLp (pull θ τ e - e) 4 volume := by
  have hs : Continuous (slide θ τ) := by
    unfold slide
    have := hθ.continuous
    fun_prop
  exact (((he.comp hs).clm_comp (continuous_slideDeriv hθ τ)).sub he).memLp_of_hasCompactSupport
    (HasCompactSupport.intro hc fun t ht => sub_eq_zero.2 (pull_of_notMem τ e ht))

variable [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W] {σ : W →L[ℝ] W}
  (hσn : ∀ x, ‖σ x‖ = ‖x‖) (hσ : ∀ x, σ (I • x) = -(I • σ x)) {K : Set ℂ} (hK1 : K ⊆ ball 0 1)
  (hθK : tsupport θ ⊆ K)

include hθ hσn hσ hK1 hθK in
/-- The change of a smooth map under a slide is a potential. -/
theorem potential_slide_sub {τ : ℝ} (h3 : MapsTo (slide θ τ) K K) {u : ℂ → W} (hu : ContDiff ℝ ∞ u)
    (hb : ∀ t ∈ K, t.re = 0 → σ (u t) = u t) {f : Lp W 4 (volume : Measure ℂ)}
    (hf : f =ᵐ[volume] {t ∈ K | 0 ≤ t.re}.indicator fun t =>
      dbar ((pull θ τ (fderiv ℝ u) - fderiv ℝ u) t)) :
    (∀ t ∈ halfDisc, halfPotential σ f t = u (slide θ τ t) - u t) ∧
      ∀ᵐ t, t ∈ halfDisc →
        halfFDeriv σ f t = (pull θ τ (fderiv ℝ u) - fderiv ℝ u) t := by
  have hslide : ContDiff ℝ ∞ (slide θ τ) :=
    contDiff_id.add ((contDiff_const.mul hθ).smul contDiff_const)
  have hδ : ContDiff ℝ ∞ fun t => u (slide θ τ t) - u t := (hu.comp hslide).sub hu
  have hδd : fderiv ℝ (fun t => u (slide θ τ t) - u t) = pull θ τ (fderiv ℝ u) - fderiv ℝ u :=
    funext fun t => (((hu.differentiable (by simp) _).hasFDerivAt.comp t
      (hasFDerivAt_slide hθ τ t)).sub (hu.differentiable (by simp) t).hasFDerivAt).fderiv
  have hδs : tsupport (fun t => u (slide θ τ t) - u t) ⊆ tsupport θ :=
    closure_minimal (fun t ht => by
      by_contra h
      exact ht (by simp [slide_of_notMem τ h])) (isClosed_tsupport θ)
  rw [← hδd]
  refine halfPotential_eq hσn hσ (hδ.of_le (by simp)) (hδs.trans (hθK.trans hK1))
    (fun t ht => ?_) ?_
  · by_cases h : t ∈ K
    · rw [map_sub, hb _ h ht, hb _ (h3 h) (by rw [slide_re, ht])]
    · simp [slide_of_notMem τ fun h' => h (hθK h')]
  · filter_upwards [hf] with t h4 h5
    rw [h4, ← hδd]
    by_cases h : t ∈ K
    · rw [indicator_of_mem (show t ∈ {t ∈ K | 0 ≤ t.re} from ⟨h, h5.2⟩)]
    · rw [indicator_of_notMem fun h' => h h'.1, fderiv_of_notMem_tsupport ℝ fun h' =>
        h (hθK (hδs h')), map_zero]

/-- The values and the differential of a map on the half plane `0 ≤ re t`, within the set `K`, with
differential in `L⁴` and values fixed by `σ` on the edge. -/
def IsEdgeMap (σ : W →L[ℝ] W) (K : Set ℂ) (ζ : ℂ → W) (ξ : ℂ → ℂ →L[ℝ] W) : Prop :=
  ∃ u : ℕ → ℂ → W, (∀ n, ContDiff ℝ ∞ (u n) ∧ ∀ t ∈ K, t.re = 0 → σ (u n t) = u n t) ∧
    TendstoUniformlyOn u ζ atTop {t ∈ K | 0 ≤ t.re} ∧
    Tendsto (fun n => eLpNorm ({t ∈ K | 0 ≤ t.re}.indicator (fderiv ℝ (u n) - ξ)) 4 volume) atTop
      (𝓝 0)

include hθ hc hσn hσ hK1 hθK in
/-- **The change of a map under a slide is a potential.** -/
theorem IsEdgeMap.exists_potential (hK : IsOpen K) {τ : ℝ} (h1 : AntilipschitzWith 2 (slide θ τ))
    (h2 : ∀ t, ‖slideDeriv θ τ t - .id ℝ ℂ‖ ≤ 1 / 2) (h3 : MapsTo (slide θ τ) K K) {ζ : ℂ → W}
    {ξ : Lp (ℂ →L[ℝ] W) 4 (volume : Measure ℂ)} (h : IsEdgeMap σ K ζ ξ) :
    ∃ f : Lp W 4 (volume : Measure ℂ), ‖f‖ ≤ 5 * ‖(dbar : (ℂ →L[ℝ] W) →L[ℝ] W)‖ * ‖ξ‖ ∧
      (f =ᵐ[volume] {t ∈ K | 0 ≤ t.re}.indicator fun t => dbar ((pull θ τ ξ - ξ) t)) ∧
      (∀ t ∈ K, 0 ≤ t.re → halfPotential σ f t = ζ (slide θ τ t) - ζ t) ∧
      ∀ᵐ t, t ∈ K → 0 ≤ t.re → halfFDeriv σ f t = (pull θ τ ξ - ξ) t := by
  obtain ⟨u, hu, hv, hd⟩ := h
  set A : Set ℂ := {t ∈ K | 0 ≤ t.re} with hA
  have hAm : MeasurableSet A :=
    hK.measurableSet.inter (measurableSet_le measurable_const measurable_re)
  set B : (ℂ →L[ℝ] W) →L[ℝ] W := dbar with hB
  obtain ⟨hG1, hG2⟩ := eLpNorm_pull_sub_le hθ h1 h2 (Lp.aestronglyMeasurable ξ)
  set G : ℂ → ℂ →L[ℝ] W := pull θ τ ξ - ξ with hG
  have hfm : MemLp (A.indicator fun t => B (G t)) 4 volume := (B.comp_memLp'
    ⟨hG1, hG2.trans_lt (ENNReal.mul_lt_top (by norm_num) (Lp.memLp ξ).2)⟩).indicator hAm
  let g (n : ℕ) : ℂ → ℂ →L[ℝ] W := pull θ τ (fderiv ℝ (u n)) - fderiv ℝ (u n)
  have hgm (n : ℕ) : MemLp (A.indicator fun t => B (g n t)) 4 volume :=
    (B.comp_memLp' (memLp_pull_sub hθ hc τ ((hu n).1.continuous_fderiv (by simp)))).indicator hAm
  have hP (n : ℕ) := potential_slide_sub hθ hσn hσ hK1 hθK h3 (hu n).1 (hu n).2 (hgm n).coeFn_toLp
  let e (n : ℕ) : ℂ → ℂ →L[ℝ] W := A.indicator (fderiv ℝ (u n) - ξ)
  have he (n : ℕ) := eLpNorm_pull_sub_le hθ h1 h2 (e := e n) ((((hu n).1.continuous_fderiv
    (by simp)).aestronglyMeasurable.sub (Lp.aestronglyMeasurable ξ)).indicator hAm)
  have heA (n : ℕ) {t : ℂ} (ht : t ∈ A) : g n t - G t = (pull θ τ (e n) - e n) t := by
    have h4 : slide θ τ t ∈ A := ⟨h3 ht.1, by rw [slide_re]; exact ht.2⟩
    simp only [g, hG, e, pull, Pi.sub_apply, indicator_of_mem ht, indicator_of_mem h4, sub_comp]
    abel
  have he0 : Tendsto (fun n => 5 * eLpNorm (e n) 4 volume) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hd (Or.inr (by norm_num : (5 : ℝ≥0∞) ≠ ⊤))
  have hlim : Tendsto (fun n => (hgm n).toLp _) atTop (𝓝 (hfm.toLp _)) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hgm _ hfm).2 ?_
    have h4 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖B‖) he0
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ => zero_le)
      fun n => (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := pull θ τ (e n) - e n)
        (ae_of_all _ fun t => ?_) 4).trans (mul_le_mul_right (he n).2 _)
    by_cases ht : t ∈ A
    · rw [Pi.sub_apply, indicator_of_mem ht, indicator_of_mem ht, ← map_sub, heA n ht]
      exact B.le_opNorm _
    · rw [Pi.sub_apply, indicator_of_notMem ht, indicator_of_notMem ht, sub_zero, norm_zero]
      positivity
  refine ⟨hfm.toLp _, ?_, hfm.coeFn_toLp, fun t ht htre => ?_, ?_⟩
  · have h4 : eLpNorm (A.indicator fun t => B (G t)) 4 volume ≤
        ENNReal.ofReal ‖B‖ * (5 * eLpNorm ξ 4 volume) :=
      (eLpNorm_indicator_le _).trans ((eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := G)
        (ae_of_all _ fun t => B.le_opNorm _) 4).trans (mul_le_mul_right hG2 _))
    rw [Lp.norm_toLp, Lp.norm_def]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
      (by norm_num) (Lp.eLpNorm_ne_top ξ))) h4).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (opNorm_nonneg _)]
    simp only [ENNReal.toReal_ofNat]
    ring
  · have h4 : Tendsto (fun n => halfPotential σ ((hgm n).toLp _) t) atTop
        (𝓝 (halfPotential σ (hfm.toLp _) t)) :=
      ((continuous_eval_const t).comp (halfPotential σ).continuous).continuousAt
        |>.tendsto.comp hlim
    refine tendsto_nhds_unique h4 ?_
    simp only [(hP _).1 t ⟨hK1 ht, htre⟩]
    exact (hv.tendsto_at ⟨h3 ht, by rwa [slide_re]⟩).sub (hv.tendsto_at ⟨ht, htre⟩)
  · have hGA : MemLp G 4 (volume.restrict A) := (show MemLp G 4 volume from ⟨hG1, hG2.trans_lt
      (ENNReal.mul_lt_top (by norm_num) (Lp.memLp ξ).2)⟩).restrict A
    let R := LpToLpRestrictCLM ℂ (ℂ →L[ℝ] W) ℝ volume 4 A
    have h4 : Tendsto (fun n => R (halfFDeriv σ ((hgm n).toLp _))) atTop
        (𝓝 (hGA.toLp G)) := by
      refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ G hGA).2 ?_
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he0 (fun _ => zero_le)
        fun n => (eLpNorm_congr_ae (g := pull θ τ (e n) - e n) ?_).trans_le
          ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (he n).2)
      filter_upwards [LpToLpRestrictCLM_coeFn ℝ A (halfFDeriv σ ((hgm n).toLp _)),
        ae_restrict_of_ae (hP n).2, ae_restrict_mem hAm] with t h5 h6 h7
      rw [← heA n h7, Pi.sub_apply, h5, h6 ⟨hK1 h7.1, h7.2⟩]
    have h5 := tendsto_nhds_unique
      ((R.continuous.comp (halfFDeriv σ).continuous).continuousAt.tendsto.comp hlim) h4
    have h6 : halfFDeriv σ (hfm.toLp _) =ᵐ[volume.restrict A] G :=
      (LpToLpRestrictCLM_coeFn ℝ A _).symm.trans
        ((EventuallyEq.of_eq (congrArg (fun g : Lp _ 4 (volume.restrict A) => ⇑g) h5)).trans
          hGA.coeFn_toLp)
    filter_upwards [(ae_restrict_iff' hAm).1 h6] with t h7 ht htre using h7 ⟨ht, htre⟩

end HolomorphicDisc
