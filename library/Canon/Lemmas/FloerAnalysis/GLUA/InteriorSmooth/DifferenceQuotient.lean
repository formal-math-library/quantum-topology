/-
Difference quotients of maps with weak derivatives in `L^p`.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth.PlaneSupport
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Difference quotients

For a continuous map `f` of compact support on the plane with a weak derivative `g` along `v` in
`L^p`, `1 ≤ p < ∞`, the difference quotients of `f` along `v` are bounded in `L^p` by `g` and
converge to it.  Translations are continuous in `L^p`, and weak derivatives move with them.
-/

open MeasureTheory Filter Set Metric ContinuousLinearMap
open scoped Topology ENNReal NNReal ContDiff Convolution

noncomputable section

namespace FloerAnalysis.GLUA

attribute [local instance] isAddHaarMeasure_plane

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞}

/-- The difference quotient of `f` along `v` with step `h`. -/
abbrev diffQuotient (v : ℝ × ℝ) (h : ℝ) (f : ℝ × ℝ → V) (z : ℝ × ℝ) : V :=
  h⁻¹ • (f (z + h • v) - f z)

omit [NormedSpace ℝ V] in
/-- Translation does not change the `L^p` norm on the plane. -/
theorem eLpNorm_comp_add {f : ℝ × ℝ → V} (hf : AEStronglyMeasurable f volume) (c : ℝ × ℝ) :
    eLpNorm (fun z => f (z + c)) p volume = eLpNorm f p volume :=
  eLpNorm_comp_measurePreserving hf (measurePreserving_add_right volume c)

/-- A weak derivative on the plane moves with translations. -/
theorem HasWeakPartial.comp_add [CompleteSpace V] {f g : ℝ × ℝ → V} {v : ℝ × ℝ}
    (h : HasWeakPartial univ v f g) (c : ℝ × ℝ) :
    HasWeakPartial univ v (fun z => f (z + c)) (fun z => g (z + c)) := by
  intro w hw hc _
  have hw' : ContDiff ℝ ∞ fun z => w (z - c) := hw.comp (contDiff_id.sub contDiff_const)
  have hc' : HasCompactSupport fun z => w (z - c) :=
    hc.comp_homeomorph (Homeomorph.subRight c)
  obtain ⟨h₁, h₂, h₃⟩ := h _ hw' hc' (by simp)
  have hd : ∀ z, fderiv ℝ (fun z => w (z - c)) z = fderiv ℝ w (z - c) := fun z => by
    simpa [Function.comp_def] using fderiv_comp_sub (f := w) (x := z) c
  simp only [hd, integrableOn_univ, setIntegral_univ] at h₁ h₂ h₃ ⊢
  have e₁ := h₁.comp_add_right c
  have e₂ := h₂.comp_add_right c
  simp only [add_sub_cancel_right] at e₁ e₂
  refine ⟨e₁, e₂, ?_⟩
  rw [← integral_add_right_eq_self (fun z => w (z - c) • g z) c,
    ← integral_add_right_eq_self (fun z => fderiv ℝ w (z - c) v • f z) c] at h₃
  simpa using h₃

/-- The difference quotients of a `C¹` map are bounded in `L^p` by its derivative. -/
theorem eLpNorm_diffQuotient_le_of_contDiff [CompleteSpace V] (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    {f : ℝ × ℝ → V} (hf : ContDiff ℝ 1 f) (v : ℝ × ℝ) (h : ℝ) :
    eLpNorm (diffQuotient v h f) p volume ≤ eLpNorm (fun z => fderiv ℝ f z v) p volume := by
  rcases eq_or_ne h 0 with rfl | hh
  · have : diffQuotient v 0 f = 0 := funext fun z => by simp [diffQuotient]
    simp [this]
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  set r := p.toReal
  have hr1 : 1 ≤ r := by simpa [r] using ENNReal.toReal_mono hp' hp
  set G : ℝ × ℝ → V := fun z => fderiv ℝ f z v
  have hG : Continuous G := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  set ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  have key : ∀ z, ‖diffQuotient v h f z‖ₑ ^ r ≤ ∫⁻ σ, ‖G (z + (σ * h) • v)‖ₑ ^ r ∂ν := by
    intro z
    have hd : ∀ σ : ℝ, HasDerivAt (fun σ => f (z + (σ * h) • v)) (h • G (z + (σ * h) • v)) σ := by
      intro σ
      have h1 : HasDerivAt (fun σ => z + (σ * h) • v) (h • v) σ := by
        simpa using ((hasDerivAt_id σ).mul_const h).smul_const v |>.const_add z
      have := ((hf.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt σ h1
      rwa [map_smul] at this
    have hcont : Continuous fun σ : ℝ => G (z + (σ * h) • v) := hG.comp (by fun_prop)
    have hint : ∫ σ in (0 : ℝ)..1, h • G (z + (σ * h) • v) = f (z + h • v) - f z := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ => hd σ)
        ((hcont.const_smul h).intervalIntegrable _ _)]
      simp
    have heq : diffQuotient v h f z = ∫ σ, G (z + (σ * h) • v) ∂ν := by
      rw [diffQuotient, ← hint, intervalIntegral.integral_of_le zero_le_one, integral_smul,
        inv_smul_smul₀ hh]
    have h1 : ‖diffQuotient v h f z‖ₑ ≤ eLpNorm' (fun σ => G (z + (σ * h) • v)) 1 ν := by
      rw [heq]
      refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
      simp [eLpNorm']
    refine (ENNReal.rpow_le_rpow (h1.trans (eLpNorm'_le_eLpNorm'_of_exponent_le one_pos hr1 ν
      hcont.aestronglyMeasurable)) (zero_le_one.trans hr1)).trans (le_of_eq ?_)
    rw [eLpNorm', ← ENNReal.rpow_mul, one_div,
      inv_mul_cancel₀ (zero_lt_one.trans_le hr1).ne', ENNReal.rpow_one]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp',
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp']
  refine ENNReal.rpow_le_rpow ((lintegral_mono key).trans (le_of_eq ?_)) (by positivity)
  rw [lintegral_lintegral_swap]
  · simp only [lintegral_add_right_eq_self (fun z => ‖G z‖ₑ ^ r)]
    simp
    rfl
  · exact (Continuous.measurable (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ =>
      ‖G (q.1 + (q.2 * h) • v)‖ₑ)).pow_const r |>.aemeasurable

variable [CompleteSpace V]

/-- The difference quotients of a continuous compactly supported map are bounded in `L^p` by its
weak derivative. -/
theorem eLpNorm_diffQuotient_le (hp : 1 ≤ p) (hp' : p ≠ ⊤) {f g : ℝ × ℝ → V} {v : ℝ × ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hg : MemLp g p volume)
    (hw : HasWeakPartial univ v f g) (h : ℝ) :
    eLpNorm (diffQuotient v h f) p volume ≤ eLpNorm g p volume := by
  set fn := fun n => (shrinkingBump n).normed volume ⋆[lsmul ℝ ℝ, volume] f
  have hsm : ∀ n, ContDiff ℝ 1 (fn n) := fun n =>
    (contDiff_shrinkingBump_convolution hf hfc n).1.of_le (by simp)
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun n => diffQuotient v h (fn n))
    (fun n => (((hsm n).continuous.comp (continuous_id.add continuous_const)).sub
      (hsm n).continuous |>.const_smul h⁻¹).aestronglyMeasurable)
    (diffQuotient v h f) (.of_forall fun z =>
      ((tendsto_shrinkingBump_convolution hf _).sub
        (tendsto_shrinkingBump_convolution hf z)).const_smul h⁻¹)).trans ?_
  refine (liminf_le_of_frequently_le' (Eventually.frequently (.of_forall fun n => ?_)))
  refine (eLpNorm_diffQuotient_le_of_contDiff hp hp' (hsm n) v h).trans ?_
  have he : (fun z => fderiv ℝ (fn n) z v) =
      (shrinkingBump n).normed volume ⋆[lsmul ℝ ℝ, volume] g :=
    funext (fderiv_shrinkingBump_convolution hf.locallyIntegrable hw n)
  rw [he]
  exact LP.eLpNorm_convolution_le_of_integral_eq_one hp hp' hg.1
    (shrinkingBump n).continuous_normed (shrinkingBump n).hasCompactSupport_normed
    (shrinkingBump n).nonneg_normed (shrinkingBump n).integral_normed

omit [NormedSpace ℝ V] [CompleteSpace V] in
/-- Maps supported in one compact set that tend to zero uniformly tend to zero in `L^p`. -/
theorem tendsto_eLpNorm_of_uniform {ι : Type*} {l : Filter ι}
    {F : ι → ℝ × ℝ → V} {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hsupp : ∀ᶠ i in l, ∀ z ∉ K, F i z = 0)
    (hlim : ∀ δ > 0, ∀ᶠ i in l, ∀ z, ‖F i z‖ ≤ δ) :
    Tendsto (fun i => eLpNorm (F i) p volume) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hfin : (volume K) ^ p.toReal⁻¹ ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hK.measure_lt_top.ne
  have ht : Tendsto (fun δ : ℝ => (volume K) ^ p.toReal⁻¹ * ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto ENNReal.ofReal (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.const_mul h0 (Or.inr hfin)
  obtain ⟨δ, hδ, hδ0⟩ := ((ENNReal.tendsto_nhds_zero.1 ht ε hε).and self_mem_nhdsWithin).exists
  filter_upwards [hsupp, hlim δ hδ0] with i hi hbd
  rw [← eLpNorm_restrict_eq_of_support_subset (s := K) fun x hx => by_contra fun h => hx (hi x h)]
  refine (eLpNorm_le_of_ae_bound (Eventually.of_forall hbd)).trans ?_
  rwa [Measure.restrict_apply_univ]

omit [CompleteSpace V] in
/-- Translations are continuous in `L^p`. -/
theorem tendsto_eLpNorm_comp_add_sub (hp : 1 ≤ p) (hp' : p ≠ ⊤) {g : ℝ × ℝ → V}
    (hg : MemLp g p volume) :
    Tendsto (fun c => eLpNorm (fun z => g (z + c) - g z) p volume) (𝓝 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε3 : ε / 3 ≠ 0 := (ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top).ne'
  obtain ⟨k, hck, hgk, hk, -⟩ := hg.exists_hasCompactSupport_eLpNorm_sub_le hp' hε3
  have hK : IsCompact (cthickening 1 (tsupport k)) := hck.isCompact.cthickening
  have hu := hck.uniformContinuous_of_continuous hk
  have h := tendsto_eLpNorm_of_uniform (p := p) (l := 𝓝 (0 : ℝ × ℝ))
    (F := fun c z => k (z + c) - k z) hK ?_ fun δ hδ => ?_
  · filter_upwards [ENNReal.tendsto_nhds_zero.1 h (ε / 3) (pos_iff_ne_zero.2 hε3)] with c hc
    have hm : ∀ {q : ℝ × ℝ → V}, AEStronglyMeasurable q volume →
        AEStronglyMeasurable (fun z => q (z + c)) volume := fun hq =>
      hq.comp_measurePreserving (measurePreserving_add_right volume c)
    have hm₁ : AEStronglyMeasurable (fun z => g (z + c) - k (z + c)) volume :=
      hm (hg.1.sub hk.aestronglyMeasurable)
    have hm₂ : AEStronglyMeasurable (fun z => k (z + c) - k z) volume :=
      (hm hk.aestronglyMeasurable).sub hk.aestronglyMeasurable
    have hm₃ : AEStronglyMeasurable (fun z => k z - g z) volume := hk.aestronglyMeasurable.sub hg.1
    calc eLpNorm (fun z => g (z + c) - g z) p volume
        = eLpNorm ((fun z => g (z + c) - k (z + c)) +
            ((fun z => k (z + c) - k z) + fun z => k z - g z)) p volume := by
          congr 1; funext z; simp only [Pi.add_apply]; abel
      _ ≤ ε / 3 + (ε / 3 + ε / 3) := by
          refine (eLpNorm_add_le hm₁ (hm₂.add hm₃) hp).trans (add_le_add ?_ ?_)
          · rw [← eLpNorm_comp_add (hg.1.sub hk.aestronglyMeasurable) c] at hgk
            exact hgk
          · refine (eLpNorm_add_le hm₂ hm₃ hp).trans (add_le_add hc ?_)
            rwa [show (fun z => k z - g z) = k - g from rfl, eLpNorm_sub_comm]
      _ = ε := by rw [← add_assoc, ENNReal.add_thirds]
  · filter_upwards [closedBall_mem_nhds (0 : ℝ × ℝ) one_pos] with c hc z hz
    rw [mem_closedBall_zero_iff] at hc
    rw [image_eq_zero_of_notMem_tsupport fun hh => hz (mem_cthickening_of_dist_le z (z + c) 1 _ hh
      (by simpa [dist_eq_norm] using hc)),
      image_eq_zero_of_notMem_tsupport fun hh => hz (self_subset_cthickening _ hh), sub_zero]
  · obtain ⟨η, hη, hkη⟩ := Metric.uniformContinuous_iff.1 hu δ hδ
    filter_upwards [ball_mem_nhds (0 : ℝ × ℝ) hη] with c hc z
    rw [← dist_eq_norm]
    exact (hkη (by simpa [dist_eq_norm] using hc)).le

/-- The difference quotients converge in `L^p` to the weak derivative. -/
theorem tendsto_eLpNorm_diffQuotient_sub (hp : 1 ≤ p) (hp' : p ≠ ⊤) {f g : ℝ × ℝ → V}
    {v : ℝ × ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hg : MemLp g p volume)
    (hw : HasWeakPartial univ v f g) :
    Tendsto (fun h => eLpNorm (fun z => diffQuotient v h f z - g z) p volume) (𝓝[≠] 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε3 : ε / 3 ≠ 0 := (ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top).ne'
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.1 (LP.tendsto_eLpNorm_normed_convolution_sub
    (φ := shrinkingBump) tendsto_shrinkingBump_rOut hp hp' hg) (ε / 3)
      (pos_iff_ne_zero.2 hε3)).exists
  obtain ⟨hsm, hsc⟩ := contDiff_shrinkingBump_convolution hf hfc n
  set F := (shrinkingBump n).normed volume ⋆[lsmul ℝ ℝ, volume] f
  set G := (shrinkingBump n).normed volume ⋆[lsmul ℝ ℝ, volume] g
  have hFG : ∀ z, fderiv ℝ F z v = G z :=
    fderiv_shrinkingBump_convolution hf.locallyIntegrable hw n
  have hGc : Continuous G :=
    ((hsm.continuous_fderiv (by simp)).clm_apply continuous_const).congr hFG
  have hGs : HasCompactSupport G := by
    have := hsc.fderiv_apply (𝕜 := ℝ) v
    simpa only [funext hFG] using this
  have hGp : MemLp G p volume := hGc.memLp_of_hasCompactSupport hGs
  have hwd : HasWeakPartial univ v (fun z => f z - F z) (fun z => g z - G z) := by
    intro w hw' hwc _
    obtain ⟨a₁, a₂, a₃⟩ := hw w hw' hwc (by simp)
    simp only [integrableOn_univ, setIntegral_univ] at a₁ a₂ a₃ ⊢
    have b₁ : Integrable (fun z => w z • G z) :=
      (hw'.continuous.smul hGc).integrable_of_hasCompactSupport hwc.smul_right
    have b₂ : Integrable (fun z => fderiv ℝ w z v • F z) :=
      (((hw'.continuous_fderiv (by simp)).clm_apply continuous_const).smul
        hsm.continuous).integrable_of_hasCompactSupport (hwc.fderiv_apply (𝕜 := ℝ) v).smul_right
    have b₃ : ∫ z, w z • G z = -∫ z, fderiv ℝ w z v • F z := by
      rw [← integral_neg]
      have := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume) (v := v)
        (f := w) (g := F) b₂ (b₁.congr (.of_forall fun z => by simp [hFG]))
        ((hw'.continuous.smul hsm.continuous).integrable_of_hasCompactSupport hwc.smul_right)
        (fun z _ => hw'.differentiable (by simp) z) (fun z _ => hsm.differentiable (by simp) z)
      simpa [hFG, integral_neg] using this
    simp only [smul_sub]
    refine ⟨a₁.sub b₁, a₂.sub b₂, ?_⟩
    rw [integral_sub a₁ b₁, integral_sub a₂ b₂, a₃, b₃]
    abel
  have hlip := hsm.continuous_fderiv (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have h2 := tendsto_eLpNorm_of_uniform (p := p) (l := 𝓝[≠] (0 : ℝ))
    (F := fun h z => diffQuotient v h F z - G z)
    (hsc.isCompact.cthickening (r := ‖v‖)) ?_ fun δ hδ => ?_
  · filter_upwards [ENNReal.tendsto_nhds_zero.1 h2 (ε / 3) (pos_iff_ne_zero.2 hε3)] with h hh
    have hcdq : ∀ {q : ℝ × ℝ → V}, Continuous q → Continuous (diffQuotient v h q) := fun hq =>
      ((hq.comp (continuous_id.add continuous_const)).sub hq).const_smul h⁻¹
    have hcd : Continuous fun z => f z - F z := hf.sub hsm.continuous
    have hm₂ : AEStronglyMeasurable (fun z => diffQuotient v h F z - G z) volume :=
      ((hcdq hsm.continuous).sub hGc).aestronglyMeasurable
    calc eLpNorm (fun z => diffQuotient v h f z - g z) p volume
        = eLpNorm (diffQuotient v h (fun z => f z - F z) +
            ((fun z => diffQuotient v h F z - G z) + (G - g))) p volume := by
          congr 1; funext z
          simp only [diffQuotient, Pi.add_apply, Pi.sub_apply, smul_sub]; abel
      _ ≤ ε / 3 + (ε / 3 + ε / 3) := by
          refine (eLpNorm_add_le (hcdq hcd).aestronglyMeasurable
            (hm₂.add (hGc.aestronglyMeasurable.sub hg.1)) hp).trans (add_le_add ?_ ?_)
          · refine (eLpNorm_diffQuotient_le hp hp' hcd (hfc.sub hsc) (hg.sub hGp) hwd h).trans ?_
            rw [eLpNorm_sub_comm]
            exact hn
          · exact (eLpNorm_add_le hm₂ (hGc.aestronglyMeasurable.sub hg.1) hp).trans
              (add_le_add hh hn)
      _ = ε := by rw [← add_assoc, ENNReal.add_thirds]
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0 : ℝ) one_pos)] with h hh z hz
    rw [mem_closedBall_zero_iff] at hh
    have hz' : z ∉ tsupport F := fun hm => hz (self_subset_cthickening _ hm)
    have h1 : F (z + h • v) = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz
      (mem_cthickening_of_dist_le z (z + h • v) _ _ hm (by
        simpa [dist_eq_norm, norm_smul] using mul_le_of_le_one_left (norm_nonneg v) hh))
    simp [diffQuotient, h1, image_eq_zero_of_notMem_tsupport hz', ← hFG,
      fderiv_of_notMem_tsupport ℝ hz']
  · have hu := (hsc.fderiv ℝ).uniformContinuous_of_continuous hlip
    obtain ⟨η, hη, hkη⟩ := Metric.uniformContinuous_iff.1 hu (δ / (‖v‖ + 1)) (by positivity)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℝ) (show 0 < η / (‖v‖ + 1) by
      positivity)), self_mem_nhdsWithin] with h hh hne z
    rw [mem_ball_zero_iff, lt_div_iff₀ (by positivity)] at hh
    have hseg : h • v ∈ closedBall (0 : ℝ × ℝ) (‖h • v‖) := mem_closedBall_zero_iff.2 le_rfl
    have := (convex_closedBall z ‖h • v‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := F) (f' := fderiv ℝ F) (φ := fderiv ℝ F z) (C := δ / (‖v‖ + 1))
      (fun q _ => (hsm.differentiable (by simp) q).hasFDerivAt.hasFDerivWithinAt)
      (fun q hq => by
        rw [← dist_eq_norm]
        refine (hkη (lt_of_le_of_lt (mem_closedBall.1 hq) ?_)).le
        rw [norm_smul]
        nlinarith [norm_nonneg h, norm_nonneg v])
      (mem_closedBall_self (norm_nonneg _)) (y := z + h • v) (by simp [mem_closedBall])
    rw [add_sub_cancel_left, map_smul, hFG] at this
    have e : diffQuotient v h F z - G z = h⁻¹ • (F (z + h • v) - F z - h • G z) := by
      rw [smul_sub, inv_smul_smul₀ (show h ≠ 0 from hne)]
    rw [e, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hne)]
    refine this.trans ?_
    rw [norm_smul]
    have : δ / (‖v‖ + 1) * ‖v‖ ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg v]
    nlinarith [norm_nonneg h]

end FloerAnalysis.GLUA
