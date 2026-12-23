/-
The derivative of a uniform limit whose derivatives converge in `L⁴`.
-/
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Derivatives of uniform limits

If smooth maps converge uniformly to a continuously differentiable map and their derivatives in some
direction converge in `L^p`, then the limit of the derivatives is the derivative of the limit.

## Main results

* `HolomorphicDisc.ae_fderiv_eq_of_tendsto`: this statement, on an open set.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

noncomputable section

namespace HolomorphicDisc

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Set E}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Pairing with a continuous function of compact support is continuous on `L^p`. -/
theorem tendsto_integral_smul {ψ : E → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    {G : ℕ → Lp W p μ} {g : Lp W p μ} (h : Tendsto G atTop (𝓝 g)) :
    Tendsto (fun n => ∫ z, ψ z • G n z ∂μ) atTop (𝓝 (∫ z, ψ z • g z ∂μ)) := by
  have hm : MemLp ψ p.conjExponent μ := hψ.memLp_of_hasCompactSupport hc
  have hi : ∀ f : Lp W p μ, Integrable (fun z => ψ z • f z) μ := fun f =>
    memLp_one_iff_integrable.1 ((Lp.memLp f).smul (r := 1) hm)
  refine tendsto_integral_of_L1' _ (hi g).aestronglyMeasurable (.of_forall fun n => hi (G n)) ?_
  have hb : ∀ n, eLpNorm ((fun z => ψ z • G n z) - fun z => ψ z • g z) 1 μ ≤
      eLpNorm ψ p.conjExponent μ * eLpNorm (⇑(G n) - ⇑g) p μ := fun n => by
    refine le_of_eq_of_le (congrArg (eLpNorm · 1 μ) ?_)
      (eLpNorm_smul_le_mul_eLpNorm ((Lp.memLp (G n)).sub (Lp.memLp g)).1 hm.1)
    ext z
    simp [smul_sub]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => zero_le) hb
  simpa using ENNReal.Tendsto.const_mul ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' G g).1 h)
    (Or.inr hm.eLpNorm_ne_top)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem integrable_smul_of_tsupport_subset (hU : IsOpen U) {F : E → W} (hF : ContinuousOn F U)
    {φ : E → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    Integrable (fun z => φ z • F z) μ :=
  (continuous_of_tsupport fun _ hz => hφ.continuousAt.smul (hF.continuousAt (hU.mem_nhds
    (hs (tsupport_smul_subset_left _ _ hz))))).integrable_of_hasCompactSupport hc.smul_right

/-- Integration by parts on an open set against a smooth function with compact support there. -/
theorem integral_smul_fderiv_eq (hU : IsOpen U) {u : E → W} (hu : ContDiffOn ℝ 1 u U) {ψ : E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) (v : E) :
    ∫ z, ψ z • fderiv ℝ u z v ∂μ = -∫ z, fderiv ℝ ψ z v • u z ∂μ := by
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (integrable_smul_of_tsupport_subset hU hu.continuousOn
      ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
      ((hc.fderiv ℝ).comp_left (g := fun T : E →L[ℝ] ℝ => T v) rfl)
      ((tsupport_fderiv_apply_subset ℝ v).trans hs))
    (integrable_smul_of_tsupport_subset hU ((hu.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
      continuousOn_const) hψ.continuous hc hs)
    (integrable_smul_of_tsupport_subset hU hu.continuousOn hψ.continuous hc hs)
    (fun z _ => (hψ.differentiable (by simp)) z)
    fun z hz => (hu.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hs hz))

/-- If the maps `u n` tend to `u` uniformly and their derivatives in a direction tend to `g` in
`L^p`, then `g` is the derivative of `u` where `u` is continuously differentiable. -/
theorem ae_fderiv_eq_of_tendsto [CompleteSpace W] (hU : IsOpen U) {u : E → W}
    (hu : ContDiffOn ℝ 1 u U) {v : E} {un : ℕ → E → W} (hun : ∀ n, ContDiff ℝ 1 (un n))
    (hlim : TendstoUniformly un u atTop) {G : ℕ → Lp W p μ} {g : Lp W p μ}
    (hG : ∀ n, ∀ᵐ z ∂μ, z ∈ U → fderiv ℝ (un n) z v = G n z) (hg : Tendsto G atTop (𝓝 g)) :
    ∀ᵐ z ∂μ, z ∈ U → fderiv ℝ u z v = g z := by
  have hd : LocallyIntegrableOn (fun z => fderiv ℝ u z v) U μ :=
    ((hu.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
      continuousOn_const).locallyIntegrableOn hU.measurableSet
  have hl : LocallyIntegrableOn (g : E → W) U μ :=
    ((Lp.memLp g).locallyIntegrable Fact.out).locallyIntegrableOn U
  have key := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hd.sub hl) fun ψ hψ hc hs => by
    have hdψ : Continuous fun z => fderiv ℝ ψ z v :=
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdc : HasCompactSupport fun z => fderiv ℝ ψ z v :=
      (hc.fderiv ℝ).comp_left (g := fun T : E →L[ℝ] ℝ => T v) rfl
    have huc : Continuous u := hlim.continuous (.of_forall fun n => (hun n).continuous)
    have h1 : Tendsto (fun n => -∫ z, fderiv ℝ ψ z v • un n z ∂μ) atTop
        (𝓝 (-∫ z, fderiv ℝ ψ z v • u z ∂μ)) := by
      refine (tendsto_integral_filter_of_dominated_convergence
        (fun z => |fderiv ℝ ψ z v| * (‖u z‖ + 1))
        (.of_forall fun n => (hdψ.smul (hun n).continuous).aestronglyMeasurable) ?_
        ((hdψ.abs.mul (huc.norm.add continuous_const)).integrable_of_hasCompactSupport ?_)
        (ae_of_all _ fun z => (hlim.tendsto_at z).const_smul _)).neg
      · filter_upwards [Metric.tendstoUniformly_iff.1 hlim 1 one_pos] with n hn
        refine ae_of_all _ fun z => ?_
        rw [Pi.smul_apply', norm_smul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have h := hn z
        rw [dist_eq_norm] at h
        linarith [norm_le_norm_add_norm_sub (u z) (un n z)]
      · exact HasCompactSupport.mul_right (hdc.comp_left (g := abs) abs_zero)
    have h2 : ∀ n, ∫ z, ψ z • G n z ∂μ = -∫ z, fderiv ℝ ψ z v • un n z ∂μ := fun n => by
      rw [← integral_smul_fderiv_eq isOpen_univ (hun n).contDiffOn hψ hc (subset_univ _) v]
      refine integral_congr_ae ((hG n).mono fun z hz => ?_)
      by_cases h : z ∈ U
      · simp only [hz h]
      · simp [image_eq_zero_of_notMem_tsupport fun h' => h (hs h')]
    have h3 := tendsto_nhds_unique ((tendsto_integral_smul hψ.continuous hc hg).congr h2) h1
    rw [← integral_smul_fderiv_eq hU hu hψ hc hs v] at h3
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub, h3, sub_self]
    · exact integrable_smul_of_tsupport_subset hU ((hu.continuousOn_fderiv_of_isOpen hU
        le_rfl).clm_apply continuousOn_const) hψ.continuous hc hs
    · exact memLp_one_iff_integrable.1 ((Lp.memLp g).smul (r := 1)
        (hψ.continuous.memLp_of_hasCompactSupport hc : MemLp ψ p.conjExponent μ))
  filter_upwards [key] with z hz hzU using sub_eq_zero.1 (hz hzU)

end HolomorphicDisc
