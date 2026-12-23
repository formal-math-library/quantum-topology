import Canon.Lemmas.FloerAnalysis.LP.Morrey
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Morrey's embedding for limits of smooth maps

If `C¹` maps on a bounded convex set and their differentials converge in `Lᵖ`, `p` above the
dimension, then the limit has a continuous representative, with the sup and Hölder bounds of
Morrey's inequality.
-/

open MeasureTheory Module Set Filter
open scoped ENNReal Topology

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {D : Set E} {p : ℝ≥0∞} {R : ℝ}

/-- The supremum bound of Morrey, in terms of the `Lᵖ` seminorms. -/
theorem enorm_le_eLpNorm_morrey (hD : Convex ℝ D) (hDm : MeasurableSet D)
    (hR : ∀ x ∈ D, ∀ y ∈ D, ‖y - x‖ ≤ R) (hp : 1 < p) (hp' : p ≠ ∞)
    (hdim : (finrank ℝ E : ℝ) < p.toReal) (hD0 : μ D ≠ 0) {u : E → V} {u' : E → E →L[ℝ] V}
    (hu : ∀ z ∈ D, HasFDerivWithinAt u (u' z) D z) (hu' : ContinuousOn u' D)
    {x : E} (hx : x ∈ D) :
    ‖u x‖ₑ ≤ μ D ^ (-(1 / p.toReal)) * (eLpNorm u p (μ.restrict D)
      + ENNReal.ofReal (R * (p.toReal / (p.toReal - finrank ℝ E)))
        * eLpNorm u' p (μ.restrict D)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans hp).ne' hp',
    eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans hp).ne' hp']
  exact enorm_le_morrey hD hDm hR
    (by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp').2 hp) hdim hD0 hu hu' hx

/-- Morrey's Hölder bound, in terms of the `Lᵖ` seminorm of the differential. -/
theorem enorm_sub_le_eLpNorm_morrey (hD : Convex ℝ D) (hDm : MeasurableSet D)
    (hR : ∀ x ∈ D, ∀ y ∈ D, ‖y - x‖ ≤ R) (hp : 1 < p) (hp' : p ≠ ∞)
    (hdim : (finrank ℝ E : ℝ) < p.toReal) (hD0 : μ D ≠ 0) {u : E → V} {u' : E → E →L[ℝ] V}
    (hu : ∀ z ∈ D, HasFDerivWithinAt u (u' z) D z) (hu' : ContinuousOn u' D)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    ‖u y - u x‖ₑ ≤ ENNReal.ofReal (4 * (p.toReal / (p.toReal - finrank ℝ E))
        * R ^ ((finrank ℝ E : ℝ) / p.toReal) * ‖y - x‖ ^ (1 - (finrank ℝ E : ℝ) / p.toReal))
      * μ D ^ (-(1 / p.toReal)) * eLpNorm u' p (μ.restrict D) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans hp).ne' hp']
  exact enorm_sub_le_morrey_holder hD hDm hR
    (by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp').2 hp) hdim hD0 hu hu' hx hy

/-- Morrey's embedding for `Lᵖ` limits: if `C¹` maps and their differentials converge in `Lᵖ` of a
bounded convex set, the limit agrees almost everywhere with a continuous map, which satisfies the
supremum and the Hölder bound by the `Lᵖ` seminorms of the limit and of the limiting differential. -/
theorem exists_continuous_of_tendsto_eLpNorm (hD : Convex ℝ D) (hDm : MeasurableSet D)
    (hR : ∀ x ∈ D, ∀ y ∈ D, ‖y - x‖ ≤ R) (hp : 1 < p) (hp' : p ≠ ∞)
    (hdim : (finrank ℝ E : ℝ) < p.toReal) (hD0 : μ D ≠ 0) {u : ℕ → E → V}
    {u' : ℕ → E → E →L[ℝ] V} (hu : ∀ k, ∀ z ∈ D, HasFDerivWithinAt (u k) (u' k z) D z)
    (hu' : ∀ k, ContinuousOn (u' k) D) {f : E → V} {g : E → E →L[ℝ] V}
    (hfm : MemLp f p (μ.restrict D)) (hgm : MemLp g p (μ.restrict D))
    (hf : Tendsto (fun k => eLpNorm (u k - f) p (μ.restrict D)) atTop (𝓝 0))
    (hg : Tendsto (fun k => eLpNorm (u' k - g) p (μ.restrict D)) atTop (𝓝 0)) :
    ∃ v : E → V, ContinuousOn v D ∧ TendstoUniformlyOn u v atTop D ∧ f =ᵐ[μ.restrict D] v ∧
      (∀ x ∈ D, ‖v x‖ₑ ≤ μ D ^ (-(1 / p.toReal)) * (eLpNorm f p (μ.restrict D)
        + ENNReal.ofReal (R * (p.toReal / (p.toReal - finrank ℝ E)))
          * eLpNorm g p (μ.restrict D))) ∧
      ∀ x ∈ D, ∀ y ∈ D, ‖v y - v x‖ₑ ≤ ENNReal.ofReal (4 * (p.toReal / (p.toReal - finrank ℝ E))
          * R ^ ((finrank ℝ E : ℝ) / p.toReal)
          * ‖y - x‖ ^ (1 - (finrank ℝ E : ℝ) / p.toReal))
        * μ D ^ (-(1 / p.toReal)) * eLpNorm g p (μ.restrict D) := by
  set ν := μ.restrict D
  have hfin : μ D ≠ ∞ := by
    obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hD0
    exact ((Metric.isBounded_iff_subset_closedBall x).2
      ⟨R, fun z hz => by simpa [dist_eq_norm] using hR x hx z hz⟩).measure_lt_top.ne
  have hc : ∀ k, ContinuousOn (u k) D := fun k z hz => (hu k z hz).continuousWithinAt
  have hum : ∀ k, AEStronglyMeasurable (u k) ν := fun k => (hc k).aestronglyMeasurable hDm
  have hum' : ∀ k, AEStronglyMeasurable (u' k) ν := fun k => (hu' k).aestronglyMeasurable hDm
  set c := ENNReal.ofReal (R * (p.toReal / (p.toReal - finrank ℝ E)))
  set m := μ D ^ (-(1 / p.toReal))
  have hm : m ≠ ∞ := ENNReal.rpow_ne_top_of_ne_zero hD0 hfin
  set e : ℕ → ℝ≥0∞ := fun k => m * (eLpNorm (u k - f) p ν + c * eLpNorm (u' k - g) p ν)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul
      (hf.add (ENNReal.Tendsto.const_mul hg (Or.inr ENNReal.ofReal_ne_top))) (Or.inr hm)
  have hdiff : ∀ j k, ∀ x ∈ D, ‖u j x - u k x‖ₑ ≤ e j + e k := by
    intro j k x hx
    refine (enorm_le_eLpNorm_morrey (μ := μ) (u := u j - u k) (u' := u' j - u' k) hD hDm hR hp hp'
      hdim hD0 (fun z hz => (hu j z hz).sub (hu k z hz)) ((hu' j).sub (hu' k)) hx).trans ?_
    have t₁ : eLpNorm (u j - u k) p ν ≤ eLpNorm (u j - f) p ν + eLpNorm (u k - f) p ν := by
      simpa using eLpNorm_sub_le ((hum j).sub hfm.1) ((hum k).sub hfm.1) hp.le
    have t₂ : eLpNorm (u' j - u' k) p ν ≤ eLpNorm (u' j - g) p ν + eLpNorm (u' k - g) p ν := by
      simpa using eLpNorm_sub_le ((hum' j).sub hgm.1) ((hum' k).sub hgm.1) hp.le
    calc m * (eLpNorm (u j - u k) p ν + c * eLpNorm (u' j - u' k) p ν)
        ≤ m * ((eLpNorm (u j - f) p ν + eLpNorm (u k - f) p ν)
            + c * (eLpNorm (u' j - g) p ν + eLpNorm (u' k - g) p ν)) := by gcongr
      _ = e j + e k := by simp only [e]; ring
  have hC : UniformCauchySeqOn u atTop D := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have he2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.2 (half_pos hε)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (he.eventually_lt_const he2)
    refine ⟨N, fun j hj k hk x hx => ?_⟩
    rw [dist_eq_norm]
    have : ‖u j x - u k x‖ₑ < ENNReal.ofReal ε := by
      refine (hdiff j k x hx).trans_lt ?_
      rw [← add_halves ε, ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le]
      exact ENNReal.add_lt_add (hN j hj) (hN k hk)
    rwa [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hε] at this
  choose! v hv using fun x (hx : x ∈ D) => cauchySeq_tendsto_of_complete (hC.cauchySeq hx)
  have hU : TendstoUniformlyOn u v atTop D := hC.tendstoUniformlyOn_of_tendsto hv
  have hf' : Tendsto (fun k => eLpNorm f p ν + eLpNorm (u k - f) p ν) atTop
      (𝓝 (eLpNorm f p ν)) := by simpa using tendsto_const_nhds.add hf
  have hg' : Tendsto (fun k => eLpNorm g p ν + eLpNorm (u' k - g) p ν) atTop
      (𝓝 (eLpNorm g p ν)) := by simpa using tendsto_const_nhds.add hg
  refine ⟨v, hU.continuousOn (Frequently.of_forall hc), hU, ?_, fun x hx => ?_,
    fun x hx y hy => ?_⟩
  · obtain ⟨φ, hφ, hae⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm (zero_lt_one.trans hp).ne' hum hfm.1
        hf).exists_seq_tendsto_ae
    filter_upwards [hae, ae_restrict_mem hDm] with x hx hxD
    exact tendsto_nhds_unique hx ((hv x hxD).comp hφ.tendsto_atTop)
  · refine le_of_tendsto_of_tendsto ((hv x hx).enorm) (ENNReal.Tendsto.const_mul
      (hf'.add (ENNReal.Tendsto.const_mul hg'
        (Or.inr ENNReal.ofReal_ne_top))) (Or.inr hm)) (Eventually.of_forall fun k => ?_)
    refine (enorm_le_eLpNorm_morrey (μ := μ) hD hDm hR hp hp' hdim hD0 (hu k) (hu' k) hx).trans ?_
    dsimp only
    gcongr
    · simpa using eLpNorm_add_le hfm.1 ((hum k).sub hfm.1) hp.le
    · simpa using eLpNorm_add_le hgm.1 ((hum' k).sub hgm.1) hp.le
  · refine le_of_tendsto_of_tendsto (((hv y hy).sub (hv x hx)).enorm)
      (ENNReal.Tendsto.const_mul hg' (Or.inr ?_))
      (Eventually.of_forall fun k => ?_)
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm
    · refine (enorm_sub_le_eLpNorm_morrey (μ := μ) hD hDm hR hp hp' hdim hD0 (hu k) (hu' k) hx
        hy).trans ?_
      dsimp only
      gcongr
      simpa using eLpNorm_add_le hgm.1 ((hum' k).sub hgm.1) hp.le

end FloerAnalysis
