/-
Square integrable functions on the plane as paths of functions on an interval.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.WideBounds

/-!
# Square integrable functions as paths

A square integrable function on the plane gives a square integrable path of functions on the
interval `[α, β]`, as it is a limit of continuous functions with compact support.

## Main result

* `FloerAnalysis.exists_isPlanePath_of_memLp`: the path.
-/

open Complex Filter MeasureTheory Set
open scoped Topology
open FurtherProofs.InstantonKnot (SquarePaths)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis

variable {d : ℕ} {α β : ℝ}

/-- **Square integrable functions on the plane** are paths. -/
theorem exists_isPlanePath_of_memLp {f : ℂ → EuclideanSpace ℂ (Fin d)} (hf : MemLp f 2) :
    ∃ u : SquarePaths (IntervalFunctions d α β), IsPlanePath f u := by
  have h1 (n : ℕ) := hf.exists_hasCompactSupport_eLpNorm_sub_le (by simp)
    (ENNReal.ofReal_pos.2 (Nat.one_div_pos_of_nat (α := ℝ) (n := n))).ne'
  choose g hgc hg hgf hgL using h1
  choose u hu using fun n => exists_isPlanePath (α := α) (β := β) (hgf n) (hgc n)
  have h2 : Tendsto (fun n => (hgL n).toLp (g n)) atTop (𝓝 (hf.toLp f)) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).2
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le)
        fun n => (eLpNorm_sub_comm _ _ _ _).trans_le (hg n))
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have h3 (m n : ℕ) : dist (u m) (u n) ≤ dist ((hgL m).toLp (g m)) ((hgL n).toLp (g n)) := by
    have h4 : IsPlanePath (g m - g n) (u m - u n) := by
      filter_upwards [hu m, hu n, Lp.coeFn_sub (u m) (u n)] with t h4 h5 h6
      rw [h6, Pi.sub_apply]
      filter_upwards [h4, h5, Lp.coeFn_sub (u m t) (u n t)] with s h4 h5 h6
      rw [h6, Pi.sub_apply, Pi.sub_apply, h4, h5]
    have h5 := (hgL m).sub (hgL n)
    rw [dist_eq_norm, dist_eq_norm, ← MemLp.toLp_sub]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [h4.norm_sq_eq h5.1, ← real_inner_self_eq_norm_sq (h5.toLp _), L2.inner_def]
    refine (setIntegral_le_integral ((memLp_two_iff_integrable_sq_norm h5.1).1 h5)
      (.of_forall fun _ => sq_nonneg _)).trans_eq
        (integral_congr_ae (h5.coeFn_toLp.mono fun z hz => ?_))
    dsimp only
    rw [hz, real_inner_self_eq_norm_sq]
  have h4 : CauchySeq u := Metric.cauchySeq_iff.2 fun ε hε =>
    let ⟨N, hN⟩ := Metric.cauchySeq_iff.1 h2.cauchySeq ε hε
    ⟨N, fun m hm n hn => (h3 m n).trans_lt (hN m hm n hn)⟩
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete h4
  obtain ⟨ns, hns, h5⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  obtain ⟨ms, hms, h6⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (h2.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
  have h7 : ∀ᵐ z, Tendsto (fun i => g (ns (ms i)) z) atTop (𝓝 (f z)) := by
    filter_upwards [h6, hf.coeFn_toLp, ae_all_iff.2 fun n => (hgL n).coeFn_toLp] with z h7 h8 h9
    rw [← h8]
    exact h7.congr fun i => h9 _
  have h8 : ∀ᵐ p : ℝ × ℝ, Tendsto (fun i => g (ns (ms i)) ⟨p.2, p.1⟩) atTop (𝓝 (f ⟨p.2, p.1⟩)) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      (volume_preserving_equiv_real_prod.symm.quasiMeasurePreserving.ae h7)
  refine ⟨v, ?_⟩
  filter_upwards [h5, Measure.ae_ae_of_ae_prod h8, ae_all_iff.2 hu] with t h9 h10 h11
  obtain ⟨ls, hls, h12⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (h9.comp hms.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [h12, ae_restrict_of_ae h10, ae_all_iff.2 h11] with s h13 h14 h15
  exact tendsto_nhds_unique h13 ((h14.comp hls.tendsto_atTop).congr fun i => (h15 _).symm)

end FloerAnalysis
