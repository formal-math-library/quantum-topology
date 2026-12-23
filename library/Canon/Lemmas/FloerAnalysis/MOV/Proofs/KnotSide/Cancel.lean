/-
Cancellation away from a cut and from a knot at once.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotSplit.Keeping

/-!
# Cancellation keeping a knot and a cut

A source other than the source of a carried knot and a saddle below a cut are joined by a segment
which lies below the cut and off the knot, so they cancel in a tube with both properties. Hence a
flow which carries a knot and has a cut becomes one with one source and one sink with both.

## Main results

* `FloerAnalysis.KnotSplit.cancelKeeps_carriesKnot_isCutBy`: one cancellation;
* `FloerAnalysis.KnotSplit.exists_heegaardFlow_carriesKnot_isCutBy`: all of them.
-/

noncomputable section

open Set Filter Function Canon Canon.LinearZeroFlow Canon.MorseDynamics
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.KnotSplit

variable {M : ClosedOrientedManifold 3}

/-- A cancellation of a saddle between sources can be made keeping a carried curve and a cut. -/
theorem cancelKeeps_carriesKnot_isCutBy (K : Circle → M.carrier) (h : M.carrier → ℝ) :
    CancelKeeps fun H : LinearZeroFlow M => H.CarriesKnot K ∧ H.IsCutBy h := by
  classical
  intro H p p' q x y hH hP hp hp' hne hq hxp hxq hyp hyq
  obtain ⟨hK, hc⟩ := hP
  wlog hpa : p ≠ K 1 generalizing p p' x y
  · push Not at hpa
    exact this hp' hp hne.symm hyp hyq hxp hxq fun e => hne (hpa.trans e.symm)
  obtain ⟨P₀⟩ := exists_cancellingChart hp hp' hne hq hxp hxq hyp hyq
  obtain ⟨P, hP⟩ := P₀.exists_shrink_neg hc.cut ((hc.neg_iff 0 p hp).2 zero_le_one)
    ((hc.neg_iff 1 q hq).2 le_rfl)
  have hqK : q ∉ range K := by
    rintro ⟨w, rfl⟩
    rcases hK.eq_or_eq_of_mem_zeros hq with rfl | rfl
    · exact ne_of_mem_zeros_zero_of_mem_zeros_one hK.source_mem hq rfl
    · exact notMem_zeros_of_le_one le_rfl (show 2 ≤ 3 by omega) hq hK.sink_mem
  set S := P.chart.target ∩ P.chart.symm ⁻¹' (range K)ᶜ with hS
  have hbefore : ∀ u ∈ Icc (-P.radius) 4,
      (EuclideanSpace.single 0 u : EuclideanSpace ℝ (Fin 3)) ∈ S := fun u hu => by
    have hu' := P.single_mem_tube ⟨hu.1, hu.2.trans (le_add_of_nonneg_right P.radius_pos.le)⟩
    refine ⟨P.tube_subset hu', ?_⟩
    rcases hu.2.eq_or_lt with rfl | hlt
    · simpa [P.symm_saddle] using hqK
    rintro ⟨w, hw⟩
    have hlim := P.tendsto_axis _ hu' (perp_single u) (by simpa using hlt)
    rw [← hw] at hlim
    by_cases hw1 : w = -1
    · subst hw1
      exact notMem_zeros_of_le_one zero_le_one (show 2 ≤ 3 by omega) hp
        (tendsto_nhds_unique hlim (tendsto_atBot_self hK.sink_mem) ▸ hK.sink_mem)
    · exact hpa (tendsto_nhds_unique hlim (hK.tendsto_atBot w hw1))
  -- a shorter and thinner tube off the curve
  have hSo : IsOpen S := P.chart.isOpen_inter_preimage_symm hK.isClosed_range.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hSo _
    (hbefore 4 ⟨by linarith [P.radius_pos], le_rfl⟩)
  set ε' := min P.radius (ε / 2)
  have hline : ∀ u ∈ Icc (-ε') (4 + ε'),
      (EuclideanSpace.single 0 u : EuclideanSpace ℝ (Fin 3)) ∈ S := fun u hu => by
    rcases le_or_gt u 4 with h4 | h4
    · exact hbefore u ⟨by linarith [hu.1, min_le_left P.radius (ε / 2)], h4⟩
    · refine hball (mem_ball_iff_norm.2 ?_)
      rw [← PiLp.single_sub, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith [hu.2, min_le_right P.radius (ε / 2)]
  obtain ⟨r, hrS, hr, hrε⟩ := ((exists_tube_subset hSo hline).and
    (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (Iic_mem_nhds
      (lt_min P.radius_pos (half_pos hε)))))).exists
  rw [mem_Ioi] at hr
  have hsub : cancellingTube r ⊆ cancellingTube P.radius := fun y hy =>
    have hle := hrε.trans (min_le_left P.radius (ε / 2))
    ⟨⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩, hy.2.trans hle⟩
  set P' := P.thin hr (hrε.trans (min_le_left _ _))
  obtain ⟨H', hH', heq, e0, e1, e2⟩ := P'.exists_cancel hp hq hp' hne hH
  have hout : ∀ z, H'.field (K z) = H.field (K z) := fun z => heq fun ⟨y, hy, hyz⟩ =>
    (hrS y ⟨by linarith [hy.1.1, show P'.radius = r from rfl],
      by linarith [hy.1.2, show P'.radius = r from rfl]⟩ hy.2).2 ⟨z, hyz.symm⟩
  have hflow : ∀ t z, H.flow t (K z) = H'.flow t (K z) := fun t z =>
    (H.isFlow.eq_of_forall_eq H'.isFlow H'.contMDiff_field (fun s => by
      obtain ⟨w, hw⟩ := hK.flow_mem s z
      rw [← hw, hout]) t).symm
  refine ⟨H', hH', ⟨⟨hK.continuous, hK.injective, ?_, ?_, fun t z => ?_, fun z hz => ?_,
    fun z hz => ?_⟩, ⟨hc.cut.contMDiff, fun z hz => ?_⟩, fun i z hz => hc.neg_iff i z ?_⟩,
    by rw [e0, Finset.card_erase_add_one hp], by rw [e1, Finset.card_erase_add_one hq],
    by rw [e2 2 le_rfl], by rw [e2 3 (by omega)]⟩
  · rw [e0]
    exact Finset.mem_erase.2 ⟨hpa.symm, hK.source_mem⟩
  · rw [e2 3 (by omega)]
    exact hK.sink_mem
  · rw [← hflow]
    exact hK.flow_mem t z
  · simpa only [← hflow] using hK.tendsto_atBot z hz
  · simpa only [← hflow] using hK.tendsto_atTop z hz
  · rw [heq fun ⟨y, hy, hyz⟩ => (hP ⟨y, hsub hy, hyz⟩).ne hz]
    exact hc.cut.pos z hz
  · rcases i with _ | _ | i
    · rw [e0] at hz; exact Finset.mem_of_mem_erase hz
    · rw [e1] at hz; exact Finset.mem_of_mem_erase hz
    · rwa [e2 _ (by omega)] at hz

/-- On a connected manifold a flow which carries a curve and has a cut becomes one with one
source and one sink with both. -/
theorem exists_heegaardFlow_carriesKnot_isCutBy [ConnectedSpace M.carrier]
    {H : LinearZeroFlow M} (hH : H.HasBranchesToExtrema) {K : Circle → M.carrier}
    (hK : H.CarriesKnot K) {h : M.carrier → ℝ} (hc : H.IsCutBy h) :
    ∃ H' : HeegaardFlow M, H'.toLinearZeroFlow.CarriesKnot K ∧ H'.toLinearZeroFlow.IsCutBy h := by
  obtain ⟨H', hP, -⟩ := exists_heegaardFlow_of_cancelKeeps (cancelKeeps_carriesKnot_isCutBy K h)
    (cancelKeeps_carriesKnot_isCutBy (M := M.reverse) (fun z => K (-z)) fun x => -h x)
    (fun _ h₁ => ⟨h₁.1.reverse, h₁.2.reverse⟩) (fun H₁ h₁ => by
      have e₁ := h₁.1.reverse
      have e₂ := h₁.2.reverse
      simp only [neg_neg] at e₁ e₂
      exact ⟨⟨e₁.continuous, e₁.injective, e₁.source_mem, e₁.sink_mem, e₁.flow_mem,
        e₁.tendsto_atBot, e₁.tendsto_atTop⟩, e₂.cut, e₂.neg_iff⟩) H hH ⟨hK, hc⟩
  exact ⟨H', hP⟩

end FloerAnalysis.KnotSplit

end
