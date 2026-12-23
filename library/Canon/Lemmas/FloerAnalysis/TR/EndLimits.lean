/-
Uniform limits, bounds and uniform continuity of maps with limits at both ends of `K × ℝ`.
-/
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Maps with limits at the ends

Let `K` be compact and `f` a continuous map on `K × ℝ` such that `f (a, t)` has a limit `g a₀` as
`a → a₀` in `K` and `t → ±∞`.  Then `g` is continuous, the limit is uniform on `K`, `f` is
bounded and `a ↦ f (a, ·)` is continuous for uniform convergence.

## Main results

* `FloerAnalysis.eventually_forall_norm_sub_le_of_tendsto`, `FloerAnalysis.exists_bound_of_ends`,
  `FloerAnalysis.eventually_forall_norm_sub_le_of_ends`.
-/

open Set Filter Metric
open scoped Topology

namespace FloerAnalysis

variable {α E : Type*} [PseudoMetricSpace α] [NormedAddCommGroup E] {K : Set α}
  {f : α × ℝ → E} {g gp gm : α → E}

/-- The limit function of a map with joint limits is continuous. -/
theorem continuousOn_of_tendsto_end {l : Filter ℝ} [l.NeBot]
    (h : ∀ a ∈ K, Tendsto f ((𝓝[K] a) ×ˢ l) (𝓝 (g a))) : ContinuousOn g K := by
  intro a ha
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨U, hU, T, hT, hUT⟩ := mem_prod_iff.1 ((h a ha) (ball_mem_nhds (g a) (half_pos hε)))
  filter_upwards [hU, self_mem_nhdsWithin] with b hbU hbK
  have hlim : Tendsto (fun t => f (b, t)) l (𝓝 (g b)) :=
    (h b hbK).comp (Tendsto.prodMk (tendsto_nhdsWithin_iff.2
      ⟨tendsto_const_nhds, Eventually.of_forall fun _ => hbK⟩) tendsto_id)
  have : dist (g b) (g a) ≤ ε / 2 :=
    le_of_tendsto (hlim.dist tendsto_const_nhds)
      (by filter_upwards [hT] with t ht using
          (mem_ball.1 (hUT (show (b, t) ∈ U ×ˢ T from ⟨hbU, ht⟩))).le)
  linarith

/-- Joint limits over a compact set are uniform. -/
theorem eventually_forall_norm_sub_le_of_tendsto {l : Filter ℝ} [l.NeBot] (hK : IsCompact K)
    (h : ∀ a ∈ K, Tendsto f ((𝓝[K] a) ×ˢ l) (𝓝 (g a))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in l, ∀ a ∈ K, ‖f (a, t) - g a‖ ≤ ε := by
  have hg := continuousOn_of_tendsto_end h
  refine hK.induction_on (p := fun s => ∀ᶠ t in l, ∀ a ∈ s, ‖f (a, t) - g a‖ ≤ ε)
    (Eventually.of_forall fun t a ha => ha.elim) (fun s s' hss' hs' => hs'.mono fun t ht a ha =>
      ht a (hss' ha))
    (fun s s' hs hs' => (hs.and hs').mono fun t ht a ha => ha.elim (ht.1 a) (ht.2 a)) ?_
  intro a ha
  obtain ⟨U, hU, T, hT, hUT⟩ := mem_prod_iff.1 ((h a ha) (ball_mem_nhds (g a) (half_pos hε)))
  refine ⟨U ∩ g ⁻¹' ball (g a) (ε / 2), inter_mem hU (hg a ha (ball_mem_nhds _ (half_pos hε))), ?_⟩
  filter_upwards [hT] with t ht b hb
  rw [← dist_eq_norm]
  have h1 := mem_ball.1 (hUT (show (b, t) ∈ U ×ˢ T from ⟨hb.1, ht⟩))
  have h2 := mem_ball.1 hb.2
  linarith [dist_triangle (f (b, t)) (g a) (g b), dist_comm (g b) (g a)]

/-- A continuous map with limits at both ends is bounded. -/
theorem exists_bound_of_ends (hK : IsCompact K) (hf : ContinuousOn f (K ×ˢ univ))
    (hp : ∀ a ∈ K, Tendsto f ((𝓝[K] a) ×ˢ atTop) (𝓝 (gp a)))
    (hm : ∀ a ∈ K, Tendsto f ((𝓝[K] a) ×ˢ atBot) (𝓝 (gm a))) :
    ∃ C, ∀ a ∈ K, ∀ t, ‖f (a, t)‖ ≤ C := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (eventually_forall_norm_sub_le_of_tendsto hK hp one_pos)
  obtain ⟨T', hT'⟩ := eventually_atBot.1 (eventually_forall_norm_sub_le_of_tendsto hK hm one_pos)
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn (continuousOn_of_tendsto_end hp)
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn (continuousOn_of_tendsto_end hm)
  obtain ⟨C₃, hC₃⟩ := (hK.prod (isCompact_Icc (a := T') (b := T))).exists_bound_of_continuousOn
    (hf.mono (Set.prod_mono le_rfl (subset_univ _)))
  refine ⟨max (C₁ + 1) (max (C₂ + 1) C₃), fun a ha t => ?_⟩
  by_cases h1 : T ≤ t
  · refine le_trans ?_ (le_max_left _ _)
    linarith [norm_le_insert' (f (a, t)) (gp a), hT t h1 a ha, hC₁ a ha]
  by_cases h2 : t ≤ T'
  · refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
    linarith [norm_le_insert' (f (a, t)) (gm a), hT' t h2 a ha, hC₂ a ha]
  · exact (hC₃ (a, t) ⟨ha, (not_le.1 h2).le, (not_le.1 h1).le⟩).trans
      ((le_max_right _ _).trans (le_max_right _ _))

/-- A continuous map with limits at both ends is uniformly continuous in the point of `K`,
uniformly in `t`. -/
theorem eventually_forall_norm_sub_le_of_ends (hK : IsCompact K) (hf : ContinuousOn f (K ×ˢ univ))
    (hp : ∀ a ∈ K, Tendsto f ((𝓝[K] a) ×ˢ atTop) (𝓝 (gp a)))
    (hm : ∀ a ∈ K, Tendsto f ((𝓝[K] a) ×ˢ atBot) (𝓝 (gm a))) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a ∈ K, ∀ b ∈ K, dist a b < δ → ∀ t, ‖f (a, t) - f (b, t)‖ ≤ ε := by
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨T, hT⟩ := eventually_atTop.1 (eventually_forall_norm_sub_le_of_tendsto hK hp hε3)
  obtain ⟨T', hT'⟩ := eventually_atBot.1 (eventually_forall_norm_sub_le_of_tendsto hK hm hε3)
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous (continuousOn_of_tendsto_end hp)) _ hε3
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous (continuousOn_of_tendsto_end hm)) _ hε3
  obtain ⟨δ₃, hδ₃, h₃⟩ := Metric.uniformContinuousOn_iff.1
    ((hK.prod (isCompact_Icc (a := T') (b := T))).uniformContinuousOn_of_continuous
      (hf.mono (Set.prod_mono le_rfl (subset_univ _)))) _ hε
  refine ⟨min δ₁ (min δ₂ δ₃), by positivity, fun a ha b hb hab t => ?_⟩
  have hd₁ := hab.trans_le (min_le_left _ _)
  have hd₂ := hab.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hd₃ := hab.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  by_cases h1 : T ≤ t
  · have e := h₁ a ha b hb hd₁
    rw [dist_eq_norm] at e
    calc ‖f (a, t) - f (b, t)‖ = ‖(f (a, t) - gp a) + (gp a - gp b) + (gp b - f (b, t))‖ := by
          congr 1; abel
      _ ≤ ε / 3 + ε / 3 + ε / 3 := norm_add₃_le.trans (add_le_add (add_le_add (hT t h1 a ha) e.le)
          (by rw [norm_sub_rev]; exact hT t h1 b hb))
      _ = ε := by ring
  by_cases h2 : t ≤ T'
  · have e := h₂ a ha b hb hd₂
    rw [dist_eq_norm] at e
    calc ‖f (a, t) - f (b, t)‖ = ‖(f (a, t) - gm a) + (gm a - gm b) + (gm b - f (b, t))‖ := by
          congr 1; abel
      _ ≤ ε / 3 + ε / 3 + ε / 3 := norm_add₃_le.trans (add_le_add (add_le_add (hT' t h2 a ha) e.le)
          (by rw [norm_sub_rev]; exact hT' t h2 b hb))
      _ = ε := by ring
  · have hmem : t ∈ Icc T' T := ⟨(not_le.1 h2).le, (not_le.1 h1).le⟩
    have e := h₃ (a, t) ⟨ha, hmem⟩ (b, t) ⟨hb, hmem⟩ (by simpa [Prod.dist_eq, hδ₃] using hd₃)
    rw [dist_eq_norm] at e
    exact e.le

end FloerAnalysis
