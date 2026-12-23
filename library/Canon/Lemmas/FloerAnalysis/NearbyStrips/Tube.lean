/-
Points near a disc have coordinates in a chart family along the disc.
-/
import Mathlib.Topology.UniformSpace.OfCompactT2
import Canon.Lemmas.FloerAnalysis.GLUA.DiscChartExists
import Canon.Lemmas.FloerAnalysis.NearbyStrips.Basic
import Canon.Lemmas.FloerAnalysis.TR.NearbySections

/-!
# The tube of a disc

In a chart family along a disc `u` the points near the values of `u` have coordinates that are near
those of `u`, uniformly in time.

## Main results

* `FloerAnalysis.NearbyStrips.exists_norm_inverse_sub_le`: the tube.
* `FloerAnalysis.NearbyStrips.IsNearbyStrip.continuousOn_gap`: differences are continuous.
-/

open FloerAnalysis.TR HeegaardFloer Metric Set Topology Uniformity
open scoped ENNReal

noncomputable section

namespace FloerAnalysis.NearbyStrips

/-- A neighbourhood of the graph of a map on a compact set contains a tube of constant width. -/
theorem exists_nhdsSet_diagonal {Q X : Type*} [TopologicalSpace Q] [TopologicalSpace X]
    [CompactSpace X] [R1Space X] {K : Set Q} (hK : IsCompact K) {u : Q → X} (hu : ContinuousOn u K)
    {B : Set (Q × X)} (hB : ∀ q ∈ K, B ∈ 𝓝[K] q ×ˢ 𝓝 (u q)) :
    ∃ O ∈ 𝓝ˢ (diagonal X), ∀ q ∈ K, ∀ z, (u q, z) ∈ O → (q, z) ∈ B := by
  let := uniformSpaceOfCompactR1 (γ := X)
  rw [nhdsSet_diagonal_eq_uniformity]
  refine hK.induction_on (p := fun K => ∃ O ∈ 𝓤 X, ∀ q ∈ K, ∀ z, (u q, z) ∈ O → (q, z) ∈ B)
    ⟨univ, Filter.univ_mem, fun q hq => hq.elim⟩ (fun K K' h ⟨O, hO, h1⟩ =>
      ⟨O, hO, fun q hq => h1 q (h hq)⟩) (fun K K' ⟨O, hO, h1⟩ ⟨O', hO', h2⟩ =>
      ⟨O ∩ O', Filter.inter_mem hO hO', fun q hq z hz => hq.elim (fun h => h1 q h z hz.1)
        fun h => h2 q h z hz.2⟩) fun q hq => ?_
  obtain ⟨K', hK', N, hN, h1⟩ := Filter.mem_prod_iff.1 (hB q hq)
  obtain ⟨O, hO, h2⟩ := UniformSpace.mem_nhds_iff.1 hN
  obtain ⟨O', hO', h3⟩ := comp_mem_uniformity_sets hO
  exact ⟨K' ∩ {q' | (u q, u q') ∈ O'},
    Filter.inter_mem hK' (hu q hq (UniformSpace.ball_mem_nhds _ hO')), O', hO',
      fun q' hq' z hz => h1 ⟨hq'.1, h2 (h3 ⟨u q', hq'.2, hz⟩)⟩⟩

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {Tα Tβ : Set X}
  {x y : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : C(closedBall (0 : ℂ) 1, X)}

/-- The difference of a nearby map from the disc is continuous. -/
theorem IsNearbyStrip.continuousOn_gap (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (ξ : StripSections d p) {O : Set (X × X)}
    (hO : ∀ q ∈ strip, ∀ z, (stripForm u q, z) ∈ O → (q, z) ∈ W) {μ : ℝ} (hμ : 0 ≤ μ) {U : ℂ → X}
    (hU : IsNearbyStrip d (fun ζ => stripForm u (ζ.re, ζ.im)) O μ U) :
    ContinuousOn (gap Ψ (CR.rep ξ) U) {ζ | ζ.re ∈ Icc μ (1 - μ)} := fun ζ hζ => by
  have h1 : MapsTo (fun ζ : ℂ => (ζ.re, ζ.im)) {ζ | ζ.re ∈ Icc μ (1 - μ)} strip :=
    fun ζ hζ => ⟨⟨hμ.trans hζ.1, hζ.2.trans (sub_le_self 1 hμ)⟩, mem_univ _⟩
  have h2 : ContinuousAt (fun ζ : ℂ => (ζ.re, ζ.im)) ζ := by fun_prop
  have h3 := h.isOpen_target.mem_nhds (hO _ (h1 hζ) _ (hU.mem ζ hζ))
  have h4 := (h.contMDiffOn_inverse.continuousOn.continuousAt h3).comp
    (f := fun ζ => ((ζ.re, ζ.im), U ζ)) (h2.prodMk (hU.contMDiffAt ζ hζ).continuousAt)
  exact h4.continuousWithinAt.sub ((CR.continuousOn_rep ξ _ (h1 hζ)).comp
    (f := fun ζ : ℂ => (ζ.re, ζ.im)) h2.continuousWithinAt h1)

variable [CompactSpace X] [T2Space X]

/-- The tube of a disc near an end `c`. -/
private theorem exists_forall_end (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {ξ : StripSections d p}
    (hξ : IsSectionOf Φ ρ ξ u) {c : X} {σ t₀ : ℝ}
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, ((s, t₀), c) ∈ W ∧ Ψ ((s, t₀), c) = 0)
    (hs : ∀ (s t : ℝ) (z : X), R < σ * t → ((s, t₀), z) ∈ W →
      ((s, t), z) ∈ W ∧ Ψ ((s, t), z) = Ψ ((s, t₀), z))
    (hlim : ∀ U ∈ 𝓝 c, ∃ M, ∀ q ∈ strip, M ≤ σ * q.2 → stripForm u q ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, ∃ O ∈ 𝓝ˢ (diagonal X), ∀ q ∈ strip, T ≤ σ * q.2 → ∀ z, (stripForm u q, z) ∈ O →
      (q, z) ∈ W ∧ ‖Ψ (q, z) - CR.rep ξ q‖ < ε := by
  let := uniformSpaceOfCompactR1 (γ := X)
  rw [nhdsSet_diagonal_eq_uniformity]
  obtain ⟨O, hO, h1⟩ := UniformSpace.mem_nhds_iff.1 (h.eventually_inverse_small hc (half_pos hε))
  obtain ⟨O', hO', h2⟩ := comp_mem_uniformity_sets hO
  obtain ⟨M, hM⟩ := hlim _ (UniformSpace.ball_mem_nhds c hO')
  refine ⟨max M (R + 1), O', hO', fun q hq hqM z hz => ?_⟩
  have h3 (z : X) (hz : (stripForm u q, z) ∈ O') : (q, z) ∈ W ∧ ‖Ψ (q, z)‖ < ε / 2 := by
    have h4 := h1 (h2 ⟨_, hM q hq ((le_max_left _ _).trans hqM), hz⟩) q.1 hq.1
    have h5 := hs q.1 q.2 z (by linarith [le_max_right M (R + 1)]) h4.1
    exact ⟨h5.1, h5.2 ▸ h4.2⟩
  have h4 := (h3 _ (refl_mem_uniformity hO')).2
  rw [(hξ.eq_inverse h hq).2] at h4
  exact ⟨(h3 z hz).1, (norm_sub_le _ _).trans_lt (by linarith [(h3 z hz).2])⟩

/-- **The tube of a disc**: nearby points have coordinates near those of the disc. -/
theorem exists_norm_inverse_sub_le (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hu : IsWhitneyDisk Tα Tβ x y u) {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ u) {ε : ℝ}
    (hε : 0 < ε) : ∃ O ∈ 𝓝ˢ (diagonal X), ∀ q ∈ strip, ∀ z, (stripForm u q, z) ∈ O →
      (q, z) ∈ W ∧ ‖Ψ (q, z) - CR.rep ξ q‖ < ε := by
  obtain ⟨hy, hx⟩ := GLUA.stripForm_limits hu
  obtain ⟨T₁, O₁, hO₁, h1⟩ := exists_forall_end (σ := 1) (t₀ := R + 1) h hξ
    (fun s hs => h.inverse_top hs (by linarith)) (fun s t z ht hz =>
      h.inverse_static_pos hz (by linarith) (by linarith)) (fun U hU => by simpa using hy U hU) hε
  obtain ⟨T₂, O₂, hO₂, h2⟩ := exists_forall_end (σ := -1) (t₀ := -(R + 1)) h hξ
    (fun s hs => h.inverse_bottom hs (by linarith)) (fun s t z ht hz =>
      h.inverse_static_neg hz (by linarith) (by linarith)) (fun U hU => by
        obtain ⟨M, hM⟩ := hx U hU
        exact ⟨M, fun q hq hqM => hM q hq (by linarith)⟩) hε
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-T₂) T₁) := isCompact_Icc.prod isCompact_Icc
  have hKs : Icc (0 : ℝ) 1 ×ˢ Icc (-T₂) T₁ ⊆ strip := prod_mono subset_rfl (subset_univ _)
  obtain ⟨O₃, hO₃, h3⟩ := exists_nhdsSet_diagonal hK (u := stripForm u)
    ((StripDisc.continuousOn_stripForm u).mono hKs)
    (B := {p | p ∈ W ∧ ‖Ψ p - CR.rep ξ p.1‖ < ε}) fun q hq => by
      have h4 := hξ.eq_inverse h (hKs hq)
      rw [← nhdsWithin_univ (stripForm u q), ← nhdsWithin_prod_eq]
      have h5 : ContinuousWithinAt (fun p => ‖Ψ p - CR.rep ξ p.1‖)
          ((Icc (0 : ℝ) 1 ×ˢ Icc (-T₂) T₁) ×ˢ univ) (q, stripForm u q) :=
        ((h.contMDiffOn_inverse.continuousOn.continuousAt
          (h.isOpen_target.mem_nhds h4.1)).continuousWithinAt.sub
            (((CR.continuousOn_rep ξ).mono hKs q hq).comp continuousWithinAt_fst
              fun p hp => hp.1)).norm
      exact Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (h.isOpen_target.mem_nhds h4.1))
        (h5.eventually_lt continuousWithinAt_const (by
          simpa only [h4.2, sub_self, norm_zero] using hε))
  refine ⟨O₁ ∩ O₂ ∩ O₃, Filter.inter_mem (Filter.inter_mem hO₁ hO₂) hO₃, fun q hq z hz => ?_⟩
  rcases le_total T₁ q.2 with h4 | h4
  · exact h1 q hq (by linarith) z hz.1.1
  · rcases le_total q.2 (-T₂) with h5 | h5
    · exact h2 q hq (by linarith) z hz.1.2
    · exact h3 q ⟨hq.1, h5, h4⟩ z hz.2

end FloerAnalysis.NearbyStrips
