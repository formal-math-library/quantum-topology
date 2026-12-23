/-
Moving a far point along a path off the circles.
-/
import Canon.Lemmas.FloerAnalysis.HS.FarData

/-!
# More far points

A point joined to a far point by a connected compact set off both families can be made a far
point, with that set added to the compact set that a translate must miss.

## Main results

* `FloerAnalysis.HS.IsFarData.extend`, `FloerAnalysis.HS.IsFarData.exists_extend`.
-/

open Set Filter Topology Function HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.HS

/-- **Adding a far point.** -/
theorem IsFarData.extend {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d e : ℕ}
    {a : Fin d → Circle → S} {b : Fin e → Circle → S} {Q K : Set S} {circ : S → Fin d}
    {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
    (h : IsFarData a b Q K circ lo hi ch q) {σ : Set S} {x y : S} (hσc : IsCompact σ)
    (hσ : IsPreconnected σ) (hσoff : σ ⊆ univ \ (circleSet a ∪ circleSet b)) (hx : x ∈ σ)
    (hxQ : x ∈ Q) (hy : y ∈ σ) :
    IsFarData a b (insert y Q) (K ∪ σ) circ lo hi ch q := by
  set R : Set S := univ \ (circleSet a ∪ circleSet b) with hR
  have hyR : connectedComponentIn R x = connectedComponentIn R y :=
    connectedComponentIn_eq (hσ.subset_connectedComponentIn hx hσoff hy)
  refine ⟨h.isCompact.union hσc, disjoint_union_left.2 ⟨h.disjoint, disjoint_left.2 fun z hz hzb =>
    (hσoff hz).2 (Or.inr hzb)⟩, insert_subset (Or.inr hy) (h.subset.trans subset_union_left),
    insert_subset (hσoff hy) h.off, fun z hz => (h.meets z hz).mono
      (inter_subset_inter_right _ (subset_insert _ _)), fun D hD u hu v hv huv => ?_, h.chart,
    fun p hp j => ⟨(h.quarter p hp j).1, Or.inr (h.quarter p hp j).2⟩, h.window, h.separated,
    fun p hp => ⟨Or.inl (h.ends p hp).1, Or.inl (h.ends p hp).2⟩,
    fun D hDc hD => h.passage D hDc (hD.mono_right subset_union_left)⟩
  obtain ⟨hDK, hDσ⟩ := disjoint_union_right.1 hD
  have hsub : σ ⊆ R \ D := fun z hz => ⟨hσoff hz, fun hzD => disjoint_left.1 hDσ hzD hz⟩
  have hxy : connectedComponentIn (R \ D) x = connectedComponentIn (R \ D) y :=
    connectedComponentIn_eq (hσ.subset_connectedComponentIn hx hsub hy)
  -- replace the new point by the old one
  have hrep : ∀ z ∈ insert y Q, ∃ z' ∈ Q, connectedComponentIn R z' = connectedComponentIn R z ∧
      connectedComponentIn (R \ D) z' = connectedComponentIn (R \ D) z := by
    rintro z (rfl | hz)
    exacts [⟨x, hxQ, hyR, hxy⟩, ⟨z, hz, rfl, rfl⟩]
  obtain ⟨u', hu', hu1, hu2⟩ := hrep u hu
  obtain ⟨v', hv', hv1, hv2⟩ := hrep v hv
  have hvmem : v' ∈ connectedComponentIn R u' := by
    rw [hu1, connectedComponentIn_eq huv, ← hv1]
    exact mem_connectedComponentIn (h.off hv')
  have hj := h.join D hDK u' hu' v' hv' hvmem
  have hv'' : connectedComponentIn (R \ D) v' = connectedComponentIn (R \ D) u' :=
    (connectedComponentIn_eq hj).symm
  rw [← hu2, ← hv'', hv2]
  refine mem_connectedComponentIn ⟨?_, fun hvD => ?_⟩
  · rcases hv with rfl | hv0
    exacts [hσoff hy, h.off hv0]
  · rcases hv with rfl | hv0
    exacts [disjoint_left.1 hDσ hvD hy, disjoint_left.1 hDK hvD (h.subset hv0)]

/-- **Adding finitely many far points.** -/
theorem IsFarData.exists_extend {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d e : ℕ}
    {a : Fin d → Circle → S} {b : Fin e → Circle → S} {Q K : Set S} {circ : S → Fin d}
    {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
    (h : IsFarData a b Q K circ lo hi ch q) {κ : Type*} {I : Set κ} (hI : I.Finite)
    {σ : κ → Set S} {x y : κ → S}
    (hσ : ∀ i ∈ I, IsCompact (σ i) ∧ IsPreconnected (σ i) ∧
      σ i ⊆ univ \ (circleSet a ∪ circleSet b) ∧ x i ∈ σ i ∧ x i ∈ Q ∧ y i ∈ σ i) :
    ∃ Q' K' : Set S, Q ⊆ Q' ∧ (∀ i ∈ I, y i ∈ Q') ∧ K' ⊆ K ∪ (⋃ i ∈ I, σ i) ∧
      IsFarData a b Q' K' circ lo hi ch q := by
  induction I, hI using Set.Finite.induction_on with
  | empty => exact ⟨Q, K, subset_rfl, fun i hi => absurd hi (notMem_empty i), by simp, h⟩
  | @insert i I _ _ ih =>
    obtain ⟨Q', K', hQ, hy, hK, hF⟩ := ih fun j hj => hσ j (mem_insert_of_mem _ hj)
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hσ i (mem_insert _ _)
    refine ⟨_, _, hQ.trans (subset_insert _ _), ?_, ?_, hF.extend h1 h2 h3 h4 (hQ h5) h6⟩
    · rintro j (rfl | hj)
      exacts [mem_insert _ _, mem_insert_of_mem _ (hy j hj)]
    · rw [biUnion_insert]
      rintro z (hz | hz)
      · rcases hK hz with hz | hz
        exacts [Or.inl hz, Or.inr (Or.inr hz)]
      · exact Or.inr (Or.inl hz)

end FloerAnalysis.HS

end
