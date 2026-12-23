/-
A lollipop tree has one trunk at most.
-/
import Canon.Lemmas.Checks.Proofs.LollipopComplement

/-!
# The one trunk of a lollipop tree

Trivalent vertices without loops are joined to the other vertices of a tree by more than two edges.
The vertices between two trunks would be joined to the others by the two trunks alone, so there are
no such vertices.

## Main results

* `Checks.BandedGraph.existsUnique_isTrunk`: a lollipop tree with univalent vertices has exactly
  one trunk.
-/

noncomputable section

open Set Function SimpleGraph

namespace Checks.BandedGraph

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE g : ℕ} {G : Skein.StripGraph F nV nE} {loop : Fin g → Fin nE}

/-- The valences of some vertices add up to twice the number of the edges with both ends among them,
and the number of those with one end. -/
theorem sum_mem_card_halfEdges (G : Skein.StripGraph F nV nE) (M : Finset (Fin nV)) :
    ∑ v ∈ M, (G.halfEdges v).card =
      2 * (Finset.univ.filter fun e => G.ends e false ∈ M ∧ G.ends e true ∈ M).card +
        (Finset.univ.filter fun e => ¬(G.ends e false ∈ M ↔ G.ends e true ∈ M)).card := by
  have h1 := Finset.card_eq_sum_card_fiberwise (f := fun h : Fin nE × Bool => G.ends h.1 h.2)
    (s := Finset.univ.filter fun h => G.ends h.1 h.2 ∈ M) (t := M) fun h hh => by simpa using hh
  rw [Finset.card_filter, Fintype.sum_prod_type] at h1
  rw [Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun v hv => ?_).trans (h1.symm.trans
    (Finset.sum_congr rfl fun e _ => ?_))
  · refine congrArg _ (Finset.ext fun h => ?_)
    simp only [Skein.StripGraph.halfEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h2 => ⟨h2 ▸ hv, h2⟩, fun h2 => h2.2⟩
  · rw [Fintype.sum_bool]
    by_cases h2 : G.ends e false ∈ M <;> by_cases h3 : G.ends e true ∈ M <;> simp [h2, h3]

/-- In a tree, `m > 0` trivalent vertices without loops have at least `m + 2` edges to the other
vertices. -/
theorem card_add_two_le (he : ∀ e, G.ends e false = G.ends e true ↔ e ∈ range loop)
    (hT : IsTreeOffLoops G loop) {M : Finset (Fin nV)} (hM : M.Nonempty)
    (h3 : ∀ v ∈ M, (G.halfEdges v).card = 3) (hl : ∀ i, G.ends (loop i) false ∉ M) :
    M.card + 2 ≤ (Finset.univ.filter fun e => ¬(G.ends e false ∈ M ↔ G.ends e true ∈ M)).card := by
  have h1 := sum_mem_card_halfEdges G M
  rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul] at h1
  have : Nonempty M := hM.to_subtype
  obtain ⟨T, hT1, -, hT2⟩ := connected_top.exists_isTree_le_of_le_of_isAcyclic
    (le_top (a := (loopComplement G loop).induce (M : Set (Fin nV)))) (hT.1.isAcyclic.induce _)
  have h2 := (isTree_iff_connected_and_card.1 hT2).2
  have hne : ∀ e, G.ends e false ∈ M → e ∉ range loop := by
    rintro _ h ⟨i, rfl⟩
    exact hl i h
  have h4 : {e | G.ends e false ∈ M ∧ G.ends e true ∈ M}.ncard ≤ T.edgeSet.ncard := by
    rw [← (hT.2.mono fun e h => hne e h.1).ncard_image]
    refine (ncard_le_ncard (t := Sym2.map Subtype.val '' T.edgeSet) ?_ (toFinite _)).trans
      (ncard_image_le (toFinite _))
    rintro _ ⟨e, h, rfl⟩
    exact ⟨s(⟨_, h.1⟩, ⟨_, h.2⟩), hT1 (adj_ends he (hne e h.1)), rfl⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at h4
  have h5 : Nat.card M = M.card := by simp
  have h6 : (Finset.univ.filter fun e => G.ends e false ∈ M ∧ G.ends e true ∈ M).card =
      Nat.card {e | G.ends e false ∈ M ∧ G.ends e true ∈ M} := by
    rw [Nat.card_coe_set_eq, ← ncard_coe_finset]
    simp
  have h7 : Nat.card M = Nat.card (M : Set (Fin nV)) := rfl
  have h8 := hM.card_pos
  omega

/-- **The trunk.**  A lollipop tree with univalent vertices has exactly one trunk. -/
theorem existsUnique_isTrunk (h : WRT.IsLollipopTree G loop)
    (hv : ∃ v, (G.halfEdges v).card = 1) : ∃! e, WRT.IsTrunk G loop e := by
  classical
  obtain ⟨hF, hG, hl, he, hs, ht⟩ := h
  refine (ht hv).imp fun e h => ⟨h, fun e' h' => ?_⟩
  rcases hs with ⟨-, -, rfl⟩ | ⟨-, hs⟩
  · exact Subsingleton.elim _ _
  have key : ∀ {e e'} {U U' : Set (Fin nV)},
      (∀ e₁, (G.ends e₁ false ∈ U ↔ G.ends e₁ true ∈ U) ↔ e₁ ≠ e) →
      (∀ v, (G.halfEdges v).card = 1 → v ∉ U) →
      (∀ e₁, (G.ends e₁ false ∈ U' ↔ G.ends e₁ true ∈ U') ↔ e₁ ≠ e') →
      (∀ i, G.ends (loop i) false ∈ U') → U ⊆ U' := by
    intro e e' U U' hU hv hU' hl' v hvU
    by_contra hvU'
    have hM : (Finset.univ.filter fun v => v ∈ U ∧ v ∉ U').Nonempty := ⟨v, by simp [hvU, hvU']⟩
    have h2 := card_add_two_le he (isTreeOffLoops hF hG hl he) hM
      (fun w hw => (hs w).resolve_right fun h => hv w h (Finset.mem_filter.1 hw).2.1)
      fun i hi => (Finset.mem_filter.1 hi).2.2 (hl' i)
    refine (lt_of_lt_of_le (Nat.lt_add_of_pos_left hM.card_pos) h2).not_ge ?_
    refine (Finset.card_le_card (t := {e, e'}) fun e₁ h4 => ?_).trans Finset.card_le_two
    by_contra h5
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h5
    simp [(hU e₁).2 h5.1, (hU' e₁).2 h5.2] at h4
  obtain ⟨U, hU, hlU, hvU⟩ := h
  obtain ⟨U', hU', hlU', hvU'⟩ := h'
  have h1 := (key hU hvU hU' hlU').antisymm (key hU' hvU' hU hlU)
  by_contra h2
  exact (hU' e').1 (h1 ▸ (hU e').2 h2) rfl

end Checks.BandedGraph

end
