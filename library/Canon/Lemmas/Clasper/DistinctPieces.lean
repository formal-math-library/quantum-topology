/-
The pieces of a graph clasper are determined as sets.
-/
import Canon.Lemmas.Clasper.EdgeIncidence

/-!
# The pieces of a graph clasper

The leaves, disk-leaves, nodes and edges of a graph clasper are distinct sets, and no leaf lies in
an edge.

## Main results

* `Clasper.GraphClasper.leaf_injective`, `diskLeaf_injective`, `node_injective`, `edge_injective`.
* `Clasper.GraphClasper.ncard_range_leaf` and so on: the numbers of the pieces.
* `Clasper.GraphClasper.not_leaf_subset_edge`.
-/

open Set
open scoped Manifold ContDiff

namespace Clasper.GraphClasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- Distinct constituents of a graph clasper are distinct sets. -/
theorem constituent_injective (G : GraphClasper o γ) :
    Function.Injective (Sum.elim G.leaf (Sum.elim G.diskLeaf G.node)) := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  intro c c' hcc
  have h1 : ∀ c : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes,
      ((0 : ℝ), (1 : ℂ)) ∈ stdPiece c := by
    rintro (l | d | v)
    · exact zero_one_mem_stdAnnulus
    · exact zero_one_mem_stdDisc
    · exact zero_one_mem_stdDisc
  have hmem : χ c (0, 1) ∈ χ c' '' stdPiece c' := by
    rw [← h.constituent_eq, ← hcc, h.constituent_eq]
    exact mem_image_of_mem _ (h1 c)
  obtain ⟨p', hp', e⟩ := hmem
  rcases (h.2.2.2.2.2.2.1 _ _ _ _ (stdPiece_subset_chartDomain c (h1 c))
    (stdPiece_subset_chartDomain c' hp')).1 e.symm with ⟨hc, -⟩ | ⟨x, y, -, -, -, -, q, hq, e', -⟩
  · exact hc
  · exfalso
    have h2 : (1 : ℂ) = slotDir (endSlot x) * q.2 := congrArg Prod.snd e'
    have h3 : ‖q.2‖ = 1 := by
      have := congrArg norm h2
      rwa [norm_one, norm_mul, norm_slotDir, one_mul, eq_comm] at this
    have h4 := Complex.re_le_norm q.2
    have h5 : 17 / 10 < q.2.re := hq.2.1
    linarith

theorem leaf_injective (G : GraphClasper o γ) : Function.Injective G.leaf :=
  G.constituent_injective.comp Sum.inl_injective

theorem diskLeaf_injective (G : GraphClasper o γ) : Function.Injective G.diskLeaf :=
  G.constituent_injective.comp (Sum.inr_injective.comp Sum.inl_injective)

theorem node_injective (G : GraphClasper o γ) : Function.Injective G.node :=
  G.constituent_injective.comp (Sum.inr_injective.comp Sum.inr_injective)

/-- Distinct edges of a graph clasper are distinct sets. -/
theorem edge_injective (G : GraphClasper o γ) : Function.Injective G.edge := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  intro e e' hee
  by_contra hne
  have he : (ends (ends.symm (e, false))).1 = e := by rw [Equiv.apply_symm_apply]
  have h6 := h.2.2.2.2.2.1 (ends.symm (e, false))
  rw [he] at h6
  refine h.band_notMem_edge (ends.symm (e, false)) two_mem_stdBand (e' := e')
    (fun h => hne (by rw [h, he])) ?_
  rw [← hee, h6]
  exact mem_image_of_mem _ (mem_image_of_mem _ two_mem_stdBand)

/-- The leaves are counted by their number as sets. -/
theorem ncard_range_leaf (G : GraphClasper o γ) : (range G.leaf).ncard = G.numLeaves := by
  rw [← image_univ, ncard_image_of_injective _ G.leaf_injective, ncard_univ, Nat.card_fin]

theorem ncard_range_diskLeaf (G : GraphClasper o γ) :
    (range G.diskLeaf).ncard = G.numDiskLeaves := by
  rw [← image_univ, ncard_image_of_injective _ G.diskLeaf_injective, ncard_univ, Nat.card_fin]

theorem ncard_range_node (G : GraphClasper o γ) : (range G.node).ncard = G.numNodes := by
  rw [← image_univ, ncard_image_of_injective _ G.node_injective, ncard_univ, Nat.card_fin]

theorem ncard_range_edge (G : GraphClasper o γ) : (range G.edge).ncard = G.numEdges := by
  rw [← image_univ, ncard_image_of_injective _ G.edge_injective, ncard_univ, Nat.card_fin]

/-- When an edge is replaced by two, there is one edge more. -/
theorem numEdges_eq_add_one {G G' : GraphClasper o γ} {e : Fin G.numEdges}
    {f : Bool → Fin G'.numEdges} (hf : Function.Injective (G'.edge ∘ f))
    (h : range G'.edge \ range (G'.edge ∘ f) = range G.edge \ {G.edge e}) :
    G'.numEdges = G.numEdges + 1 := by
  have h1 : (range (G'.edge ∘ f)).ncard = 2 := by
    rw [← image_univ, ncard_image_of_injective _ hf, ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_bool]
  have h2 := ncard_sdiff_add_ncard_of_subset (range_comp_subset_range f G'.edge)
  have h3 := ncard_sdiff_add_ncard_of_subset
    (singleton_subset_iff.2 (mem_range_self (f := G.edge) e))
  rw [G'.ncard_range_edge, h1, h] at h2
  rw [G.ncard_range_edge, ncard_singleton] at h3
  omega

/-- No leaf lies in an edge. -/
theorem not_leaf_subset_edge (G : GraphClasper o γ) (l : Fin G.numLeaves) (e : Fin G.numEdges) :
    ¬ G.leaf l ⊆ G.edge e := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  intro hsub
  have h6 := h.2.2.2.2.2.1 (ends.symm (e, false))
  rw [Equiv.apply_symm_apply] at h6
  have h1 : χ (Sum.inl l) (0, 1) ∈ G.edge e := by
    refine hsub ?_
    rw [h.2.2.1]
    exact mem_image_of_mem _ zero_one_mem_stdAnnulus
  rw [h6] at h1
  obtain ⟨_, ⟨q, hq, rfl⟩, hqe⟩ := h1
  have key : ∀ (k : Fin 3) (q : ℝ × ℂ), q ∈ stdBand → ((0 : ℝ), (1 : ℂ)) ≠ slotRot k q := by
    intro k q hq e'
    have h2 : (1 : ℂ) = slotDir k * q.2 := congrArg Prod.snd e'
    have h3 : ‖q.2‖ = 1 := by
      have := congrArg norm h2
      rwa [norm_one, norm_mul, norm_slotDir, one_mul, eq_comm] at this
    have h4 := Complex.re_le_norm q.2
    have h5 : 2 ≤ q.2.re := hq.2.1
    linarith
  rcases h.eq_or_of_band_eq _ hq (zero_one_mem_chartDomain (Sum.inl l)) hqe with
    ⟨-, e'⟩ | ⟨y, -, -, -, e'⟩
  · exact key _ _ hq e'
  · exact key _ _ (stdFlip_mem_stdBand _ hq) e'

end Clasper.GraphClasper
