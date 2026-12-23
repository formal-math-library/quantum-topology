/-
Collapsing subgraphs as joins of insertions.
-/
import Canon.FieldTheory.BVBFV.LieTheory
import Canon.Lemmas.FieldTheory.BVBFV.BoundaryWord
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.OperatorKernel
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.Pointwise
import Canon.FieldTheoryResults.BVBFV.CollapsingGraph

/-!
# Collapsing subgraphs as joins of insertions

The half-edges of a subgraph that collapses on the composite fields of a list are the insertions at
its bulk vertices and at these fields, and its edges are the joins.

## Main results

* `FieldTheoryResults.BVBFV.sum_collapsingGraph`: a sum over the monomials and joins is one over the
  collapsing subgraphs.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {G : GaugeData n M N}

/-- The words of the composite fields of a list. -/
abbrev blockWord (S : List (G.variables ι).Point) (b : Fin (boundaryCount G S)) : List ι :=
  (blockAt G S b).2

variable {V : BFLikeTheory n M (1 : ι → ℤ)} {inA : Bool} {S : List (G.variables ι).Point} {k : ℕ}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The composite fields of a list on a part are on this part. -/
theorem blockAt_fst (hS : IsOnPart G inA S) (b : Fin (boundaryCount G S)) :
    (blockAt G S b).1 = inA := by
  obtain ⟨J, hJ⟩ := hS (S.get ((boundaryPositions G S).get b)) (List.get_mem _ _)
  rw [blockAt, hJ]
  rfl

/-- The half-edges of a collapsing subgraph are the insertions. -/
abbrev toInsertion {τ : Fin k → V.Monomial}
    (h : FeynmanGraph.HalfEdge V τ fun b => (inA, blockWord S b)) :
    BVBFV.HalfEdge V.toInteraction G τ S := h

/-- The field of a half-edge. -/
theorem field_toInsertion (hS : IsOnPart G inA S) {τ : Fin k → V.Monomial}
    (h : FeynmanGraph.HalfEdge V τ fun b => (inA, blockWord S b)) :
    (toInsertion h).field = h.field := by
  rcases h with h | ⟨b, p⟩
  · rfl
  · simp only [FeynmanGraph.HalfEdge.field, BVBFV.HalfEdge.field, blockAt_fst hS]

/-- Half-edges may be joined by an edge if their fields are `A^i` and `B_i` and their vertices are
different. -/
theorem canJoin_toInsertion (hS : IsOnPart G inA S) {τ : Fin k → V.Monomial}
    (h h' : FeynmanGraph.HalfEdge V τ fun b => (inA, blockWord S b)) :
    (toInsertion h).CanJoin (toInsertion h') ↔
      h'.field = h.field.swap ∧ h'.vertex ≠ h.vertex := by
  have hs : ((∃ i, (toInsertion h).field = Sum.inl i ∧ (toInsertion h').field = Sum.inr i) ∨
      ∃ i, (toInsertion h).field = Sum.inr i ∧ (toInsertion h').field = Sum.inl i) ↔
        h'.field = h.field.swap := by
    rw [field_toInsertion hS, field_toInsertion hS]
    rcases h.field with i | i <;> rcases h'.field with j | j <;> simp [eq_comm]
  refine (and_congr_left' hs).trans (and_congr_right fun hf => ?_)
  rcases h with h | ⟨b, p⟩ <;> rcases h' with h' | ⟨b', p'⟩
  · exact ⟨fun H hv => H h h' rfl rfl (Sum.inl.inj hv).symm,
      fun H g g' hg hg' e => H (congrArg Sum.inl ((congrArg Sigma.fst (Sum.inl.inj hg')).trans
        (e.symm.trans (congrArg Sigma.fst (Sum.inl.inj hg)).symm)))⟩
  · exact ⟨fun _ => Sum.inr_ne_inl, fun _ g g' _ hg' => (Sum.inr_ne_inl hg').elim⟩
  · exact ⟨fun _ => Sum.inl_ne_inr, fun _ g g' hg _ => (Sum.inr_ne_inl hg).elim⟩
  · refine ⟨fun _ _ => ?_, fun _ g g' hg _ => (Sum.inr_ne_inl hg).elim⟩
    revert hf
    cases inA <;> simp [FeynmanGraph.HalfEdge.field]

/-- The edges of a collapsing subgraph are joins. -/
theorem isCollapsedGraph_partner (hS : IsOnPart G inA S)
    (Γ : CollapsingGraph V inA k (blockWord S)) :
    IsCollapsedGraph V.toInteraction G Γ.monomial S inA Γ.partner := by
  refine ⟨fun h h' e => ⟨Γ.partner_partner e,
    (canJoin_toInsertion hS h h').2 ⟨Γ.field_partner e, Γ.vertex_partner e⟩⟩, fun h e => ?_⟩
  have hl := (congrArg Sum.isRight (field_toInsertion hS h)).trans (Γ.field_leaf h e)
  change ∃ i, (toInsertion (inA := inA) h).field = _
  revert hl
  rcases (toInsertion (inA := inA) h).field with i | i <;> cases inA <;> simp

open Classical in
/-- **A sum over monomials and joins** is one over the collapsing subgraphs. -/
theorem sum_collapsingGraph (hS : IsOnPart G inA S) {R : Type*} [AddCommMonoid R]
    (Φ : (τ : Fin (k + 1) → V.toInteraction.Monomial) → (BVBFV.HalfEdge V.toInteraction G τ S →
      Option (BVBFV.HalfEdge V.toInteraction G τ S)) → R) :
    (∑ τ : Fin (k + 1) → V.toInteraction.Monomial,
      ∑ P ∈ Finset.univ.filter (IsCollapsedGraph V.toInteraction G τ S inA), Φ τ P) =
      ∑ Γ : CollapsingGraph V inA k (blockWord S), Φ Γ.monomial Γ.partner := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun Γ _ => ⟨Γ.monomial, Γ.partner⟩) (fun Γ _ => Finset.mem_sigma.2
    ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, isCollapsedGraph_partner hS Γ⟩⟩)
    (fun Γ _ Γ' _ e => ?_) (fun Q hQ => ?_) fun Γ _ => rfl
  · obtain ⟨⟨⟨τ, _, p, _, _⟩, _⟩, _⟩ := Γ
    obtain ⟨⟨⟨τ', _, p', _, _⟩, _⟩, _⟩ := Γ'
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 e
    obtain rfl := eq_of_heq h
    rfl
  · obtain ⟨τ, Q⟩ := Q
    have hQ := (Finset.mem_filter.1 (Finset.mem_sigma.1 hQ).2).2
    refine ⟨{ monomial := τ
              word_ne_nil := Supplements.blockAt_ne_nil S
              partner := Q
              partner_partner := fun {h h'} e => (hQ.1 h h' e).1
              field_partner := fun {h h'} e => ((canJoin_toInsertion hS h h').1 (hQ.1 h h' e).2).1
              vertex_partner := fun {h h'} e => ((canJoin_toInsertion hS h h').1 (hQ.1 h h' e).2).2
              field_leaf := fun h e => ?_ }, Finset.mem_univ _, rfl⟩
    obtain ⟨i, hi⟩ := hQ.2 h e
    refine (congrArg Sum.isRight ((field_toInsertion hS h).symm.trans hi)).trans ?_
    cases inA <;> rfl

section Lists

variable (Γ : CollapsingGraph V inA k (blockWord S))

/-- The half-edges in order are the insertions in order. -/
theorem halfEdges_eq : Γ.halfEdges = insertionList V.toInteraction G Γ.monomial S := by
  simp only [FeynmanGraph.halfEdges, insertionList, List.flatMap_append, List.flatMap_map]
  rfl

/-- The leaves are the external insertions. -/
theorem leaves_eq :
    Γ.leaves = externalInsertions V.toInteraction G Γ.monomial S Γ.partner := by
  rw [FeynmanGraph.leaves, halfEdges_eq]
  rfl

/-- The word of the leaves. -/
theorem word_eq (hS : IsOnPart G inA S) :
    Γ.word = externalWord V.toInteraction G Γ.monomial S Γ.partner := by
  rw [CollapsingGraph.word, leaves_eq]
  exact List.map_congr_left fun h _ => congrArg _ (field_toInsertion hS h).symm

/-- The number of edges. -/
theorem length_edges (hS : IsOnPart G inA S) :
    Γ.edges.length = internalEdgeCount V.toInteraction G Γ.monomial S Γ.partner := by
  rw [internalEdgeCount_eq_countP (isCollapsedGraph_partner hS Γ).1, FeynmanGraph.edges,
    List.length_filterMap_eq_countP, ← List.countP_eq_length_filter, halfEdges_eq]
  refine List.countP_congr fun h _ => ?_
  have hf := field_toInsertion hS h
  change _ ↔ ((Γ.partner h).isSome && (toInsertion h).field.isLeft) = true
  rw [← hf]
  rcases Γ.partner h with - | h' <;> rcases (toInsertion h).field with i | i <;> simp

end Lists

end FieldTheoryResults.BVBFV
