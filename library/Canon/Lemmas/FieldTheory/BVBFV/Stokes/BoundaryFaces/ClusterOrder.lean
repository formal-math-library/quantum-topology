/-
The order of the items of a collapsing subgraph.
-/
import Canon.FieldTheory.BVBFV.Collapse
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.SplitSign

/-!
# The items of a collapsing subgraph in order

Ordered by `BVBFV.collapsedRank` at the positions, the action of a collapsing subgraph becomes
the blocks of its internal factors, followed by its external insertions in order.

## Main definitions

* `BVBFV.subgraphFactorSlots`, `BVBFV.subgraphBlock`: the internal factors and their items.
* `BVBFV.subgraphItems`, `BVBFV.subgraphExternals`: the internal and the external items.

## Main results

* `BVBFV.pairwise_subgraphKey`: they stand in order.
* `BVBFV.subgraphItems_append_perm`: they make up the action.
* `BVBFV.internalFactors_eq_map`: the internal factors by their places.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {k : ℕ} {τ : Fin k → V.Monomial} {S : List (G.variables ι).Point}
  {Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)}

/-- An insertion is at the `A`-end of an internal edge. -/
def isInternalHead (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)) (g : HalfEdge V G τ S) :
    Bool :=
  (Q g).isSome && g.field.isLeft

/-- The places of the internal factors, in order. -/
def subgraphFactorSlots (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)) :
    List (GraphSlot V G τ S) :=
  ((List.finRange k).map fun v => Sum.inl (Sum.inl v)) ++
    ((List.finRange (boundaryCount G S)).map fun b => Sum.inl (Sum.inr b)) ++
      ((insertionList V G τ S).filter (isInternalHead Q)).map Sum.inr

/-- The places of insertions with an internal factor. -/
theorem inr_mem_subgraphFactorSlots {g : HalfEdge V G τ S} :
    Sum.inr g ∈ subgraphFactorSlots Q ↔ isInternalHead Q g = true := by
  simp [subgraphFactorSlots, mem_insertionList]

/-- The items of an internal factor. -/
def subgraphBlock (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)) :
    GraphSlot V G τ S → List (GraphSlot V G τ S)
  | Sum.inl v => [Sum.inl v]
  | Sum.inr g => Sum.inr g :: ((Q g).map Sum.inr).toList

/-- The internal items, by blocks. -/
def subgraphItems (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)) : List (GraphSlot V G τ S) :=
  (subgraphFactorSlots Q).flatMap (subgraphBlock Q)

/-- The external items. -/
def subgraphExternals (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)) :
    List (GraphSlot V G τ S) :=
  (externalInsertions V G τ S Q).map Sum.inr

/-- The key of an item of a collapsing subgraph. -/
abbrev subgraphKey (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)) : GraphSlot V G τ S → ℕ :=
  slotKey (collapsedRank V G τ S Q HalfEdge.position)

/-- The positions lie below the number of insertions. -/
theorem position_lt_insertionCount (g : HalfEdge V G τ S) :
    g.position < (∑ v, V.arity (τ v)) + ∑ b, (blockAt G S b).2.length := by
  rcases g with g | ⟨b, p⟩
  · exact (position_inl_lt_sum g).trans_le (Nat.le_add_right _ _)
  · simp only [HalfEdge.position, ← Finset.sum_filter]
    have hm := Finset.sum_le_sum_of_subset (f := fun c => (blockAt G S c).2.length)
      (Finset.subset_univ (insert b (Finset.univ.filter (· < b))))
    rw [Finset.sum_insert (by simp)] at hm
    omega

/-- The keys in an internal block. -/
theorem collapsedRank_of_head (hQ : IsJoining V G τ S Q) {g g' : HalfEdge V G τ S}
    (hg : Q g = some g') (hf : g.field.isLeft) (key : HalfEdge V G τ S → ℕ) :
    collapsedRank V G τ S Q key g = k + boundaryCount G S + 2 * g.position ∧
      collapsedRank V G τ S Q key g' = k + boundaryCount G S + (2 * g.position + 1) := by
  obtain ⟨e', ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩, -⟩ := hQ g g' hg
  · simp [collapsedRank, hg, e', h1, h2]
  · simp [h1] at hf

/-- The keys of the items of an internal block. -/
theorem subgraphKey_mem_block (hQ : IsJoining V G τ S Q) {g : HalfEdge V G τ S}
    (hg : isInternalHead Q g) {z : GraphSlot V G τ S} (hz : z ∈ subgraphBlock Q (Sum.inr g)) :
    k + boundaryCount G S + 2 * g.position ≤ subgraphKey Q z ∧
      subgraphKey Q z ≤ k + boundaryCount G S + (2 * g.position + 1) := by
  simp only [isInternalHead, Bool.and_eq_true] at hg
  obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.1 hg.1
  obtain ⟨e1, e2⟩ := collapsedRank_of_head hQ hg' hg.2 HalfEdge.position
  simp only [subgraphBlock, hg', Option.map_some, Option.toList_some, List.mem_cons,
    List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · simp only [subgraphKey, slotKey, e1]; omega
  · simp only [subgraphKey, slotKey, e2]; omega

/-- The key of an external item. -/
theorem subgraphKey_external {g : HalfEdge V G τ S} (hg : Q g = none) :
    subgraphKey Q (Sum.inr g) = k + boundaryCount G S +
      (2 * (∑ v, V.arity (τ v) + ∑ b, (blockAt G S b).2.length) + g.position) := by
  simp [subgraphKey, slotKey, collapsedRank, hg]

/-- **The items stand in order**, the internal blocks before the externals. -/
theorem pairwise_subgraphKey (hQ : IsJoining V G τ S Q) :
    (subgraphItems Q ++ subgraphExternals Q).Pairwise
      fun z z' => subgraphKey Q z < subgraphKey Q z' := by
  have hfac : ∀ {g}, g ∈ ((insertionList V G τ S).filter (isInternalHead Q)) →
      isInternalHead Q g = true := fun h => (List.mem_filter.1 h).2
  simp only [subgraphItems, subgraphFactorSlots, subgraphExternals, List.flatMap_append,
    List.flatMap_map, subgraphBlock, ← List.map_eq_flatMap, List.pairwise_append,
    List.pairwise_map, List.mem_append, List.mem_map, List.pairwise_flatMap]
  refine ⟨⟨⟨?_, ?_, ?_⟩, ⟨fun g hg => ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · exact (List.pairwise_lt_finRange k).imp fun h => h
  · exact (List.pairwise_lt_finRange _).imp fun h => Nat.add_lt_add_left h k
  · rintro _ ⟨i, -, rfl⟩ _ ⟨b, -, rfl⟩
    simp only [subgraphKey, slotKey]
    omega
  · have hg' := hfac hg
    simp only [isInternalHead, Bool.and_eq_true] at hg'
    obtain ⟨g', hgg⟩ := Option.isSome_iff_exists.1 hg'.1
    obtain ⟨e1, e2⟩ := collapsedRank_of_head hQ hgg hg'.2 HalfEdge.position
    simp only [hgg, Option.map_some, Option.toList_some, List.pairwise_pair, subgraphKey, slotKey,
      e1, e2]
    omega
  · refine (pairwise_position_insertionList.filter _).imp_of_mem
      fun {g g'} hg hg' hlt z hz z' hz' => ?_
    have h1 := subgraphKey_mem_block hQ (hfac hg) (z := z) hz
    have h2 := subgraphKey_mem_block hQ (hfac hg') (z := z') hz'
    omega
  · intro z hz z' hz'
    obtain ⟨g, hg, hz'⟩ := List.mem_flatMap.1 hz'
    have h2 := subgraphKey_mem_block hQ (hfac hg) (z := z') hz'
    rcases hz with ⟨i, -, rfl⟩ | ⟨b, -, rfl⟩ <;>
      simp only [subgraphKey, slotKey] at h2 ⊢ <;> omega
  · refine (pairwise_position_insertionList.filter _).imp_of_mem fun {g g'} hg hg' hlt => ?_
    rw [subgraphKey_external (Option.isNone_iff_eq_none.1 (List.mem_filter.1 hg).2),
      subgraphKey_external (Option.isNone_iff_eq_none.1 (List.mem_filter.1 hg').2)]
    omega
  · intro z hz z' hz'
    obtain ⟨g', hg', rfl⟩ := hz'
    rw [subgraphKey_external (Option.isNone_iff_eq_none.1 (List.mem_filter.1 hg').2)]
    rcases hz with (⟨i, -, rfl⟩ | ⟨b, -, rfl⟩) | hz
    · simp only [subgraphKey, slotKey]; omega
    · simp only [subgraphKey, slotKey]; omega
    · obtain ⟨g, hg, hz⟩ := List.mem_flatMap.1 hz
      have h1 := subgraphKey_mem_block hQ (hfac hg) (z := z) hz
      have := position_lt_insertionCount g
      omega

/-- Every item is internal or external. -/
theorem mem_subgraphItems_append (hQ : IsJoining V G τ S Q) (z : GraphSlot V G τ S) :
    z ∈ subgraphItems Q ++ subgraphExternals Q := by
  refine List.mem_append.2 ?_
  rcases z with v | g
  · refine Or.inl (List.mem_flatMap.2 ⟨Sum.inl v, ?_, List.mem_singleton_self _⟩)
    rcases v with v | b <;> simp [subgraphFactorSlots]
  · cases hg : Q g with
    | none =>
      exact Or.inr (List.mem_map.2 ⟨g, List.mem_filter.2 ⟨mem_insertionList g, by simp [hg]⟩, rfl⟩)
    | some g' =>
      obtain ⟨e', hf, -⟩ := hQ g g' hg
      refine Or.inl ?_
      rcases hf with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩
      · exact List.mem_flatMap.2 ⟨Sum.inr g,
          List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.2
            ⟨mem_insertionList g, by simp [isInternalHead, hg, h1]⟩)), List.mem_cons_self⟩
      · exact List.mem_flatMap.2 ⟨Sum.inr g',
          List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.2
            ⟨mem_insertionList g', by simp [isInternalHead, e', h2]⟩)),
          by simp [subgraphBlock, e']⟩

/-- **The items make up the action.** -/
theorem subgraphItems_append_perm (hQ : IsJoining V G τ S Q) :
    (actionSlots V G τ S).Perm (subgraphItems Q ++ subgraphExternals Q) :=
  (List.perm_ext_iff_of_nodup nodup_actionSlots
    (List.Nodup.of_map (subgraphKey Q)
      (List.pairwise_map.2 ((pairwise_subgraphKey hQ).imp ne_of_lt)))).2
    fun z => iff_of_true (mem_actionSlots z) (mem_subgraphItems_append hQ z)

/-- The factor at a place of an internal factor. -/
def subgraphFactor (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)) (x : Fin k → M)
    (y : Fin (boundaryCount G S) → N) : GraphSlot V G τ S →
      Factor n k (boundaryCount G S) S.length
  | Sum.inl (Sum.inl v) =>
      (⟨(V.coeffAt (τ v) (x v)).1, (V.coeffAt (τ v) (x v)).2.compContinuousLinearMap
        ((ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _))⟩, none)
  | Sum.inl (Sum.inr b) =>
      (⟨(boundaryForm ((boundaryPositions G S).get b) (y b)).1,
        (boundaryForm ((boundaryPositions G S).get b) (y b)).2.compContinuousLinearMap
          ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _))⟩,
        some ((boundaryPositions G S).get b))
  | Sum.inr g => (g.edgeForm x y ((Q g).getD g), none)

/-- **The internal factors by their places.** -/
theorem internalFactors_eq_map [IsManifold (𝓡∂ (n + 1)) ∞ M] (x : Fin k → M)
    (y : Fin (boundaryCount G S) → N) :
    internalFactors V G τ S Q x y = (subgraphFactorSlots Q).map (subgraphFactor Q x y) := by
  simp only [internalFactors, subgraphFactorSlots, vertexFactors, List.map_append, List.map_map]
  congr 1
  generalize insertionList V G τ S = L
  induction L with
  | nil => rfl
  | cons g L ih =>
    rcases hg : Q g with _ | g' <;> rcases hf : g.field with i | i <;>
      simp [isInternalHead, subgraphFactor, hg, hf, ih]

end BVBFV
