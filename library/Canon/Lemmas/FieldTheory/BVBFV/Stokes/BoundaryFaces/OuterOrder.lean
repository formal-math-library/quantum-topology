/-
The order of the factors of an outer graph.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.SplitSign

/-!
# The factors of an outer graph in order

In the order of `BVBFV.outerItemKey` each factor of a graph on the outer vertices and numbered
external insertions stands as one block, with the `A`-end of an edge first, and the blocks exhaust
the items.

## Main definitions

* `BVBFV.outerBlock P`: the items of the factor at a place.

## Main results

* `BVBFV.pairwise_outerItemKey`: the blocks stand in order.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {o r : ℕ} {τ' : Fin o → V.Monomial} {R : List (G.variables ι).Point}
  {w : Fin r → ι ⊕ ι}
  {P : Fin r ⊕ HalfEdge V G τ' R → (Fin r ⊕ HalfEdge V G τ' R) ⊕ Fin R.length}

/-- The items of the factor at a place of an outer graph. -/
def outerBlock (P : Fin r ⊕ HalfEdge V G τ' R → (Fin r ⊕ HalfEdge V G τ' R) ⊕ Fin R.length) :
    OuterSlot V G r τ' R → List (OuterSlot V G r τ' R)
  | Sum.inl v => [Sum.inl v]
  | Sum.inr a => Sum.inr a :: ((P a).getLeft?.map Sum.inr).toList

/-- A place of a vertex has a factor. -/
theorem inl_mem_outerFactorSlots (v : Fin o ⊕ Fin (boundaryCount G R)) :
    (Sum.inl v : OuterSlot V G r τ' R) ∈ outerFactorSlots w P := by
  rcases v with i | b <;> simp [outerFactorSlots]

/-- The places of insertions with a factor. -/
theorem inr_mem_outerFactorSlots {a : Fin r ⊕ HalfEdge V G τ' R} :
    Sum.inr a ∈ outerFactorSlots w P ↔ outerHasFactor w P a = true := by
  simp [outerFactorSlots, mem_outerInsertionList]

/-- The ranks in the block of an insertion with a factor. -/
theorem outerRank_eq_of_hasFactor (hP : IsOuterGraph w P) {a : Fin r ⊕ HalfEdge V G τ' R}
    (ha : outerHasFactor w P a) :
    outerRank w P a = o + boundaryCount G R + 2 * outerPlace a ∧
      ∀ a', P a = Sum.inl a' →
        outerRank w P a' = o + boundaryCount G R + (2 * outerPlace a + 1) := by
  refine ⟨?_, fun a' h => ?_⟩
  · rcases hPa : P a with a' | c <;> rcases hf : slotField w a with i | i <;>
      simp_all [outerRank, outerHasFactor]
  · obtain ⟨e', ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩, -⟩ := hP.1 a a' h <;>
      simp_all [outerRank, outerHasFactor]

/-- The keys in the block of an insertion. -/
theorem outerItemKey_mem_block (hP : IsOuterGraph w P) {a : Fin r ⊕ HalfEdge V G τ' R}
    (ha : outerHasFactor w P a) {z : OuterSlot V G r τ' R} (hz : z ∈ outerBlock P (Sum.inr a)) :
    o + boundaryCount G R + 2 * outerPlace a ≤ outerItemKey w P z ∧
      outerItemKey w P z ≤ o + boundaryCount G R + (2 * outerPlace a + 1) := by
  obtain ⟨e1, e2⟩ := outerRank_eq_of_hasFactor hP ha
  simp only [outerBlock, List.mem_cons, Option.mem_toList, Option.map_eq_some_iff,
    Sum.getLeft?_eq_some_iff] at hz
  rcases hz with rfl | ⟨a', h, rfl⟩
  · simp only [outerItemKey, e1]; omega
  · simp only [outerItemKey, e2 a' h]; omega

/-- **The blocks of an outer graph stand in order.** -/
theorem pairwise_outerItemKey (hP : IsOuterGraph w P) :
    ((outerFactorSlots w P).flatMap (outerBlock P)).Pairwise
      fun z z' => outerItemKey w P z < outerItemKey w P z' := by
  have hfac : ∀ {a}, a ∈ ((outerInsertionList V G r R τ').filter (outerHasFactor w P)) →
      outerHasFactor w P a = true := fun h => (List.mem_filter.1 h).2
  simp only [outerFactorSlots, List.flatMap_append, List.flatMap_map, outerBlock, ← List.map_eq_flatMap,
    List.pairwise_append, List.pairwise_map, List.mem_append, List.mem_map, List.pairwise_flatMap]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨fun a ha => ?_, ?_⟩, ?_⟩
  · exact (List.pairwise_lt_finRange o).imp fun h => h
  · exact (List.pairwise_lt_finRange _).imp fun h => Nat.add_lt_add_left h o
  · rintro _ ⟨i, -, rfl⟩ _ ⟨b, -, rfl⟩
    simp only [outerItemKey]
    omega
  · obtain ⟨e1, e2⟩ := outerRank_eq_of_hasFactor hP (hfac ha)
    rcases hPa : P a with a' | c
    · simp only [Sum.getLeft?_inl, Option.map_some, Option.toList_some, List.pairwise_pair,
        outerItemKey, e1, e2 a' hPa]
      omega
    · simp
  · refine (pairwise_outerPlace.filter _).imp_of_mem fun {a a'} ha ha' hlt z hz z' hz' => ?_
    have h1 := outerItemKey_mem_block hP (hfac ha) (z := z) hz
    have h2 := outerItemKey_mem_block hP (hfac ha') (z := z') hz'
    omega
  · intro z hz z' hz'
    obtain ⟨a, ha, hz'⟩ := List.mem_flatMap.1 hz'
    have h2 := outerItemKey_mem_block hP (hfac ha) (z := z') hz'
    rcases hz with ⟨i, -, rfl⟩ | ⟨b, -, rfl⟩ <;> simp only [outerItemKey] at h2 ⊢ <;> omega

end BVBFV
