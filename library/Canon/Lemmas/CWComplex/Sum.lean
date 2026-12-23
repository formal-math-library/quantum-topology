/-
The disjoint union of two CW complexes.
-/
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Data.Finite.Sum

/-!
# The disjoint union of two CW complexes

For two topological spaces `X` and `Y` with CW structures, in Mathlib's form
`Topology.CWComplex (Set.univ : Set X)`, the disjoint union `X ⊕ Y` carries the CW structure
`Topology.CWComplex.sum` whose cells are the cells of `X` and the cells of `Y`, with the
characteristic maps composed with the two inclusions.

* `Topology.CWComplex.sum`: the CW structure of `X ⊕ Y`.
* `Topology.CWComplex.openCell_sum_inl`, `Topology.CWComplex.closedCell_sum_inl`, and the same
  for `inr`: its cells are the images of the cells of `X` and of `Y`.
* `Topology.CWComplex.finite_sum`: it is finite when the CW structures of `X` and `Y` are.
* `Topology.CWComplex.sumCellEquiv`: its cells are the cells of `X` and the cells of `Y`.
-/

open Metric Set

namespace Topology.CWComplex

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- A characteristic map of a cell of `X`, followed by the inclusion of `X` in the disjoint
union `X ⊕ Y`. -/
def inlMap {n : ℕ} (e : PartialEquiv (Fin n → ℝ) X) : PartialEquiv (Fin n → ℝ) (X ⊕ Y) where
  toFun v := Sum.inl (e v)
  invFun := Sum.elim e.symm fun _ => 0
  source := e.source
  target := Sum.inl '' e.target
  map_source' v hv := ⟨e v, e.map_source hv, rfl⟩
  map_target' := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_target hx
  left_inv' v hv := e.left_inv hv
  right_inv' := by
    rintro _ ⟨x, hx, rfl⟩
    exact congrArg Sum.inl (e.right_inv hx)

/-- A characteristic map of a cell of `Y`, followed by the inclusion of `Y` in the disjoint
union `X ⊕ Y`. -/
def inrMap {n : ℕ} (e : PartialEquiv (Fin n → ℝ) Y) : PartialEquiv (Fin n → ℝ) (X ⊕ Y) where
  toFun v := Sum.inr (e v)
  invFun := Sum.elim (fun _ => 0) e.symm
  source := e.source
  target := Sum.inr '' e.target
  map_source' v hv := ⟨e v, e.map_source hv, rfl⟩
  map_target' := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_target hx
  left_inv' v hv := e.left_inv hv
  right_inv' := by
    rintro _ ⟨x, hx, rfl⟩
    exact congrArg Sum.inr (e.right_inv hx)

variable [cwX : CWComplex (Set.univ : Set X)] [cwY : CWComplex (Set.univ : Set Y)]

/-- **The disjoint union of two CW complexes.** The cells of `X ⊕ Y` are the cells of `X` and
the cells of `Y`; the characteristic maps are those of `X` and of `Y`, followed by the two
inclusions. -/
@[reducible] def sum : CWComplex (Set.univ : Set (X ⊕ Y)) where
  cell n := cell (Set.univ : Set X) n ⊕ cell (Set.univ : Set Y) n
  map n := Sum.elim (fun i => inlMap (map (C := (Set.univ : Set X)) n i))
    (fun j => inrMap (map (C := (Set.univ : Set Y)) n j))
  source_eq n i := by
    cases i with
    | inl i => exact source_eq (C := (Set.univ : Set X)) n i
    | inr j => exact source_eq (C := (Set.univ : Set Y)) n j
  continuousOn n i := by
    cases i with
    | inl i => exact continuous_inl.comp_continuousOn (continuousOn (C := (Set.univ : Set X)) n i)
    | inr j => exact continuous_inr.comp_continuousOn (continuousOn (C := (Set.univ : Set Y)) n j)
  continuousOn_symm n i := by
    cases i with
    | inl i =>
      exact IsEmbedding.inl.isInducing.continuousOn_image_iff.2
        (continuousOn_symm (C := (Set.univ : Set X)) n i)
    | inr j =>
      exact IsEmbedding.inr.isInducing.continuousOn_image_iff.2
        (continuousOn_symm (C := (Set.univ : Set Y)) n j)
  pairwiseDisjoint' := by
    rintro ⟨n, i | i⟩ - ⟨m, j | j⟩ - hne
    · have hne' : (⟨n, i⟩ : Σ n, cell (Set.univ : Set X) n) ≠ ⟨m, j⟩ := fun h => hne (by
        cases h
        rfl)
      have hd := RelCWComplex.disjoint_openCell_of_ne hne'
      rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, h⟩
      exact Set.disjoint_left.1 hd ⟨v, hv, rfl⟩ ⟨w, hw, Sum.inl_injective h⟩
    · rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, h⟩
      exact Sum.inr_ne_inl h
    · rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, h⟩
      exact Sum.inl_ne_inr h
    · have hne' : (⟨n, i⟩ : Σ n, cell (Set.univ : Set Y) n) ≠ ⟨m, j⟩ := fun h => hne (by
        cases h
        rfl)
      have hd := RelCWComplex.disjoint_openCell_of_ne hne'
      rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, h⟩
      exact Set.disjoint_left.1 hd ⟨v, hv, rfl⟩ ⟨w, hw, Sum.inr_injective h⟩
  mapsTo' n i := by
    cases i with
    | inl i =>
      obtain ⟨I, hI⟩ := CWComplex.mapsTo (C := (Set.univ : Set X)) n i
      refine ⟨fun m => (I m).map Function.Embedding.inl, fun v hv => ?_⟩
      obtain ⟨m, hm, j, hj, w, hw, h⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hI hv
      simp only [Set.mem_iUnion, exists_prop]
      exact ⟨m, hm, Sum.inl j, Finset.mem_map_of_mem _ hj, w, hw, congrArg Sum.inl h⟩
    | inr i =>
      obtain ⟨I, hI⟩ := CWComplex.mapsTo (C := (Set.univ : Set Y)) n i
      refine ⟨fun m => (I m).map Function.Embedding.inr, fun v hv => ?_⟩
      obtain ⟨m, hm, j, hj, w, hw, h⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hI hv
      simp only [Set.mem_iUnion, exists_prop]
      exact ⟨m, hm, Sum.inr j, Finset.mem_map_of_mem _ hj, w, hw, congrArg Sum.inr h⟩
  closed' A _ hA := by
    refine isClosed_sum_iff.2 ⟨?_, ?_⟩
    · refine CWComplex.closed' (C := (Set.univ : Set X)) _ (Set.subset_univ _) fun n j => ?_
      convert (hA n (Sum.inl j)).preimage continuous_inl using 1
      ext x
      constructor
      · rintro ⟨hx, v, hv, rfl⟩
        exact ⟨hx, v, hv, rfl⟩
      · rintro ⟨hx, v, hv, h⟩
        exact ⟨hx, v, hv, Sum.inl_injective h⟩
    · refine CWComplex.closed' (C := (Set.univ : Set Y)) _ (Set.subset_univ _) fun n j => ?_
      convert (hA n (Sum.inr j)).preimage continuous_inr using 1
      ext x
      constructor
      · rintro ⟨hx, v, hv, rfl⟩
        exact ⟨hx, v, hv, rfl⟩
      · rintro ⟨hx, v, hv, h⟩
        exact ⟨hx, v, hv, Sum.inr_injective h⟩
  union' := by
    refine Set.eq_univ_of_forall fun z => ?_
    cases z with
    | inl x =>
      have hx : x ∈ ⋃ (n : ℕ) (j : cell (Set.univ : Set X) n), closedCell n j := by
        rw [CWComplex.union]
        trivial
      obtain ⟨n, j, v, hv, rfl⟩ := by simpa only [Set.mem_iUnion] using hx
      simp only [Set.mem_iUnion]
      exact ⟨n, Sum.inl j, v, hv, rfl⟩
    | inr y =>
      have hy : y ∈ ⋃ (n : ℕ) (j : cell (Set.univ : Set Y) n), closedCell n j := by
        rw [CWComplex.union]
        trivial
      obtain ⟨n, j, v, hv, rfl⟩ := by simpa only [Set.mem_iUnion] using hy
      simp only [Set.mem_iUnion]
      exact ⟨n, Sum.inr j, v, hv, rfl⟩

attribute [local instance] sum

/-- The characteristic map of a cell of `X` in the disjoint union `X ⊕ Y` is the characteristic
map in `X` followed by the inclusion. -/
theorem map_sum_inl (n : ℕ) (i : cell (Set.univ : Set X) n) (v : Fin n → ℝ) :
    map (C := (Set.univ : Set (X ⊕ Y))) n (Sum.inl i) v =
      Sum.inl (map (C := (Set.univ : Set X)) n i v) :=
  rfl

/-- The characteristic map of a cell of `Y` in the disjoint union `X ⊕ Y` is the characteristic
map in `Y` followed by the inclusion. -/
theorem map_sum_inr (n : ℕ) (j : cell (Set.univ : Set Y) n) (v : Fin n → ℝ) :
    map (C := (Set.univ : Set (X ⊕ Y))) n (Sum.inr j) v =
      Sum.inr (map (C := (Set.univ : Set Y)) n j v) :=
  rfl

/-- An open cell of `X` in the disjoint union `X ⊕ Y` is the image of the open cell of `X`. -/
theorem openCell_sum_inl (n : ℕ) (i : cell (Set.univ : Set X) n) :
    openCell (C := (Set.univ : Set (X ⊕ Y))) n (Sum.inl i) =
      Sum.inl '' openCell (C := (Set.univ : Set X)) n i :=
  (Set.image_image Sum.inl _ _).symm

/-- An open cell of `Y` in the disjoint union `X ⊕ Y` is the image of the open cell of `Y`. -/
theorem openCell_sum_inr (n : ℕ) (j : cell (Set.univ : Set Y) n) :
    openCell (C := (Set.univ : Set (X ⊕ Y))) n (Sum.inr j) =
      Sum.inr '' openCell (C := (Set.univ : Set Y)) n j :=
  (Set.image_image Sum.inr _ _).symm

/-- A closed cell of `X` in the disjoint union `X ⊕ Y` is the image of the closed cell of
`X`. -/
theorem closedCell_sum_inl (n : ℕ) (i : cell (Set.univ : Set X) n) :
    closedCell (C := (Set.univ : Set (X ⊕ Y))) n (Sum.inl i) =
      Sum.inl '' closedCell (C := (Set.univ : Set X)) n i :=
  (Set.image_image Sum.inl _ _).symm

/-- A closed cell of `Y` in the disjoint union `X ⊕ Y` is the image of the closed cell of
`Y`. -/
theorem closedCell_sum_inr (n : ℕ) (j : cell (Set.univ : Set Y) n) :
    closedCell (C := (Set.univ : Set (X ⊕ Y))) n (Sum.inr j) =
      Sum.inr '' closedCell (C := (Set.univ : Set Y)) n j :=
  (Set.image_image Sum.inr _ _).symm

/-- The cells of the disjoint union `X ⊕ Y` are the cells of `X` and the cells of `Y`. -/
def sumCellEquiv :
    ((Σ n, cell (Set.univ : Set X) n) ⊕ (Σ n, cell (Set.univ : Set Y) n)) ≃
      Σ n, cell (Set.univ : Set (X ⊕ Y)) n :=
  (Equiv.sigmaSumDistrib _ _).symm

/-- The cell of the disjoint union given by a cell of `X`. -/
theorem sumCellEquiv_inl (c : Σ n, cell (Set.univ : Set X) n) :
    sumCellEquiv (Y := Y) (Sum.inl c) = ⟨c.1, Sum.inl c.2⟩ :=
  rfl

/-- The cell of the disjoint union given by a cell of `Y`. -/
theorem sumCellEquiv_inr (c : Σ n, cell (Set.univ : Set Y) n) :
    sumCellEquiv (X := X) (Sum.inr c) = ⟨c.1, Sum.inr c.2⟩ :=
  rfl

/-- The disjoint union of two finite CW complexes is a finite CW complex. -/
theorem finite_sum [Finite (Set.univ : Set X)] [Finite (Set.univ : Set Y)] :
    Finite (Set.univ : Set (X ⊕ Y)) := by
  have h1 : _root_.Finite (Σ n, cell (Set.univ : Set X) n) := RelCWComplex.finite_cells_of_finite
  have h2 : _root_.Finite (Σ n, cell (Set.univ : Set Y) n) := RelCWComplex.finite_cells_of_finite
  exact RelCWComplex.finite_of_finite_cells (_root_.Finite.of_equiv _ sumCellEquiv)

end Topology.CWComplex
