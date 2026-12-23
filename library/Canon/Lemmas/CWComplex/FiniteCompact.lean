/-
Finite CW complexes are the compact ones.
-/
import Canon.Lemmas.Topology.CWComplex.FiniteSpaces

/-!
# Finite CW complexes and compactness

A CW complex with finitely many cells is compact (`Topology.CWComplex.isCompact_of_finite`).
Conversely a compact CW complex in a Hausdorff space has finitely many cells: the centres of
its cells form a closed discrete set.

## Main results

* `Topology.CWComplex.finite_setOf_centre_mem_closedCell`: a closed cell contains the centres
  of finitely many cells.
* `Topology.CWComplex.finite_of_isCompact`: a compact CW complex is finite.
* `Topology.CWComplex.finite_iff_isCompact`: the two together.
* `Topology.CWComplex.closedCell_eq_singleton_of_isOpen`: a closed cell through an isolated
  point is that point.
-/

open Metric Set

namespace Topology.CWComplex

variable {X : Type*} [TopologicalSpace X] {C : Set X} [CWComplex C]

/-- The centre of a cell: the image of the origin under its characteristic map. -/
noncomputable def centre (c : Σ n, RelCWComplex.cell C n) : X :=
  RelCWComplex.map c.1 c.2 0

/-- The centre of a cell lies in its open cell. -/
theorem centre_mem_openCell (c : Σ n, RelCWComplex.cell C n) :
    centre c ∈ RelCWComplex.openCell c.1 c.2 :=
  RelCWComplex.map_zero_mem_openCell c.1 c.2

/-- Different cells have different centres. -/
theorem centre_injective : Function.Injective (centre (C := C)) := by
  intro c d h
  by_contra hne
  exact (disjoint_left.1 (RelCWComplex.disjoint_openCell_of_ne hne)) (centre_mem_openCell c)
    (h ▸ centre_mem_openCell d)

/-- A closed cell contains the centres of only finitely many cells, by closure finiteness. -/
theorem finite_setOf_centre_mem_closedCell (n : ℕ) (j : RelCWComplex.cell C n) :
    {c : Σ m, RelCWComplex.cell C m | centre c ∈ RelCWComplex.closedCell n j}.Finite := by
  obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell (C := C) n j
  have hfin : (insert (⟨n, j⟩ : Σ m, RelCWComplex.cell C m)
      (⋃ m, (fun i => (⟨m, i⟩ : Σ m, RelCWComplex.cell C m)) '' (I m : Set _) ∩
        {c | c.1 < n})).Finite := by
    refine Finite.insert _ ?_
    have : (⋃ m, (fun i => (⟨m, i⟩ : Σ m, RelCWComplex.cell C m)) '' (I m : Set _) ∩
        {c | c.1 < n}) ⊆ ⋃ m ∈ Finset.range n,
          (fun i => (⟨m, i⟩ : Σ m, RelCWComplex.cell C m)) '' (I m : Set _) := by
      rintro c hc
      obtain ⟨m, ⟨i, hi, rfl⟩, hm⟩ := mem_iUnion.1 hc
      exact mem_iUnion₂.2 ⟨m, Finset.mem_range.2 hm, i, hi, rfl⟩
    exact (Finite.biUnion (Finset.finite_toSet _)
      fun m _ => (Finset.finite_toSet (I m)).image _).subset this
  refine hfin.subset ?_
  intro c hc
  rw [mem_ofPred_eq, ← RelCWComplex.cellFrontier_union_openCell_eq_closedCell] at hc
  rcases hc with hc | hc
  · obtain ⟨m, hm, i, hi, hci⟩ : ∃ m, m < n ∧ ∃ i ∈ I m,
        centre c ∈ RelCWComplex.openCell (C := C) m i := by
      simpa only [mem_iUnion, exists_prop] using hI hc
    have : c = ⟨m, i⟩ := by
      by_contra hne
      exact (disjoint_left.1 (RelCWComplex.disjoint_openCell_of_ne hne))
        (centre_mem_openCell c) hci
    subst this
    exact mem_insert_of_mem _ (mem_iUnion.2 ⟨m, ⟨i, hi, rfl⟩, hm⟩)
  · have : c = ⟨n, j⟩ := by
      by_contra hne
      exact (disjoint_left.1 (RelCWComplex.disjoint_openCell_of_ne hne))
        (centre_mem_openCell c) hc
    exact this ▸ mem_insert _ _

/-- Every set of centres of cells of a CW complex in a Hausdorff space is closed. -/
theorem isClosed_image_centre [T2Space X] (s : Set (Σ n, RelCWComplex.cell C n)) :
    IsClosed (centre '' s) := by
  have hsub : centre '' s ⊆ C := by
    rintro _ ⟨c, -, rfl⟩
    exact RelCWComplex.openCell_subset_complex c.1 c.2 (centre_mem_openCell c)
  rw [CWComplex.closed C _ hsub]
  intro n j
  refine Set.Finite.isClosed ?_
  refine ((finite_setOf_centre_mem_closedCell n j).image centre).subset ?_
  rintro _ ⟨⟨c, -, rfl⟩, hc⟩
  exact ⟨c, hc, rfl⟩

/-- A compact CW complex in a Hausdorff space has finitely many cells. -/
theorem finite_of_isCompact [T2Space X] (hC : IsCompact C) : RelCWComplex.Finite C := by
  refine RelCWComplex.finite_of_finite_cells ?_
  have hsub : range (centre (C := C)) ⊆ C := by
    rintro _ ⟨c, rfl⟩
    exact RelCWComplex.openCell_subset_complex c.1 c.2 (centre_mem_openCell c)
  have hcl : IsClosed (range (centre (C := C))) := by
    rw [← image_univ]
    exact isClosed_image_centre univ
  have hdisc : DiscreteTopology (range (centre (C := C))) := by
    rw [discreteTopology_iff_forall_isClosed]
    intro t
    have ht : IsClosed (Subtype.val '' t : Set X) := by
      have : (Subtype.val '' t : Set X) =
          centre (C := C) '' (centre (C := C) ⁻¹' (Subtype.val '' t)) := by
        rw [image_preimage_eq_inter_range, inter_eq_left.2]
        rintro _ ⟨x, -, rfl⟩
        exact x.2
      rw [this]
      exact isClosed_image_centre _
    have : t = (Subtype.val : range (centre (C := C)) → X) ⁻¹' (Subtype.val '' t) :=
      (preimage_image_eq t Subtype.val_injective).symm
    rw [this]
    exact ht.preimage continuous_subtype_val
  have hfin : (range (centre (C := C))).Finite :=
    (hC.of_isClosed_subset hcl hsub).finite ⟨hdisc⟩
  have := hfin.to_subtype
  exact Finite.of_injective (fun c => (⟨centre c, mem_range_self c⟩ : range (centre (C := C))))
    (fun c d h => centre_injective (congrArg Subtype.val h))

/-- A CW complex in a Hausdorff space is finite exactly when it is compact. -/
theorem finite_iff_isCompact [T2Space X] : RelCWComplex.Finite C ↔ IsCompact C :=
  ⟨fun _ => isCompact_of_finite C, finite_of_isCompact⟩

/-- In a CW complex, a closed cell through a point that is open in the whole space is that point:
closed cells are connected. -/
theorem closedCell_eq_singleton_of_isOpen [T2Space X] {x : X} (hx : IsOpen ({x} : Set X)) (n : ℕ)
    (j : RelCWComplex.cell C n) (hxj : x ∈ RelCWComplex.closedCell n j) :
    RelCWComplex.closedCell n j = {x} := by
  have hconn : IsPreconnected (RelCWComplex.closedCell (C := C) n j) :=
    ((convex_closedBall (0 : Fin n → ℝ) 1).isPreconnected).image _ (RelCWComplex.continuousOn n j)
  have hclopen : IsClopen ({x} : Set X) := ⟨isClosed_singleton, hx⟩
  exact Subset.antisymm (hconn.subset_isClopen hclopen ⟨x, hxj, rfl⟩)
    (singleton_subset_iff.2 hxj)

end Topology.CWComplex
