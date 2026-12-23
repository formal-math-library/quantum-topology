import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# Finite subcomplexes

A finite set of cells of a CW complex is closed when the frontier of each of its cells lies in
the union of the open cells of the set.  The unions of such sets are the finite subcomplexes:
they are compact, they are closed under intersection, and every compact subset of the complex
lies in one of them.

## Main definitions

* `CobordismLow.cellUnion I`: the union of the open cells in a finite set `I` of cells.
* `CobordismLow.IsClosedCells I`: the frontier of each cell of `I` lies in that union.

## Main results

* `CobordismLow.IsClosedCells.inter`, `CobordismLow.cellUnion_inter`: intersections.
* `CobordismLow.exists_isClosedCells_of_isCompact`: a compact set lies in a finite subcomplex.
-/

open Set Metric Topology Topology.RelCWComplex

namespace CobordismLow

variable {X : Type*} [TopologicalSpace X] {C : Set X} [CWComplex C]

/-- The union of the open cells in a finite set of cells of a CW complex. -/
def cellUnion (I : Finset (Σ n, cell C n)) : Set X :=
  ⋃ e ∈ I, openCell e.1 e.2

/-- A finite set of cells is closed when the frontier of each of its cells lies in the union of
the open cells of the set. -/
def IsClosedCells (I : Finset (Σ n, cell C n)) : Prop :=
  ∀ e ∈ I, cellFrontier e.1 e.2 ⊆ cellUnion I

variable {I J : Finset (Σ n, cell C n)}

/-- A point of the union lies in the open cell of one of the cells. -/
theorem mem_cellUnion {x : X} : x ∈ cellUnion I ↔ ∃ e ∈ I, x ∈ openCell e.1 e.2 := by
  simp [cellUnion]

/-- An open cell that meets the union of the open cells of a finite set belongs to the set. -/
theorem mem_of_mem_openCell_of_mem_cellUnion {e : Σ n, cell C n} {x : X}
    (he : x ∈ openCell e.1 e.2) (hx : x ∈ cellUnion I) : e ∈ I := by
  obtain ⟨f, hf, hxf⟩ := mem_cellUnion.1 hx
  by_contra hne
  have : (⟨e.1, e.2⟩ : Σ n, cell C n) ≠ ⟨f.1, f.2⟩ := fun h => hne
      (by cases e; cases f; exact h ▸ hf)
  exact (disjoint_openCell_of_ne this).le_bot ⟨he, hxf⟩

/-- The union of the common cells is the intersection of the unions. -/
theorem cellUnion_inter [DecidableEq (Σ n, cell C n)] (I J : Finset (Σ n, cell C n)) :
    cellUnion (I ∩ J) = cellUnion I ∩ cellUnion J := by
  ext x
  refine ⟨fun hx => ?_, fun ⟨hI, hJ⟩ => ?_⟩
  · obtain ⟨e, he, hxe⟩ := mem_cellUnion.1 hx
    rw [Finset.mem_inter] at he
    exact ⟨mem_cellUnion.2 ⟨e, he.1, hxe⟩, mem_cellUnion.2 ⟨e, he.2, hxe⟩⟩
  · obtain ⟨e, he, hxe⟩ := mem_cellUnion.1 hI
    exact mem_cellUnion.2
      ⟨e, Finset.mem_inter.2 ⟨he, mem_of_mem_openCell_of_mem_cellUnion hxe hJ⟩, hxe⟩

/-- The union of the cells of a smaller set is smaller. -/
theorem cellUnion_mono (h : I ⊆ J) : cellUnion I ⊆ cellUnion J :=
  biUnion_subset_biUnion_left fun _ he => h he

/-- The union of two sets of cells. -/
theorem cellUnion_union [DecidableEq (Σ n, cell C n)] (I J : Finset (Σ n, cell C n)) :
    cellUnion (I ∪ J) = cellUnion I ∪ cellUnion J := by
  ext x
  simp only [mem_union, mem_cellUnion, Finset.mem_union]
  constructor
  · rintro ⟨e, he | he, hx⟩
    exacts [Or.inl ⟨e, he, hx⟩, Or.inr ⟨e, he, hx⟩]
  · rintro (⟨e, he, hx⟩ | ⟨e, he, hx⟩)
    exacts [⟨e, Or.inl he, hx⟩, ⟨e, Or.inr he, hx⟩]

/-- Closed sets of cells are closed under intersection. -/
theorem IsClosedCells.inter [DecidableEq (Σ n, cell C n)] (hI : IsClosedCells I)
    (hJ : IsClosedCells J) : IsClosedCells (I ∩ J) := fun e he => by
  rw [cellUnion_inter]
  rw [Finset.mem_inter] at he
  exact subset_inter (hI e he.1) (hJ e he.2)

/-- The union of a closed set of cells is the union of its closed cells. -/
theorem IsClosedCells.cellUnion_eq (hI : IsClosedCells I) :
    cellUnion I = ⋃ e ∈ I, closedCell e.1 e.2 := by
  refine Subset.antisymm (iUnion₂_mono fun e _ => openCell_subset_closedCell _ _)
    (iUnion₂_subset fun e he => ?_)
  rw [← cellFrontier_union_openCell_eq_closedCell]
  exact union_subset (hI e he) fun x hx => mem_cellUnion.2 ⟨e, he, hx⟩

/-- A finite subcomplex is compact. -/
theorem IsClosedCells.isCompact (hI : IsClosedCells I) : IsCompact (cellUnion I) := by
  rw [hI.cellUnion_eq]
  exact I.finite_toSet.isCompact_biUnion fun _ _ => isCompact_closedCell

/-- Every closed cell lies in a finite subcomplex with cells of no larger dimension. -/
theorem exists_isClosedCells_closedCell (n : ℕ) (i : cell C n) :
    ∃ I : Finset (Σ n, cell C n), IsClosedCells I ∧ closedCell n i ⊆ cellUnion I := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨F, hF⟩ := CWComplex.cellFrontier_subset_finite_openCell n i
    choose K hK hK' using fun m (hm : m < n) (j : cell C m) => ih m hm j
    let S : Finset (Σ n, cell C n) := insert ⟨n, i⟩ ((Finset.range n).attach.biUnion fun m =>
      (F m.1).biUnion fun j => K m.1 (Finset.mem_range.1 m.2) j)
    have hsub : ∀ m (hm : m < n) (j : cell C m), j ∈ F m → K m hm j ⊆ S := fun m hm j hj e he => by
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2
        ⟨⟨m, Finset.mem_range.2 hm⟩, Finset.mem_attach _ _, ?_⟩)
      exact Finset.mem_biUnion.2 ⟨j, hj, he⟩
    have hfront : cellFrontier n i ⊆ cellUnion S := fun x hx => by
      have := hF hx
      simp only [mem_iUnion] at this
      obtain ⟨m, hm, j, hj, hxj⟩ := this
      exact cellUnion_mono (hsub m hm j hj) (hK' m hm j (openCell_subset_closedCell _ _ hxj))
    refine ⟨S, fun e he => ?_, ?_⟩
    · rcases Finset.mem_insert.1 he with rfl | he
      · exact hfront
      · obtain ⟨m, -, he⟩ := Finset.mem_biUnion.1 he
        obtain ⟨j, hj, he⟩ := Finset.mem_biUnion.1 he
        exact (hK m.1 _ j e he).trans (cellUnion_mono (hsub m.1 _ j hj))
    · rw [← cellFrontier_union_openCell_eq_closedCell]
      exact union_subset hfront fun x hx =>
        mem_cellUnion.2 ⟨⟨n, i⟩, Finset.mem_insert_self _ _, hx⟩

/-- Every finite set of cells lies in a closed one. -/
theorem exists_isClosedCells_superset (S : Finset (Σ n, cell C n)) :
    ∃ I : Finset (Σ n, cell C n), IsClosedCells I ∧ cellUnion S ⊆ cellUnion I := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨∅, fun e he => absurd he (Finset.notMem_empty e), subset_rfl⟩
  | @insert e S _ ih =>
    obtain ⟨I, hI, hSI⟩ := ih
    obtain ⟨J, hJ, heJ⟩ := exists_isClosedCells_closedCell e.1 e.2
    refine ⟨J ∪ I, fun f hf => ?_, fun x hx => ?_⟩
    · rw [cellUnion_union]
      rcases Finset.mem_union.1 hf with hf | hf
      exacts [(hJ f hf).trans subset_union_left, (hI f hf).trans subset_union_right]
    · rw [cellUnion_union]
      obtain ⟨f, hf, hxf⟩ := mem_cellUnion.1 hx
      rcases Finset.mem_insert.1 hf with rfl | hf
      exacts [Or.inl (heJ (openCell_subset_closedCell _ _ hxf)),
        Or.inr (hSI (mem_cellUnion.2 ⟨f, hf, hxf⟩))]

/-- Every compact subset of a CW complex lies in a finite subcomplex. -/
theorem exists_isClosedCells_of_isCompact [T2Space X] {K : Set X} (hK : IsCompact K)
    (hKC : K ⊆ C) : ∃ I : Finset (Σ n, cell C n), IsClosedCells I ∧ K ⊆ cellUnion I := by
  classical
  let M : Set (Σ n, cell C n) := {e | (K ∩ openCell e.1 e.2).Nonempty}
  choose pt hpt using fun e : M => e.2
  have hinj : Function.Injective pt := fun e f h => by
    by_contra hne
    exact (disjoint_openCell_of_ne (C := C) (n := e.1.1) (i := e.1.2) (m := f.1.1) (j := f.1.2)
      fun h' => hne (Subtype.ext (by
        rcases e with ⟨⟨a, b⟩, _⟩; rcases f with ⟨⟨c, d⟩, _⟩; exact h'))).le_bot
      ⟨(hpt e).2, h ▸ (hpt f).2⟩
  have hclosed : ∀ A ⊆ range pt, IsClosed A := fun A hA => by
    have hAC : A ⊆ C := fun x hx => by
      obtain ⟨e, rfl⟩ := hA hx
      exact hKC (hpt e).1
    rw [CWComplex.closed C A hAC]
    intro n j
    obtain ⟨J, hJ, hjJ⟩ := exists_isClosedCells_closedCell n j
    refine (Set.Finite.subset (((J.finite_toSet.preimage
      Subtype.val_injective.injOn).image pt)) ?_).isClosed
    rintro x ⟨hxA, hxj⟩
    obtain ⟨e, rfl⟩ := hA hxA
    exact ⟨e, mem_of_mem_openCell_of_mem_cellUnion (hpt e).2 (hjJ hxj), rfl⟩
  have hfin : (range pt).Finite := by
    have hd : DiscreteTopology (range pt) := by
      refine discreteTopology_iff_forall_isClosed.2 fun A => ?_
      refine isClosed_induced_iff.2 ⟨Subtype.val '' A, hclosed _
          (image_subset_range Subtype.val A |>.trans
        (by rw [Subtype.range_coe])), preimage_image_eq _ Subtype.val_injective⟩
    exact ((hK.of_isClosed_subset (hclosed _ subset_rfl)
      (range_subset_iff.2 fun e => (hpt e).1)).finite ⟨hd⟩)
  have hM : M.Finite := @Set.toFinite _ M (Set.finite_range_iff hinj |>.1 hfin)
  obtain ⟨I, hI, hMI⟩ := exists_isClosedCells_superset hM.toFinset
  refine ⟨I, hI, fun x hx => hMI ?_⟩
  have hxC := hKC hx
  rw [← CWComplex.iUnion_openCell_eq_complex (C := C)] at hxC
  simp only [mem_iUnion] at hxC
  obtain ⟨n, j, hxj⟩ := hxC
  exact mem_cellUnion.2 ⟨⟨n, j⟩, hM.mem_toFinset.2 ⟨x, hx, hxj⟩, hxj⟩

end CobordismLow
