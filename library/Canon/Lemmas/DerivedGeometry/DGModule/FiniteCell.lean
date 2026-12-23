import Canon.Lemmas.DerivedGeometry.DGModule.Cells
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.EquivFin

/-!
# Subcomplexes of cells of a semifree module

A set of generators is closed when it contains, with each generator, those occurring in its
differential.  It then spans a semifree submodule.  Closed finite sets of generators are directed
and every finite set lies in one, so a semifree module is the directed union of its finite cell
submodules; and up to renumbering these are indexed by a small set of data.

## Main definitions and results

* `DerivedGeometry.SemifreeModule.IsCellClosed`: closed sets of generators.
* `DerivedGeometry.SemifreeModule.cellSub`: the submodule they span, with `cellIncl`, `cellMap`.
* `DerivedGeometry.SemifreeModule.exists_finset_isCellClosed`: finite closures.
* `DerivedGeometry.SemifreeModule.exists_mem_range_cellIncl`: elements lie in finite submodules.
* `DerivedGeometry.SemifreeModule.FiniteCellData`: the small set of data.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry.SemifreeModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} (M : SemifreeModule A)

/-- A set of generators is closed when the differentials of its members are supported on it. -/
def IsCellClosed (S : Set M.basis) : Prop :=
  ∀ ⦃i j⦄, i ∈ S → M.differential i j ≠ 0 → j ∈ S

variable {M}

theorem IsCellClosed.union {S T : Set M.basis} (hS : M.IsCellClosed S) (hT : M.IsCellClosed T) :
    M.IsCellClosed (S ∪ T) := fun _ _ hi h => hi.imp (fun hi => hS hi h) fun hi => hT hi h

/-- The differential of a generator of a closed set, read on the set. -/
theorem IsCellClosed.mapDomain_subtypeDomain {S : Set M.basis} (hS : M.IsCellClosed S) (i : S) :
    Finsupp.mapDomain Subtype.val ((M.differential i.1).subtypeDomain (· ∈ S)) =
      M.differential i.1 := by
  classical
  refine Finsupp.ext fun j => ?_
  by_cases hj : j ∈ S
  · exact Finsupp.mapDomain_apply Subtype.val_injective
      ((M.differential i.1).subtypeDomain (· ∈ S)) ⟨j, hj⟩
  · rw [Finsupp.mapDomain_of_notMem_range]
    · exact (not_not.1 fun h => hj (hS i.2 h)).symm
    · rintro ⟨a, rfl⟩
      exact hj a.2

/-- The submodule spanned by a closed set of generators. -/
@[reducible] noncomputable def cellSub (M : SemifreeModule A) (S : Set M.basis) (hS : M.IsCellClosed S) :
    SemifreeModule A where
  basis := S
  degree i := M.degree i.1
  rank i := M.rank i.1
  differential i := (M.differential i.1).subtypeDomain (· ∈ S)
  differential_mem i j := M.differential_mem i.1 j.1
  rank_lt i j h := M.rank_lt i.1 j.1 h
  differential_sq i := by
    refine Finsupp.mapDomain_injective Subtype.val_injective ?_
    rw [← extendD_mapDomain Subtype.val _ M.differential
      (fun j => (hS.mapDomain_subtypeDomain j).symm), hS.mapDomain_subtypeDomain,
      M.differential_sq, Finsupp.mapDomain_zero]

variable {S T : Set M.basis}

/-- The generator of the whole module under a generator of a submodule. -/
abbrev cellVal (hS : M.IsCellClosed S) : (M.cellSub S hS).basis → M.basis := fun i => i.1

theorem differential_cellVal (hS : M.IsCellClosed S) (i : (M.cellSub S hS).basis) :
    M.differential (cellVal hS i) =
      Finsupp.mapDomain (cellVal hS) ((M.cellSub S hS).differential i) :=
  (hS.mapDomain_subtypeDomain i).symm

/-- The inclusion of the submodule spanned by a closed set of generators. -/
noncomputable def cellIncl (hS : M.IsCellClosed S) :
    (M.cellSub S hS).toDGModule ⟶ M.toDGModule :=
  mapBasis (M := M.cellSub S hS) (cellVal hS) (fun _ => rfl) (differential_cellVal hS)

theorem cellIncl_apply (hS : M.IsCellClosed S) (x : (M.cellSub S hS).basis →₀ A.carrier) :
    (cellIncl hS).toLinearMap x = Finsupp.mapDomain (cellVal hS) x :=
  mapBasis_apply _ _ _ x

theorem cellIncl_injective (hS : M.IsCellClosed S) :
    Function.Injective (cellIncl hS).toLinearMap := fun x y h =>
  Finsupp.mapDomain_injective (f := cellVal hS) Subtype.val_injective
    ((cellIncl_apply hS x).symm.trans (h.trans (cellIncl_apply hS y)))

theorem inclusion_differential (hS : M.IsCellClosed S) (hT : M.IsCellClosed T) (h : S ⊆ T)
    (i : S) : (M.cellSub T hT).differential (Set.inclusion h i) =
      Finsupp.mapDomain (Set.inclusion h) ((M.cellSub S hS).differential i) := by
  refine Finsupp.mapDomain_injective Subtype.val_injective ?_
  exact (hT.mapDomain_subtypeDomain _).trans ((hS.mapDomain_subtypeDomain i).symm.trans
    (Finsupp.mapDomain_comp (v := (M.cellSub S hS).differential i) (f := Set.inclusion h)
      (g := Subtype.val)))

/-- The generator under a larger closed set of a generator of a submodule. -/
abbrev cellInclusion (hS : M.IsCellClosed S) (hT : M.IsCellClosed T) (h : S ⊆ T) :
    (M.cellSub S hS).basis → (M.cellSub T hT).basis := Set.inclusion h

/-- The inclusion between the submodules spanned by nested closed sets. -/
noncomputable def cellMap (hS : M.IsCellClosed S) (hT : M.IsCellClosed T) (h : S ⊆ T) :
    (M.cellSub S hS).toDGModule ⟶ (M.cellSub T hT).toDGModule :=
  mapBasis (M := M.cellSub S hS) (M' := M.cellSub T hT) (cellInclusion hS hT h)
    (fun _ => rfl) (inclusion_differential hS hT h)

theorem cellMap_cellIncl (hS : M.IsCellClosed S) (hT : M.IsCellClosed T) (h : S ⊆ T) :
    cellMap hS hT h ≫ cellIncl hT = cellIncl hS := by
  refine (M.cellSub S hS).hom_ext fun i => ?_
  rw [DGModule.comp_apply, cellMap, mapBasis_gen, cellIncl, mapBasis_gen, cellIncl, mapBasis_gen]

theorem cellMap_comp {U : Set M.basis} (hS : M.IsCellClosed S) (hT : M.IsCellClosed T)
    (hU : M.IsCellClosed U) (h : S ⊆ T) (h' : T ⊆ U) :
    cellMap hS hT h ≫ cellMap hT hU h' = cellMap hS hU (h.trans h') := by
  refine (M.cellSub S hS).hom_ext fun i => ?_
  simp only [DGModule.comp_apply, cellMap, mapBasis_gen]

theorem cellMap_self (hS : M.IsCellClosed S) (h : S ⊆ S) : cellMap hS hS h = 𝟙 _ := by
  refine (M.cellSub S hS).hom_ext fun i => ?_
  rw [cellMap, mapBasis_gen]
  rfl

variable (M)

/-- Every finite set of generators lies in a finite closed one. -/
theorem exists_finset_isCellClosed (s : Finset M.basis) :
    ∃ t : Finset M.basis, s ⊆ t ∧ M.IsCellClosed t := by
  classical
  suffices H : ∀ (r : ℕ) (s : Finset M.basis), (∀ i ∈ s, M.rank i < r) →
      ∃ t : Finset M.basis, s ⊆ t ∧ M.IsCellClosed t from
    H (s.sup M.rank + 1) s fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := M.rank) hi)
  intro r
  induction r with
  | zero =>
    intro s hs
    exact ⟨s, Finset.Subset.refl s, fun i j hi _ => absurd (hs i hi) (Nat.not_lt_zero _)⟩
  | succ r ih =>
    intro s hs
    obtain ⟨t, hst, ht⟩ := ih (s.biUnion fun i => (M.differential i).support) fun j hj => by
      obtain ⟨i, hi, hij⟩ := Finset.mem_biUnion.1 hj
      exact lt_of_lt_of_le (M.rank_lt i j (Finsupp.mem_support_iff.1 hij))
        (Nat.le_of_lt_succ (hs i hi))
    refine ⟨s ∪ t, Finset.subset_union_left, fun i j hi h => ?_⟩
    rcases Finset.mem_union.1 hi with hi | hi
    · exact Finset.mem_union_right _
        (hst (Finset.mem_biUnion.2 ⟨i, hi, Finsupp.mem_support_iff.2 h⟩))
    · exact Finset.mem_union_right _ (ht hi h)

/-- An element of a semifree module is the image of one of a submodule spanned by finitely many
generators, homogeneous of the same degree if it is so and a cycle if it is one. -/
theorem exists_mem_range_cellIncl (x : M.basis →₀ A.carrier) :
    ∃ (t : Finset M.basis) (ht : M.IsCellClosed t) (y : (t : Set M.basis) →₀ A.carrier),
      (cellIncl ht).toLinearMap y = x ∧
        (∀ n, x ∈ M.degSubgroup n → y ∈ (M.cellSub t ht).degSubgroup n) ∧
        (M.toDGModule.d x = 0 → (M.cellSub t ht).toDGModule.d y = 0) := by
  classical
  obtain ⟨t, hst, ht⟩ := M.exists_finset_isCellClosed x.support
  have hy : Finsupp.mapDomain Subtype.val (x.subtypeDomain (· ∈ (t : Set M.basis))) = x := by
    refine Finsupp.ext fun j => ?_
    by_cases hj : j ∈ t
    · exact Finsupp.mapDomain_apply Subtype.val_injective _
        (⟨j, hj⟩ : (t : Set M.basis))
    · rw [Finsupp.mapDomain_of_notMem_range]
      · exact (not_not.1 fun h => hj (hst (Finsupp.mem_support_iff.2 h))).symm
      · rintro ⟨a, rfl⟩
        exact hj a.2
  refine ⟨t, ht, _, (cellIncl_apply ht _).trans hy, fun n hn i => hn i.1, fun hd => ?_⟩
  refine cellIncl_injective ht (((cellIncl ht).map_d _).trans ?_)
  exact (congrArg M.toDGModule.d ((cellIncl_apply ht _).trans hy)).trans
    (hd.trans (map_zero _).symm)

/-- The data of a semifree module on finitely many numbered generators. -/
structure FiniteCellData (A : DGAlgCat.{u} k) where
  /-- The number of generators. -/
  card : ℕ
  /-- Their degrees. -/
  degree : ULift.{u} (Fin card) → ℤ
  /-- Their ranks. -/
  rank : ULift.{u} (Fin card) → ℕ
  /-- Their differentials. -/
  differential : ULift.{u} (Fin card) → (ULift.{u} (Fin card) →₀ A.carrier)
  /-- The differential has degree `-1`. -/
  differential_mem : ∀ i j, differential i j ∈ A.deg (degree i - 1 - degree j)
  /-- The differential lowers ranks. -/
  rank_lt : ∀ i j, differential i j ≠ 0 → rank j < rank i
  /-- The differential has square zero. -/
  differential_sq : ∀ i, extendD A differential (differential i) = 0

/-- The module of the data. -/
@[reducible] noncomputable def FiniteCellData.module (D : FiniteCellData A) : SemifreeModule A where
  basis := ULift.{u} (Fin D.card)
  degree := D.degree
  rank := D.rank
  differential := D.differential
  differential_mem := D.differential_mem
  rank_lt := D.rank_lt
  differential_sq := D.differential_sq

/-- The data of a semifree module with a numbering of its generators. -/
@[reducible] noncomputable def FiniteCellData.ofEquiv {n : ℕ} (e : ULift.{u} (Fin n) ≃ M.basis) :
    FiniteCellData A where
  card := n
  degree i := M.degree (e i)
  rank i := M.rank (e i)
  differential i := Finsupp.mapDomain e.symm (M.differential (e i))
  differential_mem i j := by
    rw [← e.symm_apply_apply j, Finsupp.mapDomain_apply e.symm.injective, e.symm_apply_apply]
    exact M.differential_mem (e i) (e j)
  rank_lt i j h := by
    rw [← e.symm_apply_apply j, Finsupp.mapDomain_apply e.symm.injective] at h
    exact M.rank_lt (e i) (e j) h
  differential_sq i := by
    rw [extendD_mapDomain e.symm M.differential _ (fun a => by rw [e.apply_symm_apply]),
      M.differential_sq, Finsupp.mapDomain_zero]

/-- A module with a numbering of its generators is isomorphic to that of its data. -/
noncomputable def FiniteCellData.iso {n : ℕ} (e : ULift.{u} (Fin n) ≃ M.basis) :
    (FiniteCellData.ofEquiv M e).module.toDGModule ≅ M.toDGModule where
  hom := mapBasis (M := (FiniteCellData.ofEquiv M e).module) e (fun _ => rfl) fun i => by
    show M.differential (e i) = Finsupp.mapDomain e
      (Finsupp.mapDomain e.symm (M.differential (e i)))
    refine Eq.trans ?_ (Finsupp.mapDomain_comp (f := e.symm) (g := e))
    rw [e.self_comp_symm, Finsupp.mapDomain_id]
  inv := mapBasis (M' := (FiniteCellData.ofEquiv M e).module) e.symm
    (fun i => congrArg M.degree (e.apply_symm_apply i)) fun i => by
      show Finsupp.mapDomain e.symm (M.differential (e (e.symm i))) = _
      rw [e.apply_symm_apply]
  hom_inv_id := SemifreeModule.hom_ext _ fun i => by
    rw [DGModule.comp_apply, mapBasis_gen, mapBasis_gen]
    show ((FiniteCellData.ofEquiv M e).module.gen (e.symm (e i))).val = _
    rw [e.symm_apply_apply]
    rfl
  inv_hom_id := SemifreeModule.hom_ext _ fun i => by
    rw [DGModule.comp_apply, mapBasis_gen, mapBasis_gen]
    show (M.gen (e (e.symm i))).val = _
    rw [e.apply_symm_apply]
    rfl

end DerivedGeometry.SemifreeModule
