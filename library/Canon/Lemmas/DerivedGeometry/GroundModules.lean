import Canon.DerivedGeometry.DG.Coherent
import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.Lemmas.DerivedGeometry.SingularSupport.Thick

/-!
# Modules with zero differential over the ground ring

The zero module is coherent with empty singular support; the ground ring is coherent and has
nonempty singular support; a module with countably many generators of degree zero is not
coherent.

## Main definitions

* `DerivedGeometry.GroundModules.freeModule k ι`: the free module on generators `ι` of degree
  zero, and `DerivedGeometry.GroundModules.freeTuple k ι`: the tuple that it is.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry.GroundModules

variable (k : Type u) [CommRing k]

/-- The ground ring, as a semifree algebra. -/
noncomputable abbrev ground : {R : CommDGAlgCat.{u} k // IsSemifree R} :=
  ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩

instance : Fact (IsSemifree (groundAlgebra k)) :=
  ⟨isSemifree_groundAlgebra k⟩

/-- The free module on generators of degree zero. -/
noncomputable def freeModule (ι : Type u) : SemifreeModule (groundAlgebra k).obj where
  basis := ι
  degree _ := 0
  rank _ := 0
  differential _ := 0
  differential_mem _ _ := zero_mem _
  rank_lt _ j h := absurd (Finsupp.zero_apply (α := ι) (a := j)) h
  differential_sq _ := map_zero _

/-- The tuple that consists of the free module alone. -/
noncomputable abbrev freeTuple (ι : Type u) : SemifreeTuple k :=
  ⟨ground k, InfinityCat.FinPtd.of 1, fun _ => freeModule k ι⟩

/-- The differential of a free module vanishes. -/
theorem d_eq_zero (ι : Type u) (x : (freeModule k ι).toDGModule.carrier) :
    (freeModule k ι).toDGModule.d x = 0 := by
  have h : SemifreeModule.extendD (groundAlgebra k).obj (freeModule k ι).differential = 0 :=
    Finsupp.addHom_ext fun i c => by
      rw [SemifreeModule.extendD_single]
      show Finsupp.single i (0 : (groundAlgebra k).obj.carrier) + _ • (0 : _ →₀ _) = 0
      rw [Finsupp.single_zero, smul_zero, add_zero]
  exact DFunLike.congr_fun h x

/-- All elements are of degree zero. -/
theorem eq_zero_of_mem_deg {ι : Type u} {n : ℤ} (hn : n ≠ 0)
    {x : (freeModule k ι).toDGModule.carrier} (hx : x ∈ (freeModule k ι).toDGModule.deg n) :
    x = 0 :=
  Finsupp.ext fun i => eq_zero_of_mem_groundDeg k (show n - 0 ≠ 0 by rwa [sub_zero]) (hx i)

/-- The zero module is coherent. -/
theorem isCoherent_zero : (freeModule k PEmpty.{u + 1}).toDGModule.IsCoherent := by
  have : Subsingleton (freeModule k PEmpty.{u + 1}).toDGModule.carrier :=
    inferInstanceAs (Subsingleton (PEmpty.{u + 1} →₀ k))
  exact ⟨⟨0, 0, fun n _ x _ => (Subsingleton.elim x 0).symm ▸ zero_mem _⟩,
    fun n => ⟨∅, by simp, fun x _ => (Subsingleton.elim x 0).symm ▸ zero_mem _⟩⟩

/-- The zero module has empty singular support. -/
theorem singularSupport_zero : DG.singularSupport (freeModule k PEmpty.{u + 1}) = ∅ := by
  have : Subsingleton (freeModule k PEmpty.{u + 1}).toDGModule.carrier :=
    inferInstanceAs (Subsingleton (PEmpty.{u + 1} →₀ k))
  have h : ∀ n, Subsingleton (DGModule.homHomology (freeModule k PEmpty.{u + 1}).toDGModule
      (freeModule k PEmpty.{u + 1}).toDGModule n) := fun n =>
    ⟨fun a b => by
      induction a using QuotientAddGroup.induction_on with
      | H f =>
        induction b using QuotientAddGroup.induction_on with
        | H g => exact congrArg _ (Subtype.ext (AddMonoidHom.ext fun x => Subsingleton.elim _ _))⟩
  have : Subsingleton (DG.TotalHom (freeModule k PEmpty.{u + 1})
      (freeModule k PEmpty.{u + 1})) := ⟨fun a b => DFinsupp.ext fun n => (h n).elim _ _⟩
  exact (DG.singularSupport_eq_support (isCoherent_zero k)).trans (@Module.support_eq_empty _ _ _ _
    (DG.totalHomModule (R := groundAlgebra k) _ _) inferInstance)

/-- The ground ring is coherent over itself. -/
theorem isCoherent_line : (freeModule k PUnit.{u + 1}).toDGModule.IsCoherent := by
  classical
  refine ⟨⟨0, 0, fun n hn x hx => ?_⟩, fun n => ?_⟩
  · rw [eq_zero_of_mem_deg k (by omega) hx.1]
    exact zero_mem _
  by_cases hn : n = 0
  · subst hn
    obtain ⟨e, he⟩ : ∃ e : (freeModule k PUnit.{u + 1}).toDGModule.carrier,
        e = (Finsupp.single PUnit.unit (1 : k) : PUnit.{u + 1} →₀ k) := ⟨_, rfl⟩
    refine ⟨{e}, ?_, fun x _ => ?_⟩
    · rw [Finset.coe_singleton, Set.singleton_subset_iff, he]
      exact ⟨(freeModule k PUnit.{u + 1}).single_mem (m := 0) (by simp [groundDeg])
        (by simp [freeModule]), d_eq_zero k _ _⟩
    · refine AddSubgroup.mem_sup_left (AddSubgroup.subset_closure
        ⟨(show PUnit.{u + 1} →₀ k from x) PUnit.unit, by simp [groundDeg], rfl, _,
          Finset.mem_singleton_self _, ?_⟩)
      subst he
      exact (Finsupp.smul_single _ _ _).trans (Finsupp.ext fun i => by simp)
  · refine ⟨∅, by simp, fun x hx => ?_⟩
    rw [eq_zero_of_mem_deg k hn hx.1]
    exact zero_mem _

/-- The ground ring as a module over itself has nonempty singular support. -/
theorem singularSupport_line_nonempty [Nontrivial k] :
    (DG.singularSupport (freeModule k PUnit.{u + 1})).Nonempty := by
  let M := (freeModule k PUnit.{u + 1}).toDGModule
  rw [DG.singularSupport_eq_support (isCoherent_line k)]
  by_contra h
  have hs : Subsingleton (DG.TotalHom (freeModule k PUnit.{u + 1})
      (freeModule k PUnit.{u + 1})) :=
    (@Module.support_eq_empty_iff _ _ _ _ (DG.totalHomModule (R := groundAlgebra k) _ _)).1
      (Set.not_nonempty_iff_eq_empty.1 h)
  have hid : DGModule.homId M = 0 :=
    DirectSum.of_injective (β := fun n => DGModule.homHomology M M n) 0 (hs.elim _ _)
  obtain ⟨g, -, hD⟩ := (DGModule.homClass_eq_zero_iff _).1 hid
  have hd : ∀ y : M.carrier, M.d y = 0 := d_eq_zero k _
  obtain ⟨x, hx⟩ : ∃ x : M.carrier, x = (Finsupp.single PUnit.unit (1 : k) : PUnit.{u + 1} →₀ k) :=
    ⟨_, rfl⟩
  have he : x = 0 := by
    refine (DFunLike.congr_fun hD x).symm.trans ((DGModule.homD_apply M M (0 + 1) g x).trans ?_)
    rw [hd, hd, map_zero, smul_zero, sub_zero]
  replace he : Finsupp.single PUnit.unit (1 : k) = (0 : PUnit.{u + 1} →₀ k) := hx.symm.trans he
  exact one_ne_zero (Finsupp.single_eq_zero.1 he)

/-- Countably many generators of degree zero give a module that is not coherent. -/
theorem not_isCoherent_countable [Nontrivial k] :
    ¬ (freeModule k (ULift.{u} ℕ)).toDGModule.IsCoherent := by
  classical
  let M := (freeModule k (ULift.{u} ℕ)).toDGModule
  rintro ⟨-, h⟩
  obtain ⟨s, -, hs⟩ := h 0
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset
    (s.biUnion fun x : ULift.{u} ℕ →₀ k => x.support)
  let H : AddSubgroup M.carrier :=
    { carrier := {x | (show ULift.{u} ℕ →₀ k from x) i = 0}
      add_mem' := fun {a b} ha hb => (Finsupp.add_apply _ _ i).trans (by rw [ha, hb, add_zero])
      zero_mem' := Finsupp.zero_apply
      neg_mem' := fun {a} ha => (Finsupp.neg_apply _ i).trans (by rw [ha, neg_zero]) }
  have hle : M.cycles 0 ≤ H := hs.trans (sup_le ((AddSubgroup.closure_le H).2
      (by
        rintro _ ⟨a, -, -, x, hx, rfl⟩
        have hz : (show ULift.{u} ℕ →₀ k from x) i = 0 := by
          by_contra hne
          exact hi (Finset.mem_biUnion.2 ⟨x, hx, Finsupp.mem_support_iff.2 hne⟩)
        exact (Finsupp.smul_apply a _ i).trans (by rw [hz, smul_zero])))
      (by
        rintro _ ⟨x, -, rfl⟩
        rw [d_eq_zero]
        exact H.zero_mem))
  have hmem : (Finsupp.single i (1 : k) : ULift.{u} ℕ →₀ k) ∈ M.cycles 0 :=
    ⟨(freeModule k (ULift.{u} ℕ)).single_mem (m := 0) (by simp [groundDeg]) (by simp [freeModule]),
      d_eq_zero k _ _⟩
  exact one_ne_zero ((Finsupp.single_eq_same).symm.trans (hle hmem))

end DerivedGeometry.GroundModules
