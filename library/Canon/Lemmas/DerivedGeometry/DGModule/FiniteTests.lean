import Canon.DerivedGeometry.DG.Coherent
import Canon.Lemmas.DerivedGeometry.DGModule.UnitHomology

/-!
# Finitely generated homology is tested on finitely many classes

If the homology of a module is finitely generated in a degree, finitely many classes of maps out
of the shift of the algebra by that degree test whether a map out of the module kills all of them.

## Main results

* `DerivedGeometry.exists_finite_unit_tests`.
-/

universe u

open CategoryTheory Limits InfinityCat DerivedGeometry.DGModule

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
  [Preadditive (SSet.hoFunctor.obj (moduleCategory R))] (n : ℤ)

/-- Finitely many classes of maps out of the shift of the algebra test the others, on maps out of
a module with finitely generated homology in that degree. -/
theorem exists_finite_unit_tests (M : SemifreeModule R.1.obj)
    (hM : M.toDGModule.HasFiniteHomology n) :
    ∃ G : Finset ((SSet.hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n)) :
        SSet.hoFunctor.obj (moduleCategory R)) ⟶ SSet.hoObj (moduleObject R M)),
      ∀ (N : SemifreeModule R.1.obj) (f : (SSet.hoObj (moduleObject R M) :
          SSet.hoFunctor.obj (moduleCategory R)) ⟶ SSet.hoObj (moduleObject R N)),
        (∀ g ∈ G, g ≫ f = 0) →
          ∀ g : (SSet.hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n)) :
            SSet.hoFunctor.obj (moduleCategory R)) ⟶ SSet.hoObj (moduleObject R M),
            g ≫ f = 0 := by
  classical
  let : HasZeroMorphisms ((SSet.truncation 2).obj (moduleCategory R)).HomotopyCategory :=
    inferInstanceAs (HasZeroMorphisms (SSet.hoFunctor.obj (moduleCategory R)))
  obtain ⟨s, hs, hgen⟩ := hM
  choose c hc using fun x : s => SemifreeModule.exists_hom_unitShift (A := R.1.obj) (hs x.2)
  refine ⟨Finset.univ.image fun x => moduleClass (c x), fun N f hf g => ?_⟩
  obtain ⟨f, rfl⟩ := exists_moduleClass_eq f
  obtain ⟨g, rfl⟩ := exists_moduleClass_eq g
  have hx : ∀ x ∈ s, f.toLinearMap x ∈ N.toDGModule.boundaries n := fun x hx => by
    have h := hf _ (Finset.mem_image_of_mem (fun x => moduleClass (c x))
      (Finset.mem_univ (⟨x, hx⟩ : s)))
    have h' := (moduleClass_eq_zero_iff (c ⟨x, hx⟩ ≫ f)).1 ((moduleClass_comp _ _).symm.trans h)
    change f.toLinearMap ((c ⟨x, hx⟩).toLinearMap _) ∈ _ at h'
    rwa [hc ⟨x, hx⟩ PUnit.unit] at h'
  refine (moduleClass_comp _ _).trans ((moduleClass_eq_zero_iff (g ≫ f)).2 ?_)
  change f.toLinearMap (g.toLinearMap _) ∈ _
  have hz := hgen (map_mem_cycles g
    (SemifreeModule.gen_mem_cycles_unitShift (A := R.1.obj) (n := n) PUnit.unit))
  obtain ⟨y, hy, b, hb, e⟩ := AddSubgroup.mem_sup.1 hz
  rw [← e, map_add]
  refine add_mem ?_ (map_mem_boundaries f hb)
  clear e
  induction hy using AddSubgroup.closure_induction with
  | mem y h =>
    obtain ⟨a, ha, hda, x, hxs, rfl⟩ := h
    obtain ⟨w, hw, hwx⟩ := AddSubgroup.mem_map.1 (hx x hxs)
    rw [map_smul, ← hwx]
    refine AddSubgroup.mem_map.2 ⟨a • w, by simpa using N.toDGModule.smul_mem ha hw, ?_⟩
    simp [N.toDGModule.d_smul w ha, hda]
  | zero => rw [map_zero]; exact zero_mem _
  | add y y' _ _ ih ih' => rw [map_add]; exact add_mem ih ih'
  | neg y _ ih => rw [map_neg]; exact neg_mem ih

end DerivedGeometry

end
