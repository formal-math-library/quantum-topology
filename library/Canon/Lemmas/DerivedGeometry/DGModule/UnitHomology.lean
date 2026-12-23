import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Canon.Lemmas.DerivedGeometry.DGModule.ShiftClasses

/-!
# Homology as maps out of the shifts of the algebra

In the homotopy category of modules the maps out of the shift by `n` of the algebra vanish
exactly when the homology of the target does in degree `n`, and they meet finitely many summands
of each coproduct.  So the functors they corepresent detect the standard t-structure and have
finitely supported elements on coproducts.

## Main results

* `DerivedGeometry.forall_hom_shift_unit_eq_zero_iff`;
* `DerivedGeometry.factorsFiniteSums_shift_unit`.
-/

universe u

open CategoryTheory Limits InfinityCat DerivedGeometry.DGModule
open CategoryTheory.Triangulated (CompactThick.factorsFiniteSums)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
  [Preadditive (SSet.hoFunctor.obj (moduleCategory R))] (n : ℤ)

/-- The maps out of the shift by `n` of the algebra are zero exactly when homology vanishes in
degree `n`. -/
theorem forall_hom_shift_unit_eq_zero_iff (M : SemifreeModule R.1.obj) :
    (∀ f : (SSet.hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n)) :
        SSet.hoFunctor.obj (moduleCategory R)) ⟶ SSet.hoObj (moduleObject R M), f = 0) ↔
      M.toDGModule.HomologyVanishes n := by
  let : HasZeroMorphisms ((SSet.truncation 2).obj (moduleCategory R)).HomotopyCategory :=
    inferInstanceAs (HasZeroMorphisms (SSet.hoFunctor.obj (moduleCategory R)))
  refine ⟨fun h z hz => ?_, fun h f => ?_⟩
  · obtain ⟨g, hg⟩ := SemifreeModule.exists_hom_unitShift hz
    rw [← hg PUnit.unit]
    exact (moduleClass_eq_zero_iff g).1 (h _)
  · obtain ⟨g, rfl⟩ := exists_moduleClass_eq f
    exact (moduleClass_eq_zero_iff g).2
      (h (map_mem_cycles g (SemifreeModule.gen_mem_cycles_unitShift PUnit.unit)))

/-- Maps out of the shifts of the algebra into coproducts factor through finitely many
summands. -/
theorem factorsFiniteSums_shift_unit :
    CompactThick.factorsFiniteSums.{u} (SSet.hoFunctor.obj (moduleCategory R))
      (SSet.hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n))) := by
  let : HasZeroMorphisms ((SSet.truncation 2).obj (moduleCategory R)).HomotopyCategory :=
    inferInstanceAs (HasZeroMorphisms (SSet.hoFunctor.obj (moduleCategory R)))
  intro J Y hY f
  obtain ⟨s, hs⟩ := meetsFinitely_shift_unit R n (ULift.{u + 1} J) inferInstance (fun j => Y j.down)
    (Cofan.mk (@sigmaObj _ _ _ Y hY) fun j => @Sigma.ι _ _ _ Y hY j.down)
    (Cofan.IsColimit.mk _ (fun c => @Sigma.desc _ _ _ Y hY _ fun j => c.inj ⟨j⟩)
      (fun c j => @Sigma.ι_desc _ _ _ Y hY _ _ j.down)
      fun c m hm => @Sigma.hom_ext _ _ _ Y hY _ _ _ fun j =>
        (hm ⟨j⟩).trans (@Sigma.ι_desc _ _ _ Y hY _ (fun j => c.inj ⟨j⟩) j).symm) f
  let t := s.map ⟨ULift.down, ULift.down_injective⟩
  let e := CategoryTheory.Triangulated.CompactThick.sigmaRestrict Y t
  refine ⟨t, (sub_eq_zero.1 ?_).symm⟩
  have h := hs _ (𝟙 _ - e) fun j hj => by
    change @Sigma.ι _ _ _ Y hY j.down ≫ (𝟙 _ - e) = 0
    rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero]
    have hmem : j.down ∈ t := Finset.mem_map.2 ⟨j, hj, rfl⟩
    exact (CategoryTheory.Triangulated.CompactThick.ι_sigmaRestrict_of_mem Y hmem).symm
  change f ≫ (𝟙 _ - e) = 0 at h
  rwa [Preadditive.comp_sub, Category.comp_id] at h

end DerivedGeometry

end
