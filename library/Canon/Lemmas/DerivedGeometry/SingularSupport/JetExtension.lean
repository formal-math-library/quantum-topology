import Canon.DerivedGeometry.DG.AtiyahNaturality

/-!
# The jets as an extension and the boundary of a section

The image of `Ω ⊗ F` in the jets is the kernel of the projection, and the boundaries of two graded
linear sections differ by the boundary of a graded map.

* `DerivedGeometry.DG.inclusionMap_exact_projectionMap`: exactness in the middle.
* `DerivedGeometry.DG.homClass_eq_atiyahClass`: any section computes the Atiyah class.
-/

universe u v

open CategoryTheory DerivedGeometry.DGModule

namespace DerivedGeometry.DG

variable {k : Type v} [CommRing k] {R : CommDGAlgCat.{u} k} (F : SemifreeModule R.obj)

/-- The image of the inclusion is the kernel of the projection. -/
theorem inclusionMap_exact_projectionMap (z : (jets F).carrier) :
    projectionMap F z = 0 ↔ ∃ w, inclusionMap F w = z :=
  ⟨fun h => ⟨_, inclusionMap_retraction (G := F) z h⟩,
    fun ⟨w, hw⟩ => hw ▸ DFunLike.congr_fun (projectionMap_comp_inclusionMap F) w⟩

/-- The boundary of any graded linear section of the jets represents the Atiyah class. -/
theorem homClass_eq_atiyahClass {s : F.toDGModule.carrier →+ (jets F).carrier}
    (hs : s ∈ gradedHom F.toDGModule (jets F) 0)
    (hps : (projectionMap F).comp s = AddMonoidHom.id _)
    {a : homCycles F.toDGModule ((differentials R).tensorSemifree F) (-1)}
    (ha : (inclusionMap F).comp a.1 = homD F.toDGModule (jets F) 0 s) :
    homClass a = atiyahClass F := by
  have hp : (projectionMap F).comp (s - sectionMap F) = 0 := by
    rw [AddMonoidHom.comp_sub, hps, projectionMap_comp_sectionMap, sub_self]
  refine QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_map.2
    ⟨retract (s - sectionMap F), retract_mem (sub_mem hs (sectionMap_mem F)) hp,
      AddMonoidHom.ext fun x => inclusionMap_injective F ?_⟩)
  have h := DFunLike.congr_fun (inclusionMap_comp_homD (n := 0) hp) x
  rw [map_sub, ← ha, ← inclusionMap_comp_boundaryMap F, ← AddMonoidHom.comp_sub] at h
  exact h

end DerivedGeometry.DG
