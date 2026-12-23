/-
The sphere as the plane with one more point.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.ContractiblePlane
import Canon.FactorizationHomology.PunctureLoop
import Canon.Lemmas.FactorizationHomology.InteriorPlanes
import Canon.Lemmas.FactorizationHomology.PunctureLift
import Canon.Lemmas.Manifold.Orientation.Transverse
import Canon.Lemmas.SingularHomology.SphereTopology
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The sphere as the plane with one more point

The unit sphere of a three-dimensional space is a closed connected surface, and the plane embeds
onto the complement of a point.

## Main results

* `FactorizationHomology.roundSphere`: the surface.
* `FactorizationHomology.exists_isPlaneBesidePuncture_roundSphere`: a chart at a point, the plane
  that is the rest of the sphere and the plane beside the puncture.
-/

universe u

open scoped Manifold ContDiff
open CategoryTheory Module Metric

noncomputable section

namespace FactorizationHomology

namespace RoundSphere

/-- The space of which the sphere is the unit sphere. -/
abbrev Space : Type u := EuclideanSpace ℝ (ULift.{u} (Fin 3))

instance : Fact (finrank ℝ Space.{u} = 2 + 1) := ⟨by simp [Space]⟩

/-- The outward normal is not tangent to the sphere. -/
theorem coe_notMem_range (x : sphere (0 : Space.{u}) 1) :
    (x : Space.{u}) ∉ Set.range (mfderiv (𝓡 2) 𝓘(ℝ, Space.{u})
      (Subtype.val : sphere (0 : Space.{u}) 1 → Space.{u}) x) := fun hx => by
  have h : (x : Space.{u}) ∈ (mvfderiv (𝓡 2)
      (Subtype.val : sphere (0 : Space.{u}) 1 → Space.{u}) x).range := by
    convert! hx
  rw [range_mvfderiv_subtypeVal, Submodule.mem_orthogonal_singleton_iff_inner_right,
    inner_self_eq_zero] at h
  exact ne_zero_of_mem_unit_sphere x h

end RoundSphere

open RoundSphere

/-- The unit sphere as an oriented surface. -/
def roundSphere : Surface.{u} false where
  carrier := sphere (0 : Space.{u}) 1
  model := EuclideanSpace ℝ (Fin 2)
  corners := 𝓡 2
  range_corners := ⟨∅, by simp⟩
  tangential := Manifold.Orientation.ofTransverse (finBasisOfFinrankEq ℝ Space.{u} (by simp [Space]))
    contMDiff_coe_sphere continuous_subtype_val
    (fun x => by convert! injective_mvfderiv_subtypeVal_sphere x) coe_notMem_range

instance : CompactSpace roundSphere.{u} :=
  inferInstanceAs (CompactSpace (sphere (0 : Space.{u}) 1))

instance : ConnectedSpace roundSphere.{u} :=
  isConnected_iff_connectedSpace.1 (isConnected_sphere (by
    rw [← finrank_eq_rank, (inferInstance : Fact (finrank ℝ Space.{u} = 2 + 1)).out]
    norm_num) (0 : Space.{u}) zero_le_one)

instance : BoundarylessManifold roundSphere.{u}.corners roundSphere.{u} :=
  inferInstanceAs (BoundarylessManifold (𝓡 2) (sphere (0 : Space.{u}) 1))

open FactorizationHomology.Surface in
/-- **The sphere is the plane with one more point**, near which there is a chart. -/
theorem exists_isPlaneBesidePuncture_roundSphere :
    ∃ (e j : Surface.plane.{u} false ⟶ roundSphere.{u})
      (c : Surface.plane.{u} false ⟶ Surface.plane.{u} false), IsPlaneBesidePuncture e j c := by
  obtain ⟨x⟩ := (inferInstance : Nonempty roundSphere.{u})
  obtain ⟨e, he, -⟩ := exists_hom_plane_origin (x := x)
    ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      BoundarylessManifold.isInteriorPoint) isOpen_univ trivial
  let U : TopologicalSpace.Opens roundSphere.{u} := ⟨{x}ᶜ, isOpen_compl_singleton⟩
  have : ContractibleSpace (roundSphere.{u}.restrict U) :=
    contractibleSpace_sphere_compl_singleton (E := Space.{u}) x
  have : (roundSphere.{u}.restrict U).corners.Boundaryless := inferInstanceAs (𝓡 2).Boundaryless
  obtain ⟨f, hf⟩ := exists_hom_plane_range_eq_interior (roundSphere.{u}.restrict U)
  have hr : Set.range ((Surface.forget false).map (f ≫ roundSphere.{u}.ofRestrict U)) =
      {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ := by
    refine Eq.trans ?_ (congrArg (fun y => ({y} : Set roundSphere.{u})ᶜ) he.symm)
    have hsurj : Set.range (Hom.toContinuousMap f) = Set.univ :=
      hf.trans ModelWithCorners.interior_eq_univ
    refine (Set.range_comp (Subtype.val : U → roundSphere.{u}) (Hom.toContinuousMap f)).trans ?_
    exact (congrArg (Subtype.val '' ·) hsurj).trans (Set.image_univ.trans Subtype.range_coe)
  obtain ⟨c, hc⟩ := exists_comp_eq_of_range_subset (f ≫ roundSphere.{u}.ofRestrict U)
    (punctureMap ≫ e) (range_comp_subset hr punctureMap punctureMap_ne_zero)
  exact ⟨e, _, c, hr, hc⟩

end FactorizationHomology

end
