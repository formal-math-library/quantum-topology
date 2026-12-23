/-
The arrows at the units in the hubs of the resolution.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.LabelFold
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.EndsTransport

/-!
# The arrows at the units in the hubs of the resolution

* `FusionFieldTheory.Handles.exists_hubMaps`: weak equivalences from the arrows at the units of a
  target to the hubs of its resolution, natural in the label.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
noncomputable section
namespace FusionFieldTheory.Handles

/-- A change of label on the arrows of the resolution between units. -/
theorem unitHom_comp_resolution_map {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    {m m' : SegalGamma} (f : m ⟶ m') :
    (symmMonoidalFun.resolution A).map (SegalGamma.unitHom m) ≫
        (symmMonoidalFun.resolution A).map f =
      𝟙 _ ≫ (symmMonoidalFun.resolution A).map (SegalGamma.unitHom m') := by
  rw [Category.id_comp, ← Functor.map_comp, SegalGamma.hom_zero_ext (SegalGamma.unitHom m ≫ f)
    (SegalGamma.unitHom m')]

/-- **The arrows at the units map to the hubs of the resolution, naturally in the label**, by weak
equivalences. -/
theorem exists_hubMaps {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hA : IsSymmetricMonoidal A)
    (e : (A.obj (0 : ℕ)).Obj) :
    ∃ Θ : ∀ m : SegalGamma, (A.obj m).homSpace (gammaBase A e m) (gammaBase A e m) ⟶
        relHom ((symmMonoidalFun.resolution A).map (SegalGamma.unitHom m)),
      (∀ m, Θ m = homSpaceToRelHom (A.map (SegalGamma.unitHom m)) e e ≫
        relHomMap ((symmMonoidalFun.resolutionUnit A).app (0 : ℕ))
          ((symmMonoidalFun.resolutionUnit A).app m)
          ((symmMonoidalFun.resolutionUnit A).naturality _)) ∧
      (∀ m K, IsWeakEquivalence ((Θ m).app K)) ∧
      ∀ {m m' : SegalGamma} (f : m ⟶ m'),
        labelHubMap e f ≫ Θ m' = Θ m ≫ relHomMap (𝟙 _) ((symmMonoidalFun.resolution A).map f)
          (unitHom_comp_resolution_map f) := by
  refine ⟨_, fun _ => rfl, fun m K => ?_, fun {m m'} f => ?_⟩
  · exact (isWeakEquivalence_homSpaceToRelHom_app _ e e
      (fun M => (hA.1 _).1.kanComplex_obj 0 M.unop) (fun M => (hA.1 _).1.kanComplex_obj 0 M.unop)
      hA.isWeakEquivalence_toUnit_obj_zero K).comp
        (isWeakEquivalence_relHomMap_app _ _ _
          (fun M => (hA.1 _).1.kanComplex_obj 0 M.unop)
          (fun M => (hA.1 _).1.kanComplex_obj 0 M.unop) (fun _ => inferInstance)
          (fun _ => inferInstance)
          (fun _ => symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A _ _)
          (fun _ => symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A _ _) K)
  · have w : A.map (SegalGamma.unitHom m) ≫ A.map f = 𝟙 _ ≫ A.map (SegalGamma.unitHom m') := by
      rw [Category.id_comp, ← Functor.map_comp, SegalGamma.hom_zero_ext (SegalGamma.unitHom m ≫ f)
        (SegalGamma.unitHom m')]
    have h : labelHubMap e f ≫ homSpaceToRelHom (A.map (SegalGamma.unitHom m')) e e =
        homSpaceToRelHom (A.map (SegalGamma.unitHom m)) e e ≫ relHomMap (𝟙 _) (A.map f) w :=
      homSpaceMapOfEq_comp_homSpaceToRelHom _ _ (𝟙 _) (A.map f) w e e _ _
    rw [← Category.assoc, h, Category.assoc, Category.assoc, ← relHomMap_comp, ← relHomMap_comp]
    congr 1
    congr 1
    exact (symmMonoidalFun.resolutionUnit A).naturality f

end FusionFieldTheory.Handles
