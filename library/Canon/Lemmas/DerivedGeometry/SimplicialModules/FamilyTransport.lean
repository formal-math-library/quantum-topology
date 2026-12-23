import Canon.Lemmas.DerivedGeometry.SimplicialModules.PushAdjunction
import Canon.Lemmas.InfinityCat.CoCartesianSectionsRestrictColimits
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.RelativeLocalization.Transport

/-!
# The associated functors of the family of modules at one position

Along a map of simplicial algebras some associated functor of the family of modules at one
position is, up to isomorphisms of the fibres, a functor of localisations of the tuples that
chosen coCartesian lifts compute.

## Main results

* `DerivedGeometry.exists_isAssociatedFunctor_pushFunctor`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.RelativeLocalization CobordismGeneral.Localisation

namespace DerivedGeometry

open SimplicialModuleTuple

variable (k : Type u) [CommRing k]

/-- **The family of modules at one position transports as the tuples do.** -/
theorem exists_isAssociatedFunctor_pushFunctor {A B : SimplicialObject (CommAlgCat.{u} k)}
    (φ : A ⟶ B) :
    ∃ (DA DB : SSet.QCat.{u + 1})
      (i : nerveQCat ((base k).Fiber (singleBase A)) ⟶ DA)
      (j : nerveQCat ((base k).Fiber (singleBase B)) ⟶ DB) (F : DA.obj ⟶ DB.obj)
      (eA : (InfinityCat.fibre (familyAt (simplicialModuleFamilyProj k) (NFin.pt 1))
        (nerveEquiv.symm A) : SSet.{u + 1}) ≅ DA.obj)
      (eB : DB.obj ≅ (InfinityCat.fibre (familyAt (simplicialModuleFamilyProj k) (NFin.pt 1))
        (nerveEquiv.symm B) : SSet.{u + 1})),
      IsLocalizationAt
          (nerveEdges ((verticalQuasiIso k).inverseImage Functor.Fiber.fiberInclusion)) i.hom ∧
        IsLocalizationAt
          (nerveEdges ((verticalQuasiIso k).inverseImage Functor.Fiber.fiberInclusion)) j.hom ∧
        AreNaturallyEquivalent (i.hom ≫ F) (nerveMap (pushFunctor φ) ≫ j.hom) ∧
        IsAssociatedFunctor (familyAt (simplicialModuleFamilyProj k) (NFin.pt 1))
          (nerve.edgeMk φ) (eA.hom ≫ F ≫ eB.hom) := by
  have : IsIso (nerveBase k) := isIso_lift_nerveMap_fst_nerveSnd
  obtain ⟨hr, L₀, hL₀, hcc, hfib⟩ := exists_toBase_fibre_localizations
    (fun X {i} f => X.exists_isStronglyCocartesian f) (isStableVertical_verticalQuasiIso k)
    (nerveBase k) (proj k) (nerveMap_base_comp k) (quasiIsoEdges k)
    (nerveEdges_verticalQuasiIso_iff k)
  obtain ⟨lA, hlA, hA⟩ := hfib (singleBase A)
  obtain ⟨lB, hlB, hB⟩ := hfib (singleBase B)
  let g : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⟶
      (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⊗ NFin.{u + 1} :=
    lift (𝟙 _) (SSet.const (NFin.pt 1))
  have sq := isPullback_familyAt (simplicialModuleFamilyProj k) (NFin.pt 1)
  let DA : SSet.QCat.{u + 1} := ⟨(InfinityCat.fibre (simplicialModuleFamilyProj k)
    ((nerveBase k).app (op ⦋0⦌) (ComposableArrows.mk₀ (singleBase A))) : SSet.{u + 1}),
    @quasicategory_fibre _ _ _ hr.1 _⟩
  let DB : SSet.QCat.{u + 1} := ⟨(InfinityCat.fibre (simplicialModuleFamilyProj k)
    ((nerveBase k).app (op ⦋0⦌) (ComposableArrows.mk₀ (singleBase B))) : SSet.{u + 1}),
    @quasicategory_fibre _ _ _ hr.1 _⟩
  obtain ⟨F, hF⟩ := IsCoCartesianFibration.exists_isAssociatedFunctor hr
    ((nerve.edgeMk φ).map g)
  let F' : DA.obj ⟶ DB.obj := F
  have hq : L₀ ≫ simplicialModuleFamilyProj k = nerveMap (base k) ≫ nerveBase k :=
    hL₀.trans (nerveMap_base_comp k).symm
  exact ⟨DA, DB, ObjectProperty.homMk lA, ObjectProperty.homMk lB, F',
    fibreIsoOfIsPullback sq _, (fibreIsoOfIsPullback sq _).symm, hA, hB,
    IsAssociatedFunctor.areNaturallyEquivalent_nerveMap_comp.{u, u + 1}
      (a := 𝟭 ((base k).Fiber (singleBase A))) (b := pushFunctor φ) (η := pushUnit φ) hr
      (nerveBase k) hq (fun θ hθ => hcc θ hθ) (fun X => isStronglyCocartesian_pushLift φ X)
      (Prod.ext (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
        (ComposableArrows.ext₁ rfl rfl (by simp; rfl))) hlA hlB hF,
    hF.of_isPullback sq (nerve.edgeMk φ)⟩

end DerivedGeometry
