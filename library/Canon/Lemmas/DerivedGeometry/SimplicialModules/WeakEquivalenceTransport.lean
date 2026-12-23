import Canon.Lemmas.DerivedGeometry.SimplicialModules.FamilyTransport
import Canon.Lemmas.DerivedGeometry.SimplicialModules.WeakEquivalenceUnit
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.LocalizationZigzagEquivalence

/-!
# Modules descend along weak equivalences of simplicial algebras

A map of simplicial algebras that is bijective on homology transports the modules over its source
equivalently to those over its target.  So the family of modules inverts these maps, as it must to
descend to animated algebras.

## Main results

* `DerivedGeometry.SimplicialModuleTuple.isEquivalence_of_comp_pushFunctor`.
* `DerivedGeometry.exists_isAssociatedFunctor_isEquivalence_simplicialModuleFamilyProj`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat SimplicialDifferential

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {A B : SimplicialObject (CommAlgCat.{u} k)} {φ : A ⟶ B}

namespace SimplicialModuleTuple

/-- **On localisations transport along a homology equivalence is an equivalence.** -/
theorem isEquivalence_of_comp_pushFunctor (hφ : IsHomologyEquivAlgebraHom φ)
    {LA LB : SSet.QCat.{u + 1}} {i : nerveQCat ((base k).Fiber (singleBase A)) ⟶ LA}
    {j : nerveQCat ((base k).Fiber (singleBase B)) ⟶ LB}
    (hi : IsLocalizationAt
      (nerveEdges ((verticalQuasiIso k).inverseImage Functor.Fiber.fiberInclusion)) i.hom)
    (hj : IsLocalizationAt
      (nerveEdges ((verticalQuasiIso k).inverseImage Functor.Fiber.fiberInclusion)) j.hom)
    {F : LA.obj ⟶ LB.obj}
    (hF : AreNaturallyEquivalent (i.hom ≫ F) (nerveMap (pushFunctor φ) ≫ j.hom)) :
    IsEquivalence F := by
  have : Quasicategory LA.obj := LA.property
  have : Quasicategory LB.obj := LB.property
  refine isEquivalence_of_comp_nerveMap_of_zigzag hi hj (pushFunctor φ) (restrictTuple φ)
    (fun _ _ f hf => verticalQuasiIso_restrictTuple_map φ hf)
    (R := fibreComplex A ⋙ fibreResolution A)
    { app := tupleCounit, naturality := fun _ _ f => tupleCounit_naturality f } (pushResolved φ)
    (fun X => (verticalQuasiIso_iff_fibreComplex (tupleCounit X)).2 (by
      rw [fibreComplex_map_tupleCounit]
      exact quasiIso_le_totalQuasiIsos _ (quasiIso_resolutionCounit _)))
    (verticalQuasiIso_pushResolved_app hφ) (pushCounit φ) (verticalQuasiIso_pushCounitApp hφ) hF

end SimplicialModuleTuple

open SimplicialModuleTuple

variable (k)

/-- **The family of modules inverts the homology equivalences of simplicial algebras.** -/
theorem exists_isAssociatedFunctor_isEquivalence_simplicialModuleFamilyProj
    (hφ : IsHomologyEquivAlgebraHom φ) :
    ∃ F, IsAssociatedFunctor (familyAt (simplicialModuleFamilyProj k) (NFin.pt 1))
        (nerve.edgeMk φ) F ∧ IsEquivalence F := by
  obtain ⟨DA, DB, i, j, F, eA, eB, hi, hj, hP, hF⟩ :=
    exists_isAssociatedFunctor_pushFunctor k φ
  exact ⟨_, hF, (isEquivalence_of_comp_pushFunctor hφ hi hj hP).iso_comp_iso eA eB⟩

end DerivedGeometry
