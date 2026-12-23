import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.Proofs.CrystalPointsLocalisation
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.Proofs.PointTuplesComparison
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.Proofs.SinglesSections
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Proofs.AssemblySingles

/-!
# Families extending crystals localise complexes on a scheme

The crystals of K-flat complexes of D-modules at classical points are a localisation at
quasi-isomorphisms, and the family at points in reductions restricts to them.  So every family
extending that one localises the complexes on each smooth separated scheme of finite type.

## Main results

* `DerivedGeometry.exists_isLocalizationAt_single_of_isExtendedCrystal`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

open Prestack

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [CharZero k]
  {F : (smoothSeparatedFiniteType k).FullSubcategory ⥤ Prestack k}

/-- **An extended crystal localises the complexes on each scheme.** -/
theorem exists_isLocalizationAt_single_of_isExtendedCrystal
    (η : (smoothSeparatedFiniteType k).ι ⋙ schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _)
    (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X))
    {Λ : ∀ X, (dModuleOver X).toSSet ⟶ DModTensor (F.obj X)}
    (hΛ : IsExtendedCrystal η (reductionPairs.family (smoothSeparatedFiniteType k)) Λ)
    (X : (smoothSeparatedFiniteType k).FullSubcategory) :
    ∃ (s : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ (dModuleOver X).toSSet)
      (l : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ DMod (F.obj X)),
      s ≫ (operatorFibre DModuleTuple.proj X).ι = nerveMap (DModuleTuple.single X) ∧
      l ≫ (DMod (F.obj X)).ι = s ≫ Λ X ∧
      IsLocalizationAt (nerveEdges ((SmoothCrystals.qcQuasiIso X.obj).inverseImage
        (SmoothCrystals.fromKFlat X.obj))) l := by
  refine exists_isLocalizationAt_of_isExtendedCrystal η X hη hΛ
    (ReductionPoint.isLocalizationAt_crystalPointSections X X.property) fun s hs => ?_
  rw [reductionPairs.whiskerLeft_pairsAt_family X s hs]
  have := (isCoCartesianFibration_moduleFamilyProj (k := k)).1
  exact CatTransfer.areNaturallyEquivalentOver_rfl _

end DerivedGeometry

end
