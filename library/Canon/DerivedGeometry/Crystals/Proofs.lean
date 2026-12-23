import Canon.DerivedGeometry.Crystals.Statements
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Proofs.Assembly

/-!
# Proof that crystals on smooth varieties are D-modules

The comparison families are built from transport along the connections at points in reductions,
and the localisation is proved scheme by scheme by étale descent from the affine case.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, Proposition 4.7.3.

## Main result

* `DerivedGeometry.crystals_equiv_dModules_proved`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry

namespace DerivedGeometry

open Prestack

/-- **Crystals on smooth varieties are D-modules**, proved.

Route: (1) inverse images and tensor products of complexes of D-modules with their induced
connections are the strongly coCartesian maps (`hasInverseImagesAndTensors`); (2) in characteristic
zero a connection gives transport along infinitesimally close maps, so tuples of D-modules give one
family of modules at points in reductions (`reductionPairs.isFamily_family`), which extends to the
dg points of the de Rham prestacks (`exists_isFamilyOver_crystalPairs_of_isUniversalMapTo`) and so
is a functor to the categories of crystals that keeps inverse images and tensor products
(`IsFamilyOver.exists_toTotal`); (3) pullback to the scheme forgets the action, as transport along
the identity is the identity (`isForgetfulSquare_of_isExtendedCrystal`), and the structure sheaf
gives the unit (`exists_isUnitObject_of_isCompatibleLocalization`); (4) no t-structure on crystals
and no derived category of its heart is used: on a ring with étale coordinates, sections over
classical points are the derived category of differential operators
(`SmoothCrystals.PointModels.isLocalizationAt_crystalSections_of_formallyEtale`), as the towers of
thickenings compute maps out of the crystal of the free module, which generates
(`SmoothCrystals.PointModels.corepresentsEvaluation`); étale charts glue this to a localisation at
quasi-isomorphisms on each scheme (`ReductionPoint.isLocalizationAt_crystalPointSections`), hence on
tuples by the coCartesian lifts (`isLocalization_of_isFamilyOver_dModuleTuple`), hence on the tuples
over all schemes together (`isLocalization_of_fibres`). -/
theorem crystals_equiv_dModules_proved (k : Type u) [Field k] [CharZero k] :
    let P := smoothSeparatedFiniteType k
    (∃ (F : P.FullSubcategory ⥤ Prestack k)
      (η : P.ι ⋙ schemeAnimatedPoints k ⟶ F ⋙ ObjectProperty.ι _),
      ∀ X, IsUniversalMapTo IsDerivedStack (η.app X)) ∧
    ∀ (F : P.FullSubcategory ⥤ Prestack k)
      (η : P.ι ⋙ schemeAnimatedPoints k ⟶ F ⋙ ObjectProperty.ι _),
      (∀ X, IsUniversalMapTo IsDerivedStack (η.app X)) →
      HasInverseImagesAndTensors P ∧
      ∃ Φ Λ Φ₀ Λ₀, IsCrystalComparison F Φ Λ ∧ IsQCohComparison F Φ₀ Λ₀ ∧
        ∀ X : P.FullSubcategory,
          (∃ q, IsToDeRham (Y := F.obj X) q) ∧
          (∀ q, IsToDeRham (Y := F.obj X) q → IsForgetfulPullback q (Λ X) (Λ₀ X)) ∧
          ∃ L, IsDModuleLocalization (Λ X) L ∧
            ∃ h K, Nonempty (((isQuasicoherentDModule X.obj).ι.mapHomologicalComplex
                (ComplexShape.up ℤ)).obj K ≅
                  (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
                    (DModule.structureSheaf X.obj).obj) ∧
              SymmetricMonoidalInfinityCategory.IsUnitObject
                ⟨_, qcohProj (deRham (F.obj X)), h⟩ (L.app _ (ComposableArrows.mk₀ K)) :=
  exists_crystals_equiv_dModules_of_singles k fun _ η hη _ hΛ X =>
    exists_isLocalizationAt_single_of_isExtendedCrystal η hη hΛ X

end DerivedGeometry
