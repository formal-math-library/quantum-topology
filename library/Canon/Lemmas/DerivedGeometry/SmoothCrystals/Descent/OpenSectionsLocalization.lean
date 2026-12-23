import Canon.DerivedGeometry.CrystalComparison
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.OpenSectionsAdjoint
import Canon.Lemmas.InfinityCat.DerivedCategory.ExactAdjunction
import Canon.Lemmas.InfinityCat.LocalizationBridgeConverse

/-!
# Derived D-modules and modules over the operators of affine opens

Sections over an affine open induce on derived quasi-coherent D-modules a colimit preserving
functor to the derived modules over the differential operators of the functions, with a fully
faithful right adjoint, and the functors of an affine cover detect zero objects: the hypotheses on
the side of D-modules of the descent criterion `InfinityCat.isEquivalence_of_stable_cover`.

## Main results

* `DerivedGeometry.SmoothCrystals.isLocalizationAt_of_quasiIso_ι`;
* `DerivedGeometry.SmoothCrystals.exists_derived_openSections`;
* `DerivedGeometry.SmoothCrystals.isZero_of_derived_openSections`.
-/

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace InfinityCat SSet Simplicial

noncomputable section

namespace DerivedGeometry.SmoothCrystals

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- A localisation of the complexes of quasi-coherent D-modules at the maps that are
quasi-isomorphisms of complexes of all D-modules is one at quasi-isomorphisms. -/
theorem isLocalizationAt_of_quasiIso_ι {D : SSet.{u + 1}} [Quasicategory D]
    {L : nerve (CochainComplex (DModule X) ℤ) ⟶ D}
    (hL : InfinityCat.IsLocalization L
      {f | QuasiIso (((isQuasicoherentDModule X).ι.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (show ComposableArrows (CochainComplex (DModule X) ℤ) 1 from f).hom)}) :
    IsLocalizationAt
      (nerveEdges (HomologicalComplex.quasiIso (DModule X) (ComplexShape.up ℤ))) L :=
  cast (congrArg (fun W => IsLocalizationAt W L) (funext fun _ => propext
    (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ (isQuasicoherentDModule X).ι)))
      (isLocalizationAt_mem_of_isLocalization hL)

variable {LA : SSet.QCat.{u + 1}} {i : nerveQCat (CochainComplex (DModule X) ℤ) ⟶ LA}

/-- Sections over an affine open have on derived quasi-coherent D-modules a fully faithful right
adjoint and preserve colimits. -/
theorem exists_derived_openSections [CharZero k] [Smooth X.hom] [X.left.IsSeparated]
    {W : X.left.Opens} (hW : IsAffineOpen W) {LB : SSet.QCat.{u + 1}}
    {j : nerveQCat (CochainComplex (ModuleCat.{u} (differentialOperators k Γ(X.left, W))) ℤ) ⟶ LB}
    (hi : IsLocalizationAt
      (nerveEdges (HomologicalComplex.quasiIso (DModule X) (ComplexShape.up ℤ))) i.hom)
    (hj : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso
      (ModuleCat.{u} (differentialOperators k Γ(X.left, W))) (ComplexShape.up ℤ))) j.hom) :
    ∃ (L : LA ⟶ LB) (R : LB ⟶ LA),
      AreNaturallyEquivalent (i.hom ≫ L.hom)
          (nerveMap ((openSections hW).mapHomologicalComplex _) ≫ j.hom) ∧
        AreNaturallyEquivalent (j.hom ≫ R.hom)
          (nerveMap ((extendSections hW).mapHomologicalComplex _) ≫ i.hom) ∧
        (∀ K : SSet.{u + 1}, PreservesColimitsOfShape K L.hom) ∧
        ∃ a : InfinityCat.Adjunction L R, IsIso a.homotopyCategoryAdjunction.counit :=
  exists_derived_exactAdjunction (openSectionsAdjunction hW) hi hj

/-- Sections over the members of an affine cover detect zero objects of derived quasi-coherent
D-modules. -/
theorem isZero_of_derived_openSections {ι : Type*} {W : ι → X.left.Opens}
    (hW : ∀ m, IsAffineOpen (W m)) (hcover : ∀ x : X.left, ∃ m, x ∈ W m)
    {LB : ι → SSet.QCat.{u + 1}}
    {j : ∀ m, nerveQCat
      (CochainComplex (ModuleCat.{u} (differentialOperators k Γ(X.left, W m))) ℤ) ⟶ LB m}
    (hi : IsLocalizationAt
      (nerveEdges (HomologicalComplex.quasiIso (DModule X) (ComplexShape.up ℤ))) i.hom)
    (hj : ∀ m, IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso
      (ModuleCat.{u} (differentialOperators k Γ(X.left, W m))) (ComplexShape.up ℤ))) (j m).hom)
    (L : ∀ m, LA ⟶ LB m)
    (hL : ∀ m, AreNaturallyEquivalent (i.hom ≫ (L m).hom)
      (nerveMap ((openSections (hW m)).mapHomologicalComplex _) ≫ (j m).hom))
    {M : hoFunctor.obj LA.obj}
    (hM : ∀ m, IsZero (((hoFunctor.map (L m).hom).toFunctor).obj M)) : IsZero M :=
  isZero_of_derived_exactFunctors (fun m => openSections (hW m))
    (fun _ => acyclic_of_openSections hW hcover) hi hj L hL hM

end DerivedGeometry.SmoothCrystals

end
