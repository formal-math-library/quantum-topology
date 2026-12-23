import Canon.DerivedGeometry.SmoothVarieties
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Proofs.CochainLocalisation
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.EtaleCharts
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.OpenSectionsLocalization

/-!
# Derived D-modules on a finite affine cover

For a smooth separated scheme of finite type over a field of characteristic zero, the localisation
of complexes of quasi-coherent D-modules at quasi-isomorphisms is stable and cocomplete, and a
finite cover by affine opens with étale coordinates gives colimit preserving restrictions to the
derived modules over the differential operators of the opens, with fully faithful right adjoints,
which detect zero objects.

## Main results

* `DerivedGeometry.SmoothCrystals.isNoetherian_of_smoothSeparatedFiniteType`;
* `DerivedGeometry.SmoothCrystals.exists_dModule_cover_localisations`.
-/

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace InfinityCat SSet Simplicial

noncomputable section

namespace DerivedGeometry.SmoothCrystals

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- A smooth scheme of finite type over a field is Noetherian. -/
theorem isNoetherian_of_smoothSeparatedFiniteType (hX : smoothSeparatedFiniteType k X) :
    IsNoetherian X.left :=
  have := hX.1
  have := hX.2.2
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  { __ := LocallyOfFiniteType.isLocallyNoetherian X.hom }

/-- A smooth separated scheme over a field is separated. -/
theorem isSeparated_of_smoothSeparatedFiniteType (hX : smoothSeparatedFiniteType k X) :
    X.left.IsSeparated :=
  have := hX.2.1
  ⟨by rw [← terminal.comp_from X.hom]; infer_instance⟩

/-- **Derived D-modules on a finite cover by affine opens with étale coordinates.** -/
theorem exists_dModule_cover_localisations [CharZero k] (hX : smoothSeparatedFiniteType k X) :
    ∃ (n : ℕ) (W : Fin n → X.left.Opens) (hW : ∀ m, IsAffineOpen (W m))
      (LA : SSet.QCat.{u + 1}) (i : nerveQCat (CochainComplex (DModule X) ℤ) ⟶ LA)
      (LB : Fin n → SSet.QCat.{u + 1})
      (j : ∀ m, nerveQCat
        (CochainComplex (ModuleCat.{u} (differentialOperators k Γ(X.left, W m))) ℤ) ⟶ LB m)
      (L : ∀ m, LA ⟶ LB m) (R : ∀ m, LB m ⟶ LA),
      (∀ x, ∃ m, x ∈ W m) ∧
      (∀ m, ∃ (σ : Type u) (_ : Finite σ) (_ : Algebra (MvPolynomial σ k) Γ(X.left, W m)),
        IsScalarTower k (MvPolynomial σ k) Γ(X.left, W m) ∧
          Algebra.FormallyEtale (MvPolynomial σ k) Γ(X.left, W m)) ∧
      (IsLocalizationAt
          (nerveEdges (HomologicalComplex.quasiIso (DModule X) (ComplexShape.up ℤ))) i.hom ∧
        IsStableCategory LA.obj ∧ SSet.IsCocomplete.{u} LA.obj) ∧
      (∀ m, IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso
          (ModuleCat.{u} (differentialOperators k Γ(X.left, W m))) (ComplexShape.up ℤ))) (j m).hom ∧
        IsStableCategory (LB m).obj ∧ SSet.IsCocomplete.{u} (LB m).obj) ∧
      (∀ m, AreNaturallyEquivalent (i.hom ≫ (L m).hom)
          (nerveMap ((openSections (hW m)).mapHomologicalComplex _) ≫ (j m).hom) ∧
        (∀ K : SSet.{u + 1}, PreservesColimitsOfShape K (L m).hom) ∧
        ∃ a : InfinityCat.Adjunction (L m) (R m), IsIso a.homotopyCategoryAdjunction.counit) ∧
      ∀ M : hoFunctor.obj LA.obj,
        (∀ m, IsZero (((hoFunctor.map (L m).hom).toFunctor).obj M)) → IsZero M := by
  have := hX.1
  have := isSeparated_of_smoothSeparatedFiniteType hX
  have := isNoetherian_of_smoothSeparatedFiniteType hX
  have : IsGrothendieckAbelian.{u} (DModule X) :=
    ClassicalLanglands.isGrothendieckAbelian_dModule X
  obtain ⟨n, W, hcover, hW, hσ⟩ := exists_finite_formallyEtale_cover X
  obtain ⟨LA, i, _, hi, hAs, hAc, -⟩ :=
    exists_stable_cocomplete_localisation_of_isGrothendieckAbelian (DModule X)
  choose LB j hq hj hBs hBc _ using fun m =>
    exists_stable_cocomplete_localisation (differentialOperators k Γ(X.left, W m))
  let A' : SSet.QCat.{u + 1} := ⟨LA, ‹_›⟩
  let i' : nerveQCat (CochainComplex (DModule X) ℤ) ⟶ A' := ObjectProperty.homMk i
  let B' : Fin n → SSet.QCat.{u + 1} := fun m => ⟨LB m, hq m⟩
  let j' : ∀ m, nerveQCat
      (CochainComplex (ModuleCat.{u} (differentialOperators k Γ(X.left, W m))) ℤ) ⟶ B' m :=
    fun m => ObjectProperty.homMk (j m)
  choose L R hL _ hp ha using fun m =>
    exists_derived_openSections (hW m) (i := i') (j := j' m) hi (hj m)
  exact ⟨n, W, hW, A', i', B', j', L, R, hcover, hσ, ⟨hi, hAs, hAc⟩,
    fun m => ⟨hj m, hBs m, hBc m⟩, fun m => ⟨hL m, hp m, ha m⟩,
    fun M hM => isZero_of_derived_openSections hW hcover hi hj L hL hM⟩

end DerivedGeometry.SmoothCrystals

end
