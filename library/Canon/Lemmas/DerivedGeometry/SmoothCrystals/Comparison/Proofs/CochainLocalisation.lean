import Canon.Bridge.Proofs.InfinityCat.DerivedColimit.Cocomplete
import Canon.Bridge.Proofs.InfinityCat.DerivedStable.Stable
import Canon.InfinityCat.DerivedCategory.Proofs.LocalizationClause
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.UniversalModels
import Canon.Lemmas.InfinityCat.DerivedCategory.LocallySmall
import Canon.Lemmas.InfinityCat.HomotopyLocallySmall
import Canon.Lemmas.InfinityCat.LocalizationBridgeConverse
import Canon.Lemmas.InfinityCat.LocalizationEquivalence
import Canon.Lemmas.InfinityCat.LocalizationInverse
import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# The localisation of cochain complexes

Reindexing identifies cochain complexes with chain complexes, so the localisation of cochain
complexes of a Grothendieck abelian category, for example modules, at quasi-isomorphisms is
equivalent to the derived infinity-category: it is stable, cocomplete and has small sets of
homotopy classes of maps.

## Main results

* `InfinityCat.exists_stable_cocomplete_localisation_of_isGrothendieckAbelian`;
* `InfinityCat.exists_stable_cocomplete_localisation`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat CobordismGeneral.Localisation

namespace InfinityCat

/-- An endofunctor with a map to the identity in a class is the identity after localising. -/
theorem natEquiv_nerveMap_comp_of_app_id {A : Type (u + 1)} [Category.{u} A] {L : SSet.{u + 1}}
    [Quasicategory L] {j : nerve A ⟶ L} {T : MorphismProperty A}
    (hj : ∀ e, nerveEdges T e → L.IsInvertibleEdge (j.app _ e)) {F : A ⥤ A} (η : F ⟶ 𝟭 A)
    (hη : ∀ a, T (η.app a)) : NatEquiv (nerveMap F ≫ j) j := by
  have h := natEquiv_nerveMap_comp_of_app hj η hη
  rwa [show nerveMap (𝟭 A) = 𝟙 (nerve A) from rfl, Category.id_comp] at h

/-- The localisation of cochain complexes of a Grothendieck abelian category at quasi-isomorphisms
is stable, cocomplete and locally small up to homotopy. -/
theorem exists_stable_cocomplete_localisation_of_isGrothendieckAbelian (A : Type (u + 1))
    [Category.{u} A] [Abelian A] [IsGrothendieckAbelian.{u} A] :
    ∃ (LA : SSet.{u + 1}) (i : nerve (CochainComplex A ℤ) ⟶ LA)
      (_ : Quasicategory LA),
      IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso A
        (ComplexShape.up ℤ))) i ∧
        IsStableCategory LA ∧ SSet.IsCocomplete.{u} LA ∧
        LocallySmall.{u} (hoFunctor.obj LA) := by
  obtain ⟨q, hq, -⟩ := exists_isLocalization_derivedInfinityCategory.{u} A
  obtain ⟨LA, i, hLA, hi⟩ := InfinityCat.exists_isLocalizationAt (nerveEdges
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)))
  let E := ChainComplex.cochainComplexEquivalence A
  have hq' : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso A
      (ComplexShape.down ℤ))) q := isLocalizationAt_mem_of_isLocalization hq
  obtain ⟨e, he, -⟩ := exists_isEquivalence_of_inverse_functors hi hq' E.inverse E.functor
    (fun _ _ f (_ : QuasiIso f) => quasiIso_cochainComplexEquivalence_inverse_map f)
    (fun _ _ f hf => (quasiIso_cochainComplexEquivalence_functor_map_iff f).2 hf)
    (natEquiv_nerveMap_comp_of_app_id hi.1 E.counitIso.hom
      fun K => (inferInstance : QuasiIso (E.counitIso.hom.app K)))
    (natEquiv_nerveMap_comp_of_app_id hq'.1 E.unitIso.inv
      fun K => (inferInstance : QuasiIso (E.unitIso.inv.app K)))
  refine ⟨derivedInfinityCategory A, i ≫ e, inferInstance,
    isLocalizationAt_comp_of_isEquivalence hi he, isStableCategory_derivedInfinityCategory A,
    isCocomplete_derivedInfinityCategory A, ⟨fun X Y => ?_⟩⟩
  obtain ⟨a, rfl⟩ := Truncated.HomotopyCategory.mk_surjective
    (V := (truncation 2).obj (derivedInfinityCategory A)) X
  obtain ⟨b, rfl⟩ := Truncated.HomotopyCategory.mk_surjective
    (V := (truncation 2).obj (derivedInfinityCategory A)) Y
  exact (hasSmallFillers_of_locallySmall fun x y =>
    ⟨_, small_homSpace_derived x y, 𝟙 _, isWeakEquivalence_of_isIso _⟩).small_hom a b

/-- The localisation of cochain complexes of modules at quasi-isomorphisms is stable, cocomplete
and locally small up to homotopy. -/
theorem exists_stable_cocomplete_localisation (S : Type u) [Ring S] :
    ∃ (LA : SSet.{u + 1}) (i : nerve (CochainComplex (ModuleCat.{u} S) ℤ) ⟶ LA)
      (_ : Quasicategory LA),
      IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso (ModuleCat.{u} S)
        (ComplexShape.up ℤ))) i ∧
        IsStableCategory LA ∧ SSet.IsCocomplete.{u} LA ∧
        LocallySmall.{u} (hoFunctor.obj LA) :=
  exists_stable_cocomplete_localisation_of_isGrothendieckAbelian (ModuleCat.{u} S)

end InfinityCat

end
