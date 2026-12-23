import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.AdjointFibrant
import Canon.Lemmas.Algebra.SimplicialModules.Grothendieck
import Canon.Lemmas.DerivedGeometry.SimplicialModules.SemilinearComplexes
import Canon.Lemmas.InfinityCat.DerivedRectification.Functor
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactAdjunction
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems

/-!
# Coinduction of complexes of simplicial modules

Restriction of presheaves of modules along a map of presheaves of rings is computed at each
object, so it preserves colimits, and for simplicial rings the special adjoint functor theorem
gives it a right adjoint.  Degree by degree this gives a right adjoint of restriction of complexes
along a map of simplicial algebras, which preserves quasi-isomorphisms of fibrant complexes.

## Main results

* `SimplicialDifferential.isLeftAdjoint_restrictScalars`.
* `DerivedGeometry.SimplicialModuleTuple.exists_rightAdjoint_restrictComplex`.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial InfinityCat

noncomputable section

namespace SimplicialDifferential

variable {R S : SimplexCategoryᵒᵖ ⥤ RingCat.{u}} (α : R ⟶ S)

/-- Restriction of modules over simplicial rings preserves small colimits. -/
theorem preservesColimits_restrictScalars :
    PreservesColimitsOfSize.{u, u} (PresheafOfModules.restrictScalars.{u} α) :=
  ⟨fun {_} _ => ⟨fun {_} => ⟨fun hc => ⟨
    PresheafOfModules.evaluationJointlyReflectsColimits _ _ fun X =>
      isColimitOfPreserves (ModuleCat.restrictScalars (α.app X).hom)
        (isColimitOfPreserves (PresheafOfModules.evaluation S X) hc)⟩⟩⟩⟩

/-- **Restriction of modules over simplicial rings has a right adjoint.** -/
theorem isLeftAdjoint_restrictScalars :
    (PresheafOfModules.restrictScalars.{u} α).IsLeftAdjoint := by
  have := isGrothendieckAbelian S
  have := preservesColimits_restrictScalars α
  exact isLeftAdjoint_of_preservesColimits_of_isSeparating (isSeparating_freeSimplex S) _

/-- Restriction of modules over simplicial rings preserves monomorphisms. -/
theorem preservesMonomorphisms_restrictScalars :
    (PresheafOfModules.restrictScalars.{u} α).PreservesMonomorphisms :=
  ⟨fun f _ => (PresheafOfModules.toPresheaf R).mono_of_mono_map
    (show Mono ((PresheafOfModules.toPresheaf S).map f) from inferInstance)⟩

end SimplicialDifferential

namespace DerivedGeometry.SimplicialModuleTuple

open SimplicialDifferential

variable {k : Type u} [CommRing k] {A B : SimplicialObject (CommAlgCat.{u} k)} (φ : A ⟶ B)

/-- **Coinduction**: restriction of complexes along a map of simplicial algebras has a right
adjoint, which takes quasi-isomorphisms of fibrant complexes to quasi-isomorphisms. -/
theorem exists_rightAdjoint_restrictComplex :
    ∃ (r : ModuleComplex (algebraRing A) ⥤ ModuleComplex (algebraRing B))
      (_ : restrictComplex φ ⊣ r), ∀ ⦃K L : ModuleComplex (algebraRing A)⦄ (f : K ⟶ L),
        IsFibrantComplex _ K → IsFibrantComplex _ L → QuasiIso f → QuasiIso (r.map f) := by
  let PA := PresheafOfModules.{u} (algebraRing A ⋙ forget₂ CommRingCat RingCat)
  let PB := PresheafOfModules.{u} (algebraRing B ⋙ forget₂ CommRingCat RingCat)
  have : IsGrothendieckAbelian.{u} PA := isGrothendieckAbelian _
  have := isLeftAdjoint_restrictScalars (ringHomOf φ)
  have := preservesMonomorphisms_restrictScalars (ringHomOf φ)
  let l : PB ⥤ PA := PresheafOfModules.restrictScalars (ringHomOf φ)
  let adj : l ⊣ l.rightAdjoint := Adjunction.ofIsLeftAdjoint l
  have : l.rightAdjoint.Additive := adj.right_adjoint_additive
  let eA := ChainComplex.cochainComplexEquivalence PA
  let eB := ChainComplex.cochainComplexEquivalence PB
  let θ : eB.functor ⋙ l.mapHomologicalComplex (ComplexShape.up ℤ) ≅
      restrictComplex φ ⋙ eA.functor :=
    NatIso.ofComponents fun K => HomologicalComplex.Hom.isoOfComponents fun _ => Iso.refl _
  let adj' : restrictComplex φ ⊣
      eA.functor ⋙ l.rightAdjoint.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ eB.inverse :=
    ((eB.toAdjunction.comp adj.mapComplexes).comp eA.symm.toAdjunction).ofNatIsoLeft
      (Functor.isoWhiskerRight θ eA.inverse ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (restrictComplex φ) eA.unitIso.symm ≪≫ Functor.rightUnitor _)
  refine ⟨_, adj', fun K L f hK hL hf => ?_⟩
  have : (l.mapHomologicalComplex (ComplexShape.up ℤ)).PreservesMonomorphisms :=
    ⟨fun g _ => HomologicalComplex.mono_of_mono_f _ fun n => l.map_mono (g.f n)⟩
  let : HasDerivedCategory.{u + 1} PB := HasDerivedCategory.standard PB
  obtain ⟨hK₁, hK₂⟩ := (isFibrantComplex_iff_isKInjective K).1 hK
  obtain ⟨hL₁, hL₂⟩ := (isFibrantComplex_iff_isKInjective L).1 hL
  have : QuasiIso (eA.functor.map f) := (quasiIso_cochainComplexEquivalence_functor_map_iff f).2 hf
  have := CochainComplex.quasiIso_map_rightAdjoint.{u} adj.mapComplexes hK₂ hL₂
    (eA.functor.map f)
  exact DerivedRectification.quasiIso_inverse_map _

end DerivedGeometry.SimplicialModuleTuple

end
