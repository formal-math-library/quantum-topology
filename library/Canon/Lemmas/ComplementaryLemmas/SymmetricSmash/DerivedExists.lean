import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Derived
import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.FlatLifting
import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.FreeAction
import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Resolution
import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Stable
import Canon.Lemmas.CategoryTheory.Localization.LeftDerivedOfResolution
import Canon.Lemmas.HigherCat.CoherentExhaust

/-!
# The derived smash product of symmetric spectra exists

The smash product of symmetric spectra of simplicial sets has a total left derived functor with
respect to the stable equivalences. Its comparison with the smash product is an isomorphism when one
factor is flat.

## Main definitions

* `ComplementaryLemmas.SymmetricSmash.derivedSmashProduct`

## Main statements

* `ComplementaryLemmas.SymmetricSmash.isIso_counit_derivedSmashProduct`
-/

universe u

open CategoryTheory Limits
open SSet.SymmetricSpectrum

noncomputable section

namespace ComplementaryLemmas.SymmetricSmash

variable {A B X X' Y Y' Z E : SSet.SymmetricSpectrum.{u}}

/-! ### Stable equivalences -/

/-- Restriction of homotopy classes along a morphism. -/
def pull (f : X ⟶ Y) (E : SSet.SymmetricSpectrum.{u}) (c : HomotopyClasses Y E) :
    HomotopyClasses X E :=
  Quot.map (fun g => f ≫ g) (fun a b H => by
    obtain ⟨h, rfl, rfl⟩ := nonempty_homotopy_iff.1 H
    exact nonempty_homotopy_iff.2 ⟨f ≫ h, rfl, rfl⟩) c

/-- Stable equivalences are the morphisms along which restriction of homotopy classes is
bijective. -/
theorem isStableEquivalence_iff {f : X ⟶ Y} : IsStableEquivalence f ↔
    ∀ E : SSet.SymmetricSpectrum.{u}, IsInjective E → IsOmegaSpectrum E →
      Function.Bijective (pull f E) := by
  refine forall_congr' fun E => forall_congr' fun _ => forall_congr' fun _ => ?_
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun b b' h => ?_, fun a => ?_⟩
    · induction b using Quot.ind with | mk b =>
      induction b' using Quot.ind with | mk b' =>
      exact h₂ b b' h
    · induction a using Quot.ind with | mk a =>
      obtain ⟨b, hb⟩ := h₁ a
      exact ⟨Quot.mk _ b, hb⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun a => ?_, fun b b' h => h₁ h⟩
    obtain ⟨b, hb⟩ := h₂ (Quot.mk _ a)
    induction b using Quot.ind with | mk b =>
    exact ⟨b, hb⟩

/-- Restriction along a composite. -/
theorem pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) (E : SSet.SymmetricSpectrum.{u}) :
    pull (f ≫ g) E = pull f E ∘ pull g E := by
  funext c
  induction c using Quot.ind with | mk c =>
  rfl

/-- Stable equivalences compose. -/
theorem isStableEquivalence_comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsStableEquivalence f)
    (hg : IsStableEquivalence g) : IsStableEquivalence (f ≫ g) := by
  rw [isStableEquivalence_iff] at hf hg ⊢
  intro E h h'
  rw [pull_comp]
  exact (hf E h h').comp (hg E h h')

/-- If `g` and `f ≫ g` are stable equivalences, so is `f`. -/
theorem isStableEquivalence_of_postcomp {f : X ⟶ Y} {g : Y ⟶ Z} (hg : IsStableEquivalence g)
    (hfg : IsStableEquivalence (f ≫ g)) : IsStableEquivalence f := by
  rw [isStableEquivalence_iff] at hfg hg ⊢
  intro E h h'
  have := hfg E h h'
  rw [pull_comp] at this
  exact (Function.Bijective.of_comp_iff _ (hg E h h')).1 this

/-- Isomorphisms are stable equivalences. -/
theorem isStableEquivalence_of_isIso (f : X ⟶ Y) [IsIso f] : IsStableEquivalence f :=
  isStableEquivalence_of_level f fun _ => (SSet.Ulift.isWeakEquivalence_iff_higherCat _).2
    (HigherCat.isWeakEquivalence_of_isIso _)

/-! ### Smash products of stable equivalences -/

/-- Flat spectra lift equivariantly. -/
theorem hasEquivariantLifts_of_isFlat (hA : IsFlat A) : HasEquivariantLifts A :=
  fun _ _ p hp f => exists_lift_of_isFlat hA p hp f

/-- Resolutions lift equivariantly. -/
theorem hasEquivariantLifts_resolution (X : SSet.SymmetricSpectrum.{u}) :
    HasEquivariantLifts (resolution.obj X) :=
  fun _ _ p hp f => isProjective_resolution X p (levelTrivialFibrations_of_equivariant hp) f

/-- The map from the resolution is a stable equivalence. -/
theorem isStableEquivalence_resolutionMap (X : SSet.SymmetricSpectrum.{u}) :
    IsStableEquivalence (resolutionMap.app X) :=
  isStableEquivalence_of_level _ fun n => (SSet.Ulift.isWeakEquivalence_iff_higherCat _).2
    (HigherCat.isWeakEquivalence_of_rlp_monomorphisms (levelTrivialFibrations_resolutionMap X n))

/-- Resolution preserves stable equivalences. -/
theorem isStableEquivalence_resolution_map {f : X ⟶ Y} (hf : IsStableEquivalence f) :
    IsStableEquivalence (resolution.map f) :=
  isStableEquivalence_of_postcomp (isStableEquivalence_resolutionMap Y) (by
    rw [resolutionMap.naturality]
    exact isStableEquivalence_comp (isStableEquivalence_resolutionMap X) hf)

/-- Smashing on the right preserves stable equivalences. -/
theorem isStableEquivalence_smashWhiskerRight (hA : HasEquivariantLifts A) {f : X ⟶ Y}
    (hf : IsStableEquivalence f) : IsStableEquivalence (smashWhiskerRight f A) := by
  have : IsIso (symmetryHom Y A) := ⟨symmetryHom A Y, symmetryHom_comp Y A, symmetryHom_comp A Y⟩
  have : IsIso (symmetryHom X A) := ⟨symmetryHom A X, symmetryHom_comp X A, symmetryHom_comp A X⟩
  refine isStableEquivalence_of_postcomp (isStableEquivalence_of_isIso (symmetryHom Y A)) ?_
  rw [smashWhiskerRight_symmetryHom]
  exact isStableEquivalence_comp (isStableEquivalence_of_isIso _)
    (isStableEquivalence_smashWhiskerLeft hA hf)

/-- A smash product of two stable equivalences is one if it is composed of smash products with
spectra that lift equivariantly. -/
theorem isStableEquivalence_smash {f : X ⟶ X'} {g : Y ⟶ Y'} (hf : IsStableEquivalence f)
    (hg : IsStableEquivalence g) (h : HasEquivariantLifts Y ∧ HasEquivariantLifts X' ∨
      HasEquivariantLifts X ∧ HasEquivariantLifts Y') :
    IsStableEquivalence (smashWhiskerRight f Y ≫ smashWhiskerLeft X' g) := by
  obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := h
  · exact isStableEquivalence_comp (isStableEquivalence_smashWhiskerRight h₁ hf)
      (isStableEquivalence_smashWhiskerLeft h₂ hg)
  · rw [← smashWhisker_exchange]
    exact isStableEquivalence_comp (isStableEquivalence_smashWhiskerLeft h₁ hg)
      (isStableEquivalence_smashWhiskerRight h₂ hf)

/-! ### The derived functor -/

/-- Resolution of both factors. -/
def resolutionPair : resolution.{u}.prod resolution.{u} ⟶ 𝟭 _ where
  app X := (resolutionMap.app X.1, resolutionMap.app X.2)
  naturality _ _ f := Prod.ext (resolutionMap.naturality f.1) (resolutionMap.naturality f.2)

variable {D : Type*} [Category* D] (L : SSet.SymmetricSpectrum.{u} ⥤ D)

/-- The smash product, as a functor of pairs with values in a localization. -/
abbrev smashLocalized : SSet.SymmetricSpectrum.{u} × SSet.SymmetricSpectrum.{u} ⥤ D :=
  Functor.uncurry.obj smashFunctor.{u} ⋙ L

variable [L.IsLocalization stableEquivalences]

/-- Smash products of two stable equivalences become isomorphisms if they are composed of smash
products with spectra that lift equivariantly. -/
theorem isIso_smashLocalized_map {X Y : SSet.SymmetricSpectrum.{u} × SSet.SymmetricSpectrum.{u}}
    (f : X ⟶ Y) (h₁ : IsStableEquivalence f.1) (h₂ : IsStableEquivalence f.2)
    (h : HasEquivariantLifts X.2 ∧ HasEquivariantLifts Y.1 ∨
      HasEquivariantLifts X.1 ∧ HasEquivariantLifts Y.2) : IsIso ((smashLocalized L).map f) :=
  Localization.inverts L stableEquivalences _ (isStableEquivalence_smash h₁ h₂ h)

/-- The smash product of resolutions inverts stable equivalences. -/
theorem isInvertedBy_resolution : (stableEquivalences.{u}.prod stableEquivalences).IsInvertedBy
    (resolution.{u}.prod resolution.{u} ⋙ smashLocalized L) :=
  fun _ _ _ hf => isIso_smashLocalized_map L _ (isStableEquivalence_resolution_map hf.1)
    (isStableEquivalence_resolution_map hf.2)
    (.inl ⟨hasEquivariantLifts_resolution _, hasEquivariantLifts_resolution _⟩)

/-- **The derived smash product**: the smash product of resolutions. -/
def derivedSmashProduct :
    HomotopicalAlgebra.DerivedSmashProduct L stableEquivalences smashFunctor.{u} where
  functor := Localization.lift _ (isInvertedBy_resolution L) (L.prod L)
  counit := (Localization.fac _ (isInvertedBy_resolution L) (L.prod L)).hom ≫
    Functor.whiskerRight resolutionPair (smashLocalized L)
  isLeftDerivedFunctor := Functor.isLeftDerivedFunctor_of_resolution (L.prod L)
    (stableEquivalences.prod stableEquivalences) resolutionPair
    (fun X => ⟨isStableEquivalence_resolutionMap X.1, isStableEquivalence_resolutionMap X.2⟩)
    (fun _ => isIso_smashLocalized_map L _ (isStableEquivalence_resolutionMap _)
      (isStableEquivalence_resolutionMap _)
      (.inl ⟨hasEquivariantLifts_resolution _, hasEquivariantLifts_resolution _⟩)) _ _

/-- The comparison of the derived smash product with the smash product is an isomorphism when one
factor is flat. -/
theorem isIso_counit_derivedSmashProduct (A B : SSet.SymmetricSpectrum.{u})
    (h : IsFlat A ∨ IsFlat B) : IsIso ((derivedSmashProduct L).counit.app (A, B)) := by
  have : IsIso ((smashLocalized L).map (resolutionPair.app (A, B))) :=
    isIso_smashLocalized_map L _ (isStableEquivalence_resolutionMap A)
      (isStableEquivalence_resolutionMap B)
      (h.imp (fun h => ⟨hasEquivariantLifts_resolution B, hasEquivariantLifts_of_isFlat h⟩)
        (fun h => ⟨hasEquivariantLifts_resolution A, hasEquivariantLifts_of_isFlat h⟩))
  exact IsIso.comp_isIso' ((Localization.fac _ (isInvertedBy_resolution L) (L.prod L)).app
    (A, B)).isIso_hom this

end ComplementaryLemmas.SymmetricSmash
