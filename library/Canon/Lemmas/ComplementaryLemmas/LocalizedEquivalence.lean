/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Localization/LocalizerMorphism.lean
  Copyright (c) 2023 Joël Riou. Authors: Joël Riou
-/
/-
Functors that induce equivalences of localisations.
-/
import Mathlib.CategoryTheory.Localization.HomEquiv
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# Functors that induce equivalences of localisations

Criteria for a functor to induce an equivalence of localisations, and the effect of such a functor
on the monoids of maps to a monoid object.

## Main results

* `ComplementaryLemmas.LocalizedEquivalence.isLocalizedEquivalence_of_natTrans`: it suffices that there is
  an inverse up to natural maps that become invertible.
* `ComplementaryLemmas.LocalizedEquivalence.homMulEquiv`: the monoids of maps to a monoid object do not
  change.
-/

open CategoryTheory

namespace ComplementaryLemmas.LocalizedEquivalence

section Criteria

variable {T₁ T₂ T₃ : Type*} [Category* T₁] [Category* T₂] [Category* T₃] {W₁ : MorphismProperty T₁}
  {W₂ : MorphismProperty T₂} {W₃ : MorphismProperty T₃}

/-- A functor induces an equivalence of the localisations if it has an inverse up to natural maps in
the given classes. -/
theorem isLocalizedEquivalence_of_natTrans (Φ : LocalizerMorphism W₁ W₂)
    {Ψ : LocalizerMorphism W₂ W₁} (α : 𝟭 T₁ ⟶ Φ.functor ⋙ Ψ.functor)
    (β : Ψ.functor ⋙ Φ.functor ⟶ 𝟭 T₂) (hα : ∀ X, W₁ (α.app X)) (hβ : ∀ Y, W₂ (β.app Y)) :
    Ψ.IsLocalizedEquivalence where
  isEquivalence := by
    have : IsIso (Functor.whiskerRight α W₁.Q) := by
      rw [NatTrans.isIso_iff_isIso_app]
      exact fun _ => Localization.inverts W₁.Q W₁ _ (hα _)
    have : IsIso (Functor.whiskerRight β W₂.Q) := by
      rw [NatTrans.isIso_iff_isIso_app]
      exact fun _ => Localization.inverts W₂.Q W₂ _ (hβ _)
    refine (Localization.equivalence W₁.Q W₁ W₂.Q W₂ (Φ.functor ⋙ W₂.Q)
      (Φ.localizedFunctor W₁.Q W₂.Q) (Ψ.functor ⋙ W₁.Q) (Ψ.localizedFunctor W₂.Q W₁.Q)
      ?_ ?_).isEquivalence_inverse
    · exact Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (CatCommSq.iso Ψ.functor W₂.Q W₁.Q _).symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
        (asIso (Functor.whiskerRight α W₁.Q)).symm ≪≫ Functor.leftUnitor _
    · exact Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (CatCommSq.iso Φ.functor W₁.Q W₂.Q _).symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
        asIso (Functor.whiskerRight β W₂.Q) ≪≫ Functor.leftUnitor _

/-- If a composite and its first factor induce equivalences of the localisations, then so does the
second factor. -/
theorem isLocalizedEquivalence_of_comp (Φ : LocalizerMorphism W₁ W₂) (Ψ : LocalizerMorphism W₂ W₃)
    [Φ.IsLocalizedEquivalence] [(Φ.comp Ψ).IsLocalizedEquivalence] : Ψ.IsLocalizedEquivalence where
  isEquivalence := by
    let G := Φ.localizedFunctor W₁.Q W₂.Q
    let H := Ψ.localizedFunctor W₂.Q W₃.Q
    let : CatCommSq (Φ.comp Ψ).functor W₁.Q W₃.Q (G ⋙ H) :=
      CatCommSq.hComp Φ.functor Ψ.functor W₁.Q W₂.Q W₃.Q G H
    have := (Φ.comp Ψ).isEquivalence W₁.Q W₃.Q (G ⋙ H)
    exact Functor.isEquivalence_of_comp_left G H

/-- A functor isomorphic to one that induces an equivalence of the localisations induces one,
too. -/
theorem isLocalizedEquivalence_of_iso {Φ Ψ : LocalizerMorphism W₁ W₂} (e : Φ.functor ≅ Ψ.functor)
    [Φ.IsLocalizedEquivalence] : Ψ.IsLocalizedEquivalence :=
  have : (Ψ.functor ⋙ W₂.Q).IsLocalization W₁ := .of_iso _ (Functor.isoWhiskerRight e _)
  .of_isLocalization_of_isLocalization _ W₂.Q

end Criteria

section Monoids

open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped Obj

variable {T E : Type*} [Category* T] [Category* E] [CartesianMonoidalCategory T]
  [CartesianMonoidalCategory E] (L : T ⥤ E) [L.Monoidal] {X : T} [MonObj X] {B : E}

/-- The product of two maps to the image of a monoid object. -/
theorem mul_eq_comp_map_mul {f g : B ⟶ L.obj X} (k : B ⟶ L.obj (X ⊗ X))
    (hf : k ≫ L.map (fst X X) = f) (hg : k ≫ L.map (snd X X) = g) : f * g = k ≫ L.map μ := by
  have : lift f g ≫ Functor.LaxMonoidal.μ L X X = k := by
    rw [← cancel_mono (Functor.Monoidal.μIso L X X).inv]
    apply CartesianMonoidalCategory.hom_ext <;> simp [hf, hg]
  rw [Hom.mul_def, Functor.obj.μ_def, reassoc_of% this]

variable {T' E' : Type*} [Category* T'] [Category* E'] [CartesianMonoidalCategory T']
  [CartesianMonoidalCategory E'] {W : MorphismProperty T} {W' : MorphismProperty T'}
  (Φ : LocalizerMorphism W W') [Φ.IsLocalizedEquivalence] [Φ.functor.Monoidal] (L' : T' ⥤ E')
  [L'.Monoidal] [L.IsLocalization W] [L'.IsLocalization W']

/-- A functor that respects products and induces an equivalence of the localisations induces
isomorphisms of the monoids of maps to a monoid object. -/
noncomputable def homMulEquiv (A : T) (X : T) [MonObj X] :
    (L.obj A ⟶ L.obj X) ≃* (L'.obj (Φ.functor.obj A) ⟶ L'.obj (Φ.functor.obj X)) where
  toEquiv := Localization.homEquiv W L (Φ.functor ⋙ L')
  map_mul' f g := by
    let k := lift f g ≫ Functor.LaxMonoidal.μ L X X
    have h₁ : k ≫ L.map (fst X X) = f := by simp [k]
    have h₂ : k ≫ L.map (snd X X) = g := by simp [k]
    let e {A B : T} := Localization.homEquiv W L (Φ.functor ⋙ L') (X := A) (Y := B)
    have h (p : X ⊗ X ⟶ X) : e k ≫ L'.map (Φ.functor.map p) = e (k ≫ L.map p) := by
      simp only [e]
      rw [Localization.homEquiv_comp, Localization.homEquiv_map, Functor.comp_map]
    let k' := e k ≫ L'.map (Functor.OplaxMonoidal.δ Φ.functor X X)
    have h' (p : Φ.functor.obj X ⊗ Φ.functor.obj X ⟶ Φ.functor.obj X) :
        k' ≫ L'.map p = e k ≫ L'.map (Functor.OplaxMonoidal.δ Φ.functor X X ≫ p) := by
      rw [Functor.map_comp]
      exact Category.assoc _ _ _
    have h₃ : k' ≫ L'.map (fst _ _) = e f := by
      rw [h', Functor.OplaxMonoidal.δ_fst, h, h₁]
    have h₄ : k' ≫ L'.map (snd _ _) = e g := by
      rw [h', Functor.OplaxMonoidal.δ_snd, h, h₂]
    have h₅ : k' ≫ L'.map μ = e (f * g) := by
      rw [h', Functor.obj.μ_def, Functor.Monoidal.δ_μ_assoc, h, mul_eq_comp_map_mul L k h₁ h₂]
    exact (mul_eq_comp_map_mul L' k' h₃ h₄ |>.trans h₅).symm

end Monoids

end ComplementaryLemmas.LocalizedEquivalence
