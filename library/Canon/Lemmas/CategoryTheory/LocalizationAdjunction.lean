import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Localization.LocalizerMorphism

/-!
# Localizations and adjunctions

A left adjoint followed by a localization is a localization when the counit becomes an isomorphism.

## Main results

* `CategoryTheory.Adjunction.isLocalization_comp`: such a composite is a localization.
-/

namespace CategoryTheory

open CategoryTheory.Functor Localization

/-- Two functors that are inverse to each other up to maps `𝟭 ⟶ F ⋙ G` and `G ⋙ F ⟶ 𝟭` that become
isomorphisms induce an equivalence of the localizations. -/
theorem LocalizerMorphism.isLocalizedEquivalence_of_unit_of_counit {C D : Type*} [Category* C]
    [Category* D] {W₁ : MorphismProperty C} {W₂ : MorphismProperty D} (Φ : LocalizerMorphism W₁ W₂)
    (Ψ : LocalizerMorphism W₂ W₁) (η : 𝟭 C ⟶ Φ.functor ⋙ Ψ.functor)
    (ε : Ψ.functor ⋙ Φ.functor ⟶ 𝟭 D) (hη : ∀ X, W₁ (η.app X)) (hε : ∀ Y, W₂ (ε.app Y)) :
    Φ.IsLocalizedEquivalence where
  isEquivalence := by
    have : IsIso (whiskerRight η W₁.Q) := by
      rw [NatTrans.isIso_iff_isIso_app]
      exact fun _ => Localization.inverts W₁.Q W₁ _ (hη _)
    have : IsIso (whiskerRight ε W₂.Q) := by
      rw [NatTrans.isIso_iff_isIso_app]
      exact fun _ => Localization.inverts W₂.Q W₂ _ (hε _)
    exact (Localization.equivalence W₁.Q W₁ W₂.Q W₂ (Φ.functor ⋙ W₂.Q)
      (Φ.localizedFunctor W₁.Q W₂.Q) (Ψ.functor ⋙ W₁.Q) (Ψ.localizedFunctor W₂.Q W₁.Q)
      (associator _ _ _ ≪≫ isoWhiskerLeft _ (CatCommSq.iso Ψ.functor W₂.Q W₁.Q _).symm ≪≫
        (associator _ _ _).symm ≪≫ (asIso (whiskerRight η W₁.Q)).symm ≪≫ leftUnitor _)
      (associator _ _ _ ≪≫ isoWhiskerLeft _ (CatCommSq.iso Φ.functor W₁.Q W₂.Q _).symm ≪≫
        (associator _ _ _).symm ≪≫ asIso (whiskerRight ε W₂.Q) ≪≫
          leftUnitor _)).isEquivalence_functor

/-- **A left adjoint followed by a localization is a localization**, at the maps that it inverts, if
the localization inverts the counit. -/
theorem Adjunction.isLocalization_comp {C D H : Type*} [Category* C] [Category* D] [Category* H]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (Q : D ⥤ H)
    [Q.IsLocalization ((MorphismProperty.isomorphisms H).inverseImage Q)]
    (h : ∀ Y, IsIso (Q.map (adj.counit.app Y))) :
    (L ⋙ Q).IsLocalization ((MorphismProperty.isomorphisms H).inverseImage (L ⋙ Q)) := by
  let Φ : LocalizerMorphism ((MorphismProperty.isomorphisms H).inverseImage (L ⋙ Q))
    ((MorphismProperty.isomorphisms H).inverseImage Q) := ⟨L, fun _ _ _ hf => hf⟩
  let ε : ∀ Y, L.obj (R.obj Y) ⟶ Y := fun Y => adj.counit.app Y
  have hε : ∀ Y, IsIso (Q.map (ε Y)) := h
  have hR : ∀ ⦃X Y⦄ (f : X ⟶ Y), IsIso (Q.map f) → IsIso (Q.map (L.map (R.map f))) := by
    intro X Y f hf
    have e : Q.map (L.map (R.map f)) ≫ Q.map (ε Y) = Q.map (ε X) ≫ Q.map f := by
      rw [← Q.map_comp, ← Q.map_comp]
      exact congrArg Q.map (adj.counit_naturality f)
    exact IsIso.of_isIso_fac_right e
  have hL : ∀ X, IsIso (Q.map (L.map (adj.unit.app X))) := fun X => by
    let η : X ⟶ R.obj (L.obj X) := adj.unit.app X
    have e : Q.map (L.map η) ≫ Q.map (ε (L.obj X)) = 𝟙 _ := by
      rw [← Q.map_comp, ← Q.map_id]
      exact congrArg Q.map (adj.left_triangle_components X)
    exact IsIso.of_isIso_fac_right (hh := IsIso.id _) e
  have : Φ.IsLocalizedEquivalence :=
    Φ.isLocalizedEquivalence_of_unit_of_counit ⟨R, hR⟩ adj.unit adj.counit hL h
  exact LocalizerMorphism.IsLocalizedEquivalence.isLocalization Φ Q

end CategoryTheory
