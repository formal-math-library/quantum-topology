import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Adjunctions from invertible zigzags

When both zigzags of a unit and a counit in a bicategory are invertible, an invertible change of
the unit makes both triangle identities hold.

* `CobordismLurie.DualizablePart.exists_adjunction_of_isIso_zigzag`
-/

universe w v u

open CategoryTheory Bicategory

namespace CobordismLurie.DualizablePart

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- Two right zigzags with one counit compose to one with a left zigzag in the middle. -/
theorem rightZigzag_comp_rightZigzag (η₁ η₂ : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    rightZigzag η₁ ε ⊗≫ rightZigzag η₂ ε =
      g ◁ η₂ ⊗≫ g ◁ leftZigzag η₁ ε ▷ g ⊗≫ ε ▷ g := by
  dsimp only [rightZigzag]
  calc
    _ = g ◁ η₁ ⊗≫ ((ε ▷ g ▷ 𝟙 a) ≫ (𝟙 b ≫ g) ◁ η₂) ⊗≫ ε ▷ g := by
      bicategory
    _ = 𝟙 _ ⊗≫ g ◁ (η₁ ▷ 𝟙 a ≫ (f ≫ g) ◁ η₂) ⊗≫ (ε ▷ (g ≫ f) ≫ 𝟙 b ◁ ε) ▷ g ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by
      rw [← whisker_exchange, ← whisker_exchange, leftZigzag]; bicategory

/-- A change of the unit after the first arrow changes the left zigzag after it. -/
theorem leftZigzag_comp_whiskerRight (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) (φ : f ⟶ f) :
    leftZigzag (η ≫ φ ▷ g) ε = leftZigzag η ε ≫ φ ▷ 𝟙 b := by
  dsimp only [leftZigzag]
  calc
    _ = 𝟙 _ ⊗≫ η ▷ f ⊗≫ (φ ▷ (g ≫ f) ≫ f ◁ ε) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- **An adjunction from invertible zigzags**, with the unit changed by an isomorphism and the
counit unchanged. -/
theorem exists_adjunction_of_isIso_zigzag (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b)
    [IsIso (leftZigzag η ε)] [IsIso (rightZigzag η ε)] :
    ∃ (adj : Bicategory.Adjunction f g) (e : f ≫ g ≅ f ≫ g),
      adj.unit = η ≫ e.hom ∧ adj.counit = ε := by
  let φ : f ≅ f := (ρ_ f).symm ≪≫ (asIso (leftZigzag η ε)).symm ≪≫ λ_ f
  have hl : leftZigzag (η ≫ φ.hom ▷ g) ε = (λ_ f).hom ≫ (ρ_ f).inv := by
    rw [leftZigzag_comp_whiskerRight, whiskerRight_id]
    simp [φ]
  refine ⟨⟨η ≫ φ.hom ▷ g, ε, hl, ?_⟩, whiskerRightIso φ g, rfl, rfl⟩
  rw [← cancel_mono ((λ_ g).hom ≫ (ρ_ g).inv ≫ rightZigzag η ε)]
  calc
    _ = rightZigzag (η ≫ φ.hom ▷ g) ε ⊗≫ rightZigzag η ε := by simp [bicategoricalComp]
    _ = rightZigzag η ε := by
      rw [rightZigzag_comp_rightZigzag, hl]
      simp [rightZigzag, bicategoricalComp]
    _ = _ := by simp

end CobordismLurie.DualizablePart
