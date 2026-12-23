import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Duality from a pairing that represents homomorphisms

A pairing `e : Y ⊗ X ⟶ 𝟙` in a monoidal category transposes maps `A ⟶ X ⊗ W` to maps
`Y ⊗ A ⟶ W`.  It is the evaluation of an exact pairing as soon as two of these transpositions
behave well: one transpose is surjective, which gives the coevaluation and the first zig-zag,
and one is injective, which gives the second zig-zag.  In a closed category this is the criterion
that the canonical map from `X ⊗ W` to the maps out of `Y` is invertible.

## Main definitions

* `CategoryTheory.pairingTranspose e`: the transposition along a pairing from the left.
* `CategoryTheory.pairingTransposeRight e`: the transposition along a pairing from the right.

## Main results

* `CategoryTheory.exists_exactPairing_of_pairingTranspose`
* `CategoryTheory.exists_exactPairing_of_pairingTransposeRight`
-/

universe v u

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y : C}

/-- The transpose `Y ⊗ A ⟶ W` of a map `A ⟶ X ⊗ W` along a pairing `Y ⊗ X ⟶ 𝟙`. -/
def pairingTranspose (e : Y ⊗ X ⟶ 𝟙_ C) {A W : C} (f : A ⟶ X ⊗ W) : Y ⊗ A ⟶ W :=
  Y ◁ f ≫ (α_ Y X W).inv ≫ e ▷ W ≫ (λ_ W).hom

/-- The transpose `A ⊗ X ⟶ W` of a map `A ⟶ W ⊗ Y` along a pairing `Y ⊗ X ⟶ 𝟙`. -/
def pairingTransposeRight (e : Y ⊗ X ⟶ 𝟙_ C) {A W : C} (f : A ⟶ W ⊗ Y) : A ⊗ X ⟶ W :=
  f ▷ X ≫ (α_ W Y X).hom ≫ W ◁ e ≫ (ρ_ W).hom

/-- A pairing is the evaluation of an exact pairing if transposition from the left is surjective
for the coevaluation and injective for the second zig-zag. -/
theorem exists_exactPairing_of_pairingTranspose (e : Y ⊗ X ⟶ 𝟙_ C)
    (surj : Function.Surjective (pairingTranspose e (A := 𝟙_ C) (W := Y)))
    (inj : Function.Injective (pairingTranspose e (A := 𝟙_ C ⊗ X) (W := 𝟙_ C))) :
    ∃ P : ExactPairing X Y, P.evaluation' = e := by
  obtain ⟨η, hη⟩ := surj (ρ_ Y).hom
  have h₁ : Y ◁ η ≫ (α_ Y X Y).inv ≫ e ▷ Y = (ρ_ Y).hom ≫ (λ_ Y).inv := by
    rw [← cancel_mono (λ_ Y).hom]
    simpa [pairingTranspose] using hη
  refine ⟨{ coevaluation' := η, evaluation' := e, coevaluation_evaluation' := h₁
            evaluation_coevaluation' := inj ?_ }, rfl⟩
  calc pairingTranspose e (η ▷ X ≫ (α_ X Y X).hom ≫ X ◁ e)
      = 𝟙 _ ⊗≫ (Y ◁ η) ▷ X ⊗≫ ((Y ⊗ X) ◁ e ≫ e ▷ 𝟙_ C) ⊗≫ 𝟙 (𝟙_ C) := by
        rw [pairingTranspose]; monoidal
    _ = 𝟙 _ ⊗≫ (Y ◁ η) ▷ X ⊗≫ (e ▷ (Y ⊗ X) ≫ 𝟙_ C ◁ e) ⊗≫ 𝟙 (𝟙_ C) := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (Y ◁ η ≫ (α_ Y X Y).inv ≫ e ▷ Y) ▷ X ⊗≫ 𝟙_ C ◁ e ⊗≫ 𝟙 (𝟙_ C) := by monoidal
    _ = 𝟙 _ ⊗≫ ((ρ_ Y).hom ≫ (λ_ Y).inv) ▷ X ⊗≫ 𝟙_ C ◁ e ⊗≫ 𝟙 (𝟙_ C) := by rw [h₁]
    _ = pairingTranspose e ((λ_ X).hom ≫ (ρ_ X).inv) := by
        rw [pairingTranspose]; monoidal

/-- A pairing is the evaluation of an exact pairing if transposition from the right is surjective
for the coevaluation and injective for the other zig-zag. -/
theorem exists_exactPairing_of_pairingTransposeRight (e : Y ⊗ X ⟶ 𝟙_ C)
    (surj : Function.Surjective (pairingTransposeRight e (A := 𝟙_ C) (W := X)))
    (inj : Function.Injective (pairingTransposeRight e (A := Y ⊗ 𝟙_ C) (W := 𝟙_ C))) :
    ∃ P : ExactPairing X Y, P.evaluation' = e := by
  obtain ⟨η, hη⟩ := surj (λ_ X).hom
  have h₂ : η ▷ X ≫ (α_ X Y X).hom ≫ X ◁ e = (λ_ X).hom ≫ (ρ_ X).inv := by
    rw [← cancel_mono (ρ_ X).hom]
    simpa [pairingTransposeRight] using hη
  refine ⟨{ coevaluation' := η, evaluation' := e, evaluation_coevaluation' := h₂
            coevaluation_evaluation' := inj ?_ }, rfl⟩
  calc pairingTransposeRight e (Y ◁ η ≫ (α_ Y X Y).inv ≫ e ▷ Y)
      = 𝟙 _ ⊗≫ Y ◁ (η ▷ X) ⊗≫ (e ▷ (Y ⊗ X) ≫ 𝟙_ C ◁ e) ⊗≫ 𝟙 (𝟙_ C) := by
        rw [pairingTransposeRight]; monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ (η ▷ X) ⊗≫ ((Y ⊗ X) ◁ e ≫ e ▷ 𝟙_ C) ⊗≫ 𝟙 (𝟙_ C) := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ Y ◁ (η ▷ X ≫ (α_ X Y X).hom ≫ X ◁ e) ⊗≫ e ▷ 𝟙_ C ⊗≫ 𝟙 (𝟙_ C) := by monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ ((λ_ X).hom ≫ (ρ_ X).inv) ⊗≫ e ▷ 𝟙_ C ⊗≫ 𝟙 (𝟙_ C) := by rw [h₂]
    _ = pairingTransposeRight e ((ρ_ Y).hom ≫ (λ_ Y).inv) := by
        rw [pairingTransposeRight]; monoidal

end CategoryTheory
