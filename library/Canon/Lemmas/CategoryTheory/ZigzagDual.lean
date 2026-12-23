/-
A dual from one zigzag identity.
-/
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# A dual from one zigzag identity

Let `X` and `W` be objects of a monoidal category with morphisms `η : 𝟙 ⟶ X ⊗ W` and
`ε : W ⊗ X ⟶ 𝟙` that satisfy the zigzag identity on `X`: the composite
`𝟙 ⊗ X ⟶ (X ⊗ W) ⊗ X ⟶ X ⊗ (W ⊗ X) ⟶ X ⊗ 𝟙` is the canonical isomorphism. Then the other
zigzag `CategoryTheory.zigzagEnd η ε : W ⟶ W` is an idempotent (`zigzagEnd_comp_self`) that
absorbs `η` and `ε` (`comp_whiskerLeft_zigzagEnd`, `zigzagEnd_whiskerRight_comp`), and if it
splits, its image is a right dual of `X`
(`CategoryTheory.exists_retract_exactPairing_of_zigzag`). The mirror statement, for
`η : 𝟙 ⟶ W ⊗ X` and `ε : X ⊗ W ⟶ 𝟙`, gives a left dual of `X`
(`CategoryTheory.exists_retract_exactPairing_of_zigzag_left`).
-/

universe v u

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section HalfZigzag

variable {X W : C} (η : 𝟙_ C ⟶ X ⊗ W) (ε : W ⊗ X ⟶ 𝟙_ C)

/-- The endomorphism of `W` obtained from `η : 𝟙 ⟶ X ⊗ W` and `ε : W ⊗ X ⟶ 𝟙` by the zigzag
through `W ⊗ X ⊗ W`. -/
def zigzagEnd : W ⟶ W :=
  (ρ_ W).inv ≫ W ◁ η ≫ (α_ W X W).inv ≫ ε ▷ W ≫ (λ_ W).hom

variable {η ε}

/-- If `η` and `ε` satisfy the zigzag identity on `X`, the zigzag endomorphism of `W` is absorbed
by `ε`. -/
theorem zigzagEnd_whiskerRight_comp
    (h : η ▷ X ≫ (α_ X W X).hom ≫ X ◁ ε = (λ_ X).hom ≫ (ρ_ X).inv) :
    zigzagEnd η ε ▷ X ≫ ε = ε := by
  calc zigzagEnd η ε ▷ X ≫ ε
      = 𝟙 _ ⊗≫ W ◁ η ▷ X ⊗≫ (ε ▷ (W ⊗ X) ≫ 𝟙_ C ◁ ε) ⊗≫ 𝟙 _ := by
        rw [zigzagEnd]; monoidal
    _ = 𝟙 _ ⊗≫ W ◁ η ▷ X ⊗≫ ((W ⊗ X) ◁ ε ≫ ε ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ W ◁ (η ▷ X ≫ (α_ X W X).hom ≫ X ◁ ε) ⊗≫ ε ⊗≫ 𝟙 _ := by
        monoidal
    _ = ε := by
        rw [h]; monoidal

/-- If `η` and `ε` satisfy the zigzag identity on `X`, the zigzag endomorphism of `W` is absorbed
by `η`. -/
theorem comp_whiskerLeft_zigzagEnd
    (h : η ▷ X ≫ (α_ X W X).hom ≫ X ◁ ε = (λ_ X).hom ≫ (ρ_ X).inv) :
    η ≫ X ◁ zigzagEnd η ε = η := by
  calc η ≫ X ◁ zigzagEnd η ε
      = 𝟙 _ ⊗≫ (η ▷ 𝟙_ C ≫ (X ⊗ W) ◁ η) ⊗≫ X ◁ ε ▷ W ⊗≫ 𝟙 _ := by
        rw [zigzagEnd]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η ≫ η ▷ (X ⊗ W)) ⊗≫ X ◁ ε ▷ W ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ η ⊗≫ (η ▷ X ≫ (α_ X W X).hom ≫ X ◁ ε) ▷ W ⊗≫ 𝟙 _ := by
        monoidal
    _ = η := by
        rw [h]; monoidal

/-- If `η` and `ε` satisfy the zigzag identity on `X`, the zigzag endomorphism of `W` is an
idempotent. -/
theorem zigzagEnd_comp_self
    (h : η ▷ X ≫ (α_ X W X).hom ≫ X ◁ ε = (λ_ X).hom ≫ (ρ_ X).inv) :
    zigzagEnd η ε ≫ zigzagEnd η ε = zigzagEnd η ε := by
  calc zigzagEnd η ε ≫ zigzagEnd η ε
      = 𝟙 _ ⊗≫ W ◁ η ⊗≫ (ε ▷ W ≫ 𝟙_ C ◁ zigzagEnd η ε) ⊗≫ 𝟙 _ := by
        conv_lhs => enter [1]; rw [zigzagEnd]
        monoidal
    _ = 𝟙 _ ⊗≫ W ◁ η ⊗≫ ((W ⊗ X) ◁ zigzagEnd η ε ≫ ε ▷ W) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ W ◁ (η ≫ X ◁ zigzagEnd η ε) ⊗≫ ε ▷ W ⊗≫ 𝟙 _ := by
        monoidal
    _ = zigzagEnd η ε := by
        rw [comp_whiskerLeft_zigzagEnd h, zigzagEnd]; monoidal

/-- In a monoidal category where idempotents split, an object `X` with morphisms
`η : 𝟙 ⟶ X ⊗ W` and `ε : W ⊗ X ⟶ 𝟙` that satisfy the zigzag identity on `X` has a right dual,
which is a retract of `W`: the image of the idempotent that the other zigzag defines on `W`. -/
theorem exists_retract_exactPairing_of_zigzag [IsIdempotentComplete C]
    (h : η ▷ X ≫ (α_ X W X).hom ≫ X ◁ ε = (λ_ X).hom ≫ (ρ_ X).inv) :
    ∃ (D : C) (j : D ⟶ W) (p : W ⟶ D), j ≫ p = 𝟙 D ∧ Nonempty (ExactPairing X D) := by
  obtain ⟨D, j, p, hjp, hpj⟩ := IsIdempotentComplete.idempotents_split _ _ (zigzagEnd_comp_self h)
  refine ⟨D, j, p, hjp, ⟨{
    coevaluation' := η ≫ X ◁ p
    evaluation' := j ▷ X ≫ ε
    coevaluation_evaluation' := ?_
    evaluation_coevaluation' := ?_ }⟩⟩
  · have hj : j ≫ zigzagEnd η ε ≫ p = 𝟙 D := by
      rw [← hpj, Category.assoc, hjp, Category.comp_id, hjp]
    calc D ◁ (η ≫ X ◁ p) ≫ (α_ D X D).inv ≫ (j ▷ X ≫ ε) ▷ D
        = 𝟙 _ ⊗≫ D ◁ η ⊗≫ (D ◁ (X ◁ p) ≫ j ▷ (X ⊗ D)) ⊗≫ ε ▷ D ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 _ ⊗≫ D ◁ η ⊗≫ (j ▷ (X ⊗ W) ≫ W ◁ (X ◁ p)) ⊗≫ ε ▷ D ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ (D ◁ η ≫ j ▷ (X ⊗ W)) ⊗≫ ((W ⊗ X) ◁ p ≫ ε ▷ D) ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 _ ⊗≫ (j ▷ 𝟙_ C ≫ W ◁ η) ⊗≫ (ε ▷ W ≫ 𝟙_ C ◁ p) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange, whisker_exchange]
      _ = (ρ_ D).hom ≫ (j ≫ zigzagEnd η ε ≫ p) ≫ (λ_ D).inv := by
          rw [zigzagEnd]; monoidal
      _ = (ρ_ D).hom ≫ (λ_ D).inv := by
          rw [hj, Category.id_comp]
  · calc (η ≫ X ◁ p) ▷ X ≫ (α_ X D X).hom ≫ X ◁ (j ▷ X ≫ ε)
        = η ▷ X ≫ (α_ X W X).hom ≫ X ◁ ((p ≫ j) ▷ X ≫ ε) := by
          monoidal
      _ = (λ_ X).hom ≫ (ρ_ X).inv := by
          rw [hpj, zigzagEnd_whiskerRight_comp h, h]

end HalfZigzag

section HalfZigzagLeft

variable {X W : C} (η : 𝟙_ C ⟶ W ⊗ X) (ε : X ⊗ W ⟶ 𝟙_ C)

/-- The endomorphism of `W` obtained from `η : 𝟙 ⟶ W ⊗ X` and `ε : X ⊗ W ⟶ 𝟙` by the zigzag
through `W ⊗ X ⊗ W`. -/
def zigzagEndLeft : W ⟶ W :=
  (λ_ W).inv ≫ η ▷ W ≫ (α_ W X W).hom ≫ W ◁ ε ≫ (ρ_ W).hom

variable {η ε}

/-- If `η` and `ε` satisfy the zigzag identity on `X`, the zigzag endomorphism of `W` is absorbed
by `ε`. -/
theorem whiskerLeft_zigzagEndLeft_comp
    (h : X ◁ η ≫ (α_ X W X).inv ≫ ε ▷ X = (ρ_ X).hom ≫ (λ_ X).inv) :
    X ◁ zigzagEndLeft η ε ≫ ε = ε := by
  calc X ◁ zigzagEndLeft η ε ≫ ε
      = 𝟙 _ ⊗≫ X ◁ η ▷ W ⊗≫ ((X ⊗ W) ◁ ε ≫ ε ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [zigzagEndLeft]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ η ▷ W ⊗≫ (ε ▷ (X ⊗ W) ≫ 𝟙_ C ◁ ε) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (X ◁ η ≫ (α_ X W X).inv ≫ ε ▷ X) ▷ W ⊗≫ ε ⊗≫ 𝟙 _ := by
        monoidal
    _ = ε := by
        rw [h]; monoidal

/-- If `η` and `ε` satisfy the zigzag identity on `X`, the zigzag endomorphism of `W` is absorbed
by `η`. -/
theorem comp_zigzagEndLeft_whiskerRight
    (h : X ◁ η ≫ (α_ X W X).inv ≫ ε ▷ X = (ρ_ X).hom ≫ (λ_ X).inv) :
    η ≫ zigzagEndLeft η ε ▷ X = η := by
  calc η ≫ zigzagEndLeft η ε ▷ X
      = 𝟙 _ ⊗≫ (𝟙_ C ◁ η ≫ η ▷ (W ⊗ X)) ⊗≫ W ◁ ε ▷ X ⊗≫ 𝟙 _ := by
        rw [zigzagEndLeft]; monoidal
    _ = 𝟙 _ ⊗≫ (η ▷ 𝟙_ C ≫ (W ⊗ X) ◁ η) ⊗≫ W ◁ ε ▷ X ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ η ⊗≫ W ◁ (X ◁ η ≫ (α_ X W X).inv ≫ ε ▷ X) ⊗≫ 𝟙 _ := by
        monoidal
    _ = η := by
        rw [h]; monoidal

/-- If `η` and `ε` satisfy the zigzag identity on `X`, the zigzag endomorphism of `W` is an
idempotent. -/
theorem zigzagEndLeft_comp_self
    (h : X ◁ η ≫ (α_ X W X).inv ≫ ε ▷ X = (ρ_ X).hom ≫ (λ_ X).inv) :
    zigzagEndLeft η ε ≫ zigzagEndLeft η ε = zigzagEndLeft η ε := by
  calc zigzagEndLeft η ε ≫ zigzagEndLeft η ε
      = 𝟙 _ ⊗≫ η ▷ W ⊗≫ (W ◁ ε ≫ zigzagEndLeft η ε ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        conv_lhs => enter [1]; rw [zigzagEndLeft]
        monoidal
    _ = 𝟙 _ ⊗≫ η ▷ W ⊗≫ (zigzagEndLeft η ε ▷ (X ⊗ W) ≫ W ◁ ε) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (η ≫ zigzagEndLeft η ε ▷ X) ▷ W ⊗≫ W ◁ ε ⊗≫ 𝟙 _ := by
        monoidal
    _ = zigzagEndLeft η ε := by
        rw [comp_zigzagEndLeft_whiskerRight h, zigzagEndLeft]; monoidal

/-- In a monoidal category where idempotents split, an object `X` with morphisms
`η : 𝟙 ⟶ W ⊗ X` and `ε : X ⊗ W ⟶ 𝟙` that satisfy the zigzag identity on `X` has a left dual,
which is a retract of `W`: the image of the idempotent that the other zigzag defines on `W`. -/
theorem exists_retract_exactPairing_of_zigzag_left [IsIdempotentComplete C]
    (h : X ◁ η ≫ (α_ X W X).inv ≫ ε ▷ X = (ρ_ X).hom ≫ (λ_ X).inv) :
    ∃ (D : C) (j : D ⟶ W) (p : W ⟶ D), j ≫ p = 𝟙 D ∧ Nonempty (ExactPairing D X) := by
  obtain ⟨D, j, p, hjp, hpj⟩ :=
    IsIdempotentComplete.idempotents_split _ _ (zigzagEndLeft_comp_self h)
  refine ⟨D, j, p, hjp, ⟨{
    coevaluation' := η ≫ p ▷ X
    evaluation' := X ◁ j ≫ ε
    coevaluation_evaluation' := ?_
    evaluation_coevaluation' := ?_ }⟩⟩
  · calc X ◁ (η ≫ p ▷ X) ≫ (α_ X D X).inv ≫ (X ◁ j ≫ ε) ▷ X
        = X ◁ η ≫ (α_ X W X).inv ≫ (X ◁ (p ≫ j) ≫ ε) ▷ X := by
          monoidal
      _ = (ρ_ X).hom ≫ (λ_ X).inv := by
          rw [hpj, whiskerLeft_zigzagEndLeft_comp h, h]
  · have hj : j ≫ zigzagEndLeft η ε ≫ p = 𝟙 D := by
      rw [← hpj, Category.assoc, hjp, Category.comp_id, hjp]
    calc (η ≫ p ▷ X) ▷ D ≫ (α_ D X D).hom ≫ D ◁ (X ◁ j ≫ ε)
        = 𝟙 _ ⊗≫ η ▷ D ⊗≫ (p ▷ (X ⊗ D) ≫ D ◁ (X ◁ j)) ⊗≫ D ◁ ε ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 _ ⊗≫ η ▷ D ⊗≫ (W ◁ (X ◁ j) ≫ p ▷ (X ⊗ W)) ⊗≫ D ◁ ε ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ (η ▷ D ≫ (W ⊗ X) ◁ j) ⊗≫ (p ▷ (X ⊗ W) ≫ D ◁ ε) ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ j ≫ η ▷ W) ⊗≫ (W ◁ ε ≫ p ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange, ← whisker_exchange]
      _ = (λ_ D).hom ≫ (j ≫ zigzagEndLeft η ε ≫ p) ≫ (ρ_ D).inv := by
          rw [zigzagEndLeft]; monoidal
      _ = (λ_ D).hom ≫ (ρ_ D).inv := by
          rw [hj, Category.id_comp]

end HalfZigzagLeft

end CategoryTheory
