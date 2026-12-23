/-
The conjugate of a monoid object by a dual pair of objects.
-/
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Conjugate algebras

For an exact pairing of objects `X` and `Y` of a monoidal category and an algebra `A`, the object
`(X ⊗ A) ⊗ Y` is an algebra: its product inserts the evaluation `Y ⊗ X ⟶ 𝟙` between two factors
and multiplies in `A`, and its unit is built from the coevaluation and the unit of `A`.

* `CategoryTheory.conjugateMon X Y A`: this algebra.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (X Y : C) [ExactPairing X Y] (A : C)
  [MonObj A]

/-- The product of the conjugate algebra: evaluate between the factors, then multiply in `A`. -/
def conjugateMul : ((X ⊗ A) ⊗ Y) ⊗ ((X ⊗ A) ⊗ Y) ⟶ (X ⊗ A) ⊗ Y :=
  𝟙 _ ⊗≫ (X ⊗ A) ◁ ε_ X Y ▷ (A ⊗ Y) ⊗≫ X ◁ μ[A] ▷ Y ⊗≫ 𝟙 _

/-- The unit of the conjugate algebra: the coevaluation, then the unit of `A` in the middle. -/
def conjugateOne : 𝟙_ C ⟶ (X ⊗ A) ⊗ Y :=
  η_ X Y ⊗≫ X ◁ η[A] ▷ Y ⊗≫ 𝟙 _

theorem conjugateMul_assoc : (conjugateMul X Y A ▷ ((X ⊗ A) ⊗ Y)) ≫ conjugateMul X Y A = (α_ _ _ _).hom ≫ (((X ⊗ A) ⊗ Y) ◁ conjugateMul X Y A) ≫ conjugateMul X Y A := by
  calc _ = 𝟙 _ ⊗≫ (X ⊗ A) ◁ ε_ X Y ▷ (A ⊗ Y ⊗ X ⊗ A ⊗ Y) ⊗≫ X ◁ (μ[A] ▷ (Y ⊗ X) ≫ A ◁ ε_ X Y) ▷ (A ⊗ Y) ⊗≫ X ◁ μ[A] ▷ Y ⊗≫ 𝟙 _ := by
        unfold conjugateMul; monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ A) ◁ (ε_ X Y ▷ (A ⊗ Y ⊗ X) ≫ (𝟙_ C) ◁ (A ◁ ε_ X Y)) ▷ (A ⊗ Y) ⊗≫ X ◁ (μ[A] ▷ A ≫ μ[A]) ▷ Y ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ A ⊗ Y ⊗ X ⊗ A) ◁ ε_ X Y ▷ (A ⊗ Y) ⊗≫ (X ⊗ A) ◁ (ε_ X Y ▷ (A ⊗ A)) ▷ Y ⊗≫ X ◁ (A ◁ μ[A] ≫ μ[A]) ▷ Y ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, MonObj.mul_assoc]; monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ A ⊗ Y ⊗ X ⊗ A) ◁ ε_ X Y ▷ (A ⊗ Y) ⊗≫ (X ⊗ A) ◁ ((Y ⊗ X) ◁ μ[A] ≫ ε_ X Y ▷ A) ▷ Y ⊗≫ X ◁ μ[A] ▷ Y ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = _ := by unfold conjugateMul; monoidal

theorem conjugateOne_mul : conjugateOne X Y A ▷ ((X ⊗ A) ⊗ Y) ≫ conjugateMul X Y A = (λ_ _).hom := by
  calc _ = 𝟙 _ ⊗≫ η_ X Y ▷ (X ⊗ A ⊗ Y) ⊗≫ X ◁ (η[A] ▷ (Y ⊗ X) ≫ A ◁ ε_ X Y) ▷ (A ⊗ Y) ⊗≫ X ◁ μ[A] ▷ Y ⊗≫ 𝟙 _ := by
        unfold conjugateMul conjugateOne; monoidal
    _ = 𝟙 _ ⊗≫ (η_ X Y ▷ X ⊗≫ X ◁ ε_ X Y) ▷ (A ⊗ Y) ⊗≫ X ◁ (η[A] ▷ A ≫ μ[A]) ▷ Y ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by
        rw [ExactPairing.evaluation_coevaluation'', MonObj.one_mul]; monoidal

theorem conjugateMul_one : ((X ⊗ A) ⊗ Y) ◁ conjugateOne X Y A ≫ conjugateMul X Y A = (ρ_ _).hom := by
  calc _ = 𝟙 _ ⊗≫ (X ⊗ A ⊗ Y) ◁ η_ X Y ⊗≫ (X ⊗ A) ◁ ((Y ⊗ X) ◁ η[A] ≫ ε_ X Y ▷ A) ▷ Y ⊗≫ X ◁ μ[A] ▷ Y ⊗≫ 𝟙 _ := by
        unfold conjugateMul conjugateOne; monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ A) ◁ (Y ◁ η_ X Y ⊗≫ ε_ X Y ▷ Y) ⊗≫ X ◁ (A ◁ η[A] ≫ μ[A]) ▷ Y ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = _ := by
        rw [ExactPairing.coevaluation_evaluation'', MonObj.mul_one]; monoidal

/-- The conjugate algebra `(X ⊗ A) ⊗ Y` of an algebra `A` by an exact pairing of `X` and `Y`, with
evaluation `ε : Y ⊗ X ⟶ 𝟙` and coevaluation `η : 𝟙 ⟶ X ⊗ Y`: the product inserts the evaluation
and multiplies in `A`, the unit is the coevaluation followed by the unit of `A`. For `Y = δ_g` and
`X` its dual this is the algebra `δ_g^* ⊗ A ⊗ δ_g`.

See more: standard textbooks -/
@[simps X]
def conjugateMon : Mon C where
  X := (X ⊗ A) ⊗ Y
  mon :=
    { one := conjugateOne X Y A
      mul := conjugateMul X Y A
      one_mul := conjugateOne_mul X Y A
      mul_one := conjugateMul_one X Y A
      mul_assoc := conjugateMul_assoc X Y A }

end CategoryTheory
