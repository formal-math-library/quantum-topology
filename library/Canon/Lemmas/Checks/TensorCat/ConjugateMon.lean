/-
A conjugate algebra is the algebra of internal endomorphisms of a free module.
-/
import Canon.CategoryTheory.Monoidal.ConjugateMon
import Canon.TensorCat.InternalHom
import Canon.TensorCat.RightModule.LeftAction

/-!
# Conjugate algebras as internal endomorphisms

Let `A` be an algebra in a monoidal category `C` and `X` an object with a dual `Y`. The category of
right `A`-modules is a left module category over `C`, and the algebra of internal endomorphisms of
its object `X ⊗ A` is `X ⊗ A ⊗ Y`, with the product of the conjugate algebra.

## Main statements

* `Checks.TensorCat.exists_internalEnd_eq_conjugateMon`: the conjugate algebra is the algebra of
  internal endomorphisms of `X ⊗ A`.
-/

universe v u

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj

namespace Checks.TensorCat

open _root_.TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (X Y : C) [ExactPairing X Y] (A : C)
  [MonObj A]

/-- The action of `X ⊗ A ⊗ Y` on `X ⊗ A`: evaluate `Y ⊗ X` and multiply in `A`. -/
def conjugateEval : ((X ⊗ A) ⊗ Y) ⊗ (X ⊗ A) ⟶ X ⊗ A :=
  𝟙 _ ⊗≫ (X ⊗ A) ◁ ε_ X Y ▷ A ⊗≫ X ◁ μ[A]

/-- The morphism to `X ⊗ A ⊗ Y` of a morphism `Z ⊗ X ⊗ A ⟶ X ⊗ A`. -/
def conjugateCurry {Z : C} (f : Z ⊗ (X ⊗ A) ⟶ X ⊗ A) : Z ⟶ (X ⊗ A) ⊗ Y :=
  𝟙 _ ⊗≫ Z ◁ η_ X Y ⊗≫ Z ◁ X ◁ η[A] ▷ Y ⊗≫ f ▷ Y

variable {X Y A}

/-- A morphism of right modules is recovered from its morphism to `X ⊗ A ⊗ Y`. -/
theorem conjugateCurry_eval {Z : C} (f : Z ⊗ (X ⊗ A) ⟶ X ⊗ A)
    (hf : ((α_ Z (X ⊗ A) A).hom ≫ Z ◁ ((α_ X A A).hom ≫ X ◁ μ[A])) ≫ f =
      f ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A]) :
    conjugateCurry X Y A f ▷ (X ⊗ A) ≫ conjugateEval X Y A = f := by
  calc _ = 𝟙 _ ⊗≫ Z ◁ η_ X Y ▷ (X ⊗ A) ⊗≫ Z ◁ X ◁ η[A] ▷ (Y ⊗ X ⊗ A) ⊗≫
        (f ▷ (Y ⊗ X) ≫ (X ⊗ A) ◁ ε_ X Y) ▷ A ⊗≫ X ◁ μ[A] := by
        unfold conjugateCurry conjugateEval; monoidal
    _ = 𝟙 _ ⊗≫ Z ◁ η_ X Y ▷ (X ⊗ A) ⊗≫ Z ◁ X ◁ (η[A] ▷ (Y ⊗ X) ≫ A ◁ ε_ X Y) ▷ A ⊗≫
        (f ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A]) := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ Z ◁ (η_ X Y ▷ X ⊗≫ X ◁ ε_ X Y) ▷ A ⊗≫ Z ◁ X ◁ (η[A] ▷ A ≫ μ[A]) ⊗≫ f := by
        rw [← whisker_exchange, ← hf]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'', MonObj.one_mul]; monoidal

/-- A morphism to `X ⊗ A ⊗ Y` is recovered from its morphism of right modules. -/
theorem conjugateEval_curry {Z : C} (g : Z ⟶ (X ⊗ A) ⊗ Y) :
    conjugateCurry X Y A (g ▷ (X ⊗ A) ≫ conjugateEval X Y A) = g := by
  calc _ = 𝟙 _ ⊗≫ (Z ◁ (η_ X Y ⊗≫ X ◁ η[A] ▷ Y) ≫ g ▷ (X ⊗ A ⊗ Y)) ⊗≫
        (X ⊗ A) ◁ ε_ X Y ▷ (A ⊗ Y) ⊗≫ X ◁ μ[A] ▷ Y ⊗≫ 𝟙 _ := by
        unfold conjugateCurry conjugateEval; monoidal
    _ = g ⊗≫ (X ⊗ A) ◁ Y ◁ η_ X Y ⊗≫ (X ⊗ A) ◁ ((Y ⊗ X) ◁ η[A] ≫ ε_ X Y ▷ A) ▷ Y ⊗≫
        X ◁ μ[A] ▷ Y ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = g ⊗≫ (X ⊗ A) ◁ (Y ◁ η_ X Y ⊗≫ ε_ X Y ▷ Y) ⊗≫ X ◁ (A ◁ η[A] ≫ μ[A]) ▷ Y ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'', MonObj.mul_one]; monoidal

variable (X Y A)

/-- The unit of the conjugate algebra acts as the identity. -/
theorem conjugateOne_eval :
    conjugateOne X Y A ▷ (X ⊗ A) ≫ conjugateEval X Y A = (λ_ (X ⊗ A)).hom := by
  calc _ = 𝟙 _ ⊗≫ η_ X Y ▷ (X ⊗ A) ⊗≫ X ◁ (η[A] ▷ (Y ⊗ X) ≫ A ◁ ε_ X Y) ▷ A ⊗≫ X ◁ μ[A] := by
        unfold conjugateOne conjugateEval; monoidal
    _ = 𝟙 _ ⊗≫ (η_ X Y ▷ X ⊗≫ X ◁ ε_ X Y) ▷ A ⊗≫ X ◁ (η[A] ▷ A ≫ μ[A]) := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'', MonObj.one_mul]; monoidal

/-- A product in the conjugate algebra acts as its factors one after the other. -/
theorem conjugateMul_eval :
    conjugateMul X Y A ▷ (X ⊗ A) ≫ conjugateEval X Y A =
      (α_ _ _ _).hom ≫ ((X ⊗ A) ⊗ Y) ◁ conjugateEval X Y A ≫ conjugateEval X Y A := by
  calc _ = 𝟙 _ ⊗≫ (X ⊗ A) ◁ ε_ X Y ▷ (A ⊗ Y ⊗ X ⊗ A) ⊗≫
        X ◁ (μ[A] ▷ (Y ⊗ X) ≫ A ◁ ε_ X Y) ▷ A ⊗≫ X ◁ μ[A] := by
        unfold conjugateMul conjugateEval; monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ A) ◁ (ε_ X Y ▷ (A ⊗ Y ⊗ X) ≫ (𝟙_ C) ◁ (A ◁ ε_ X Y)) ▷ A ⊗≫
        X ◁ (μ[A] ▷ A ≫ μ[A]) := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ A ⊗ Y ⊗ X ⊗ A) ◁ ε_ X Y ▷ A ⊗≫ (X ⊗ A) ◁ (ε_ X Y ▷ (A ⊗ A)) ⊗≫
        X ◁ (A ◁ μ[A] ≫ μ[A]) := by
        rw [← whisker_exchange, MonObj.mul_assoc]; monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ A ⊗ Y ⊗ X ⊗ A) ◁ ε_ X Y ▷ A ⊗≫
        (X ⊗ A) ◁ ((Y ⊗ X) ◁ μ[A] ≫ ε_ X Y ▷ A) ⊗≫ X ◁ μ[A] := by
        rw [whisker_exchange]; monoidal
    _ = _ := by unfold conjugateEval; monoidal

/-- The action of `X ⊗ A ⊗ Y` on `X ⊗ A` commutes with the right action of `A`. -/
theorem conjugateEval_linear :
    (α_ _ (X ⊗ A) A).hom ≫ ((X ⊗ A) ⊗ Y) ◁ ((α_ X A A).hom ≫ X ◁ μ[A]) ≫ conjugateEval X Y A =
      conjugateEval X Y A ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A] := by
  calc _ = 𝟙 _ ⊗≫ (X ⊗ A) ◁ ((Y ⊗ X) ◁ μ[A] ≫ ε_ X Y ▷ A) ⊗≫ X ◁ μ[A] := by
        unfold conjugateEval; monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ A) ◁ ε_ X Y ▷ (A ⊗ A) ⊗≫ X ◁ (μ[A] ▷ A ≫ μ[A]) := by
        rw [whisker_exchange, MonObj.mul_assoc]; monoidal
    _ = _ := by unfold conjugateEval; monoidal

/-- The morphisms of right modules from `Z ⊗ X ⊗ A` to `X ⊗ A` are the morphisms from `Z` to
`X ⊗ A ⊗ Y`. -/
def conjugateHomEquiv (Z : C) :
    (Z ⊙ₗ RightMod.free A X ⟶ RightMod.free A X) ≃ (Z ⟶ (X ⊗ A) ⊗ Y) where
  toFun f := conjugateCurry X Y A f.1
  invFun g := ⟨g ▷ (X ⊗ A) ≫ conjugateEval X Y A, by
    change ((α_ Z (X ⊗ A) A).hom ≫ Z ◁ ((α_ X A A).hom ≫ X ◁ μ[A])) ≫ g ▷ (X ⊗ A) ≫
        conjugateEval X Y A =
      (g ▷ (X ⊗ A) ≫ conjugateEval X Y A) ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A]
    rw [Category.assoc, whisker_exchange_assoc, comp_whiskerRight, Category.assoc,
      ← conjugateEval_linear, associator_naturality_left_assoc]⟩
  left_inv f := RightMod.hom_ext (conjugateCurry_eval f.1 f.2)
  right_inv g := conjugateEval_curry g

/-- The conjugate algebra `X ⊗ A ⊗ Y` is the algebra of internal endomorphisms of the free module
`X ⊗ A` in the left module category of right `A`-modules. -/
theorem exists_internalEnd_eq_conjugateMon :
    ∃ E : InternalEnd C (RightMod.free A X), Mon.mk E.obj = conjugateMon X Y A := by
  have h {Z : C} (g : Z ⟶ (X ⊗ A) ⊗ Y) {f : Z ⊗ (X ⊗ A) ⟶ X ⊗ A}
      (hf : g ▷ (X ⊗ A) ≫ conjugateEval X Y A = f) : g = conjugateCurry X Y A f := by
    rw [← hf, conjugateEval_curry]
  refine ⟨{ obj := (X ⊗ A) ⊗ Y
            homEquiv := conjugateHomEquiv X Y A
            homEquiv_naturality := fun {Z Z'} f g => ?_
            monObj := (conjugateMon X Y A).mon
            mul_one_eq := ⟨h _ ?_, h _ (conjugateOne_eval X Y A)⟩ }, rfl⟩
  · symm
    refine h _ ?_
    change (f ≫ conjugateCurry X Y A g.1) ▷ (X ⊗ A) ≫ conjugateEval X Y A = f ▷ (X ⊗ A) ≫ g.1
    rw [comp_whiskerRight, Category.assoc, conjugateCurry_eval g.1 g.2]
    rfl
  · refine (conjugateMul_eval X Y A).trans ?_
    change _ = (α_ _ _ _).hom ≫ ((X ⊗ A) ⊗ Y) ◁ (𝟙 ((X ⊗ A) ⊗ Y) ▷ (X ⊗ A) ≫
      conjugateEval X Y A) ≫ 𝟙 ((X ⊗ A) ⊗ Y) ▷ (X ⊗ A) ≫ conjugateEval X Y A
    rw [id_whiskerRight, Category.id_comp]

end Checks.TensorCat
