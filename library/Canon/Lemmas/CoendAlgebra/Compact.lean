import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Presentable.Finite

/-!
# Objects with a dual are compact

In a monoidal category whose unit object is finitely presentable and in which tensoring on the
right preserves filtered colimits, every object with a right dual is finitely presentable: the
maps out of `X` are the maps out of the unit into `- ⊗ X*`.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits Opposite

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- In a monoidal category whose unit object is finitely presentable and in which tensoring on
the right preserves colimits, every object with a right dual is finitely presentable. -/
theorem isFinitelyPresentable_of_hasRightDual (X : C) [HasRightDual X]
    (hunit : IsFinitelyPresentable.{w} (𝟙_ C))
    (hR : ∀ Y : C, PreservesColimitsOfSize.{w, w} (tensorRight Y)) :
    IsFinitelyPresentable.{w} X := by
  have _ := hR (Xᘁ)
  have h₁ : (tensorRight (Xᘁ) ⋙ coyoneda.obj (op (𝟙_ C))).IsCardinalAccessible
      (Cardinal.aleph0 : Cardinal.{w}) := by
    have : (coyoneda.obj (op (𝟙_ C))).IsCardinalAccessible (Cardinal.aleph0 : Cardinal.{w}) :=
      hunit
    have : (tensorRight (Xᘁ : C)).IsCardinalAccessible (Cardinal.aleph0 : Cardinal.{w}) :=
      ⟨fun J _ _ => inferInstance⟩
    infer_instance
  have h₂ : IsFinitelyPresentable.{w} ((tensorRight X).obj (𝟙_ C)) :=
    @Functor.isCardinalAccessible_of_natIso _ _ _ _ _ _
      ((tensorRightAdjunction X (Xᘁ)).compCoyonedaIso.app (op (𝟙_ C))).symm _ _ h₁
  exact @isCardinalPresentable_of_iso _ _ _ _ (λ_ X) _ _ h₂

end CategoryTheory
