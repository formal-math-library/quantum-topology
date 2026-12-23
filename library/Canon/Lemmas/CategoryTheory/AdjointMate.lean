/-
The left mate of the dual of a morphism.
-/
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The left mate of the dual of a morphism

In a monoidal category an object `X` with a right dual `Xᘁ` is a left dual of `Xᘁ`, so a
morphism `g : Yᘁ ⟶ Xᘁ` between right duals has a left mate `ᘁg : X ⟶ Y`: the strand `X`
turns back into `g` through the evaluation of `X`, and leaves it as the strand `Y` through
the coevaluation of `Y`.

* `CategoryTheory.leftAdjointMate_rightAdjointMate`: the left mate of the dual `fᘁ` of a
  morphism `f : X ⟶ Y` is `f`.
-/

namespace CategoryTheory

open MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The left mate of the dual of a morphism is the morphism: a morphism is recovered from
its dual by a coevaluation and an evaluation. -/
theorem leftAdjointMate_rightAdjointMate {X Y : C} [HasRightDual X] [HasRightDual Y]
    (f : X ⟶ Y) : (ᘁ(fᘁ) : X ⟶ Y) = f := by
  unfold leftAdjointMate
  change (λ_ X).inv ≫ η_ Y Yᘁ ▷ X ≫ (Y ◁ fᘁ) ▷ X ≫ (α_ Y Xᘁ X).hom ≫ Y ◁ ε_ X Xᘁ ≫
    (ρ_ Y).hom = f
  rw [← comp_whiskerRight_assoc, coevaluation_comp_rightAdjointMate, comp_whiskerRight_assoc,
    associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality,
    ExactPairing.evaluation_coevaluation_assoc]
  simp

end CategoryTheory
