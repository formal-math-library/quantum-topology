import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

universe u v

namespace CategoryTheory
open MonoidalCategory HasRightDual

def quantumTrace {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C} [HasRightDual X]
    [HasRightDual (rightDual X)] (a : X ⟶ rightDual (rightDual X)) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ X (rightDual X) ≫ a ▷ rightDual X ≫ ε_ (rightDual X) (rightDual (rightDual X))

end CategoryTheory
