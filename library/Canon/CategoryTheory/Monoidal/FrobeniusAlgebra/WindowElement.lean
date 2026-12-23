import Canon.CategoryTheory.Monoidal.FrobeniusAlgebra

/-!
# The window element of a Frobenius algebra

For a Frobenius algebra `(Q, v, v′, w, w′)` in a monoidal category, with unit `v`,
comultiplication `w` and multiplication `w′`, the window element is the composite
`w′ ∘ w ∘ v : 𝟙 ⟶ Q`.
-/

namespace CategoryTheory.FrobeniusAlgebraIn

open MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The window element, also called the distinguished element, of a Frobenius algebra
`A = (Q, v, v′, w, w′)` in a monoidal category: the morphism `𝟙 ⟶ Q` obtained from the unit `v`
by applying first the comultiplication `w` and then the multiplication `w′`.
See more: douglas-schommer-pries-snyder-dualizable p.62
See more: douglas-schommer-pries-snyder-dualizable p.61
See more: douglas-schommer-pries-snyder-dualizable p.62 -/
def windowElement (A : FrobeniusAlgebraIn C) : 𝟙_ C ⟶ A.Q :=
  A.v ≫ A.w ≫ A.w'

end CategoryTheory.FrobeniusAlgebraIn
