import Mathlib.CategoryTheory.Monoidal.Category

namespace CategoryTheory

open MonoidalCategory

universe v u

/-- A Frobenius algebra in a monoidal category `C`: a quintuple `(Q, v, v′, w, w′)` of an object
`Q` and morphisms `v : 𝟙 ⟶ Q`, `v′ : Q ⟶ 𝟙`, `w : Q ⟶ Q ⊗ Q` and `w′ : Q ⊗ Q ⟶ Q` such that
`w` is coassociative with counit `v′` on both sides, `w′` is associative with unit `v` on both
sides, and the Frobenius condition holds: the composites `Q ⊗ Q ⟶ Q ⊗ Q` given by `id ⊗ w`
followed by `w′ ⊗ id`, by `w′` followed by `w`, and by `w ⊗ id` followed by `id ⊗ w′` are
equal. No braiding is used, and `w` and `w′` are tied by nothing else.
See more: muger-subfactors-categories-i p.13
See more: dsps-dualizable-tensor-categories p.61
Convention: the source takes `C` strict; here `C` is any monoidal category and the associator
`α` and the unitors `λ`, `ρ` of `C` are inserted where the strict statement identifies
`(Q ⊗ Q) ⊗ Q` with `Q ⊗ (Q ⊗ Q)` and `𝟙 ⊗ Q`, `Q ⊗ 𝟙` with `Q`. -/
structure FrobeniusAlgebraIn (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  /-- The underlying object. -/
  Q : C
  /-- The unit of the multiplication. -/
  v : 𝟙_ C ⟶ Q
  /-- The counit of the comultiplication. -/
  v' : Q ⟶ 𝟙_ C
  /-- The comultiplication. -/
  w : Q ⟶ Q ⊗ Q
  /-- The multiplication. -/
  w' : Q ⊗ Q ⟶ Q
  frobenius : Q ◁ w ≫ (α_ Q Q Q).inv ≫ w' ▷ Q = w' ≫ w ∧
    w' ≫ w = w ▷ Q ≫ (α_ Q Q Q).hom ≫ Q ◁ w'
  counit : w ≫ v' ▷ Q = (λ_ Q).inv ∧ w ≫ Q ◁ v' = (ρ_ Q).inv
  unit : v ▷ Q ≫ w' = (λ_ Q).hom ∧ Q ◁ v ≫ w' = (ρ_ Q).hom
  coassoc : w ≫ w ▷ Q ≫ (α_ Q Q Q).hom = w ≫ Q ◁ w
  assoc : w' ▷ Q ≫ w' = (α_ Q Q Q).hom ≫ Q ◁ w' ≫ w'

end CategoryTheory
