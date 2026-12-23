/-
Homomorphisms of coalgebra objects in a monoidal category.
-/
import Mathlib.CategoryTheory.Monoidal.Comon_

/-!
# Homomorphisms of coalgebra objects

A coalgebra object (comonoid object) of a monoidal category `C` is an object `A` with a
comultiplication `Δ : A ⟶ A ⊗ A` and a counit `ε : A ⟶ 𝟙_ C`, coassociative and counital; in
Mathlib this is the class `ComonObj A`.  A morphism `f : A ⟶ A'` between two coalgebra objects is
a homomorphism when it commutes with the comultiplications and with the counits.

## Main definitions

* `CategoryTheory.IsCoalgebraObjectHom f`: the morphism `f` is a homomorphism of coalgebra
  objects.  It is Mathlib's `IsComonHom f` under the name used by the source.
-/

universe v u

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism `f : A ⟶ A'` between coalgebra objects `(A, Δ, ε)` and `(A', Δ', ε')` of a monoidal
category is a **homomorphism of coalgebra objects** when `f ≫ Δ' = Δ ≫ (f ⊗ₘ f)` as morphisms
`A ⟶ A' ⊗ A'` and `f ≫ ε' = ε` as morphisms `A ⟶ 𝟙_ C`.  This is Mathlib's `IsComonHom f`.

See more: lauda-pfeiffer-open-closed-strings p.6; lauda-pfeiffer-open-closed-strings p.6 -/
abbrev IsCoalgebraObjectHom {A A' : C} [ComonObj A] [ComonObj A'] (f : A ⟶ A') : Prop :=
  IsComonHom f

end CategoryTheory
