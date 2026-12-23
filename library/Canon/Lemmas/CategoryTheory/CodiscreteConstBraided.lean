/-
A braided monoidal functor which does not preserve the unit object on the nose.
-/
import Canon.Lemmas.TensorCat.CodiscreteMonoidal
import Mathlib.CategoryTheory.Functor.Const
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# A constant functor on a codiscrete monoidal category

The codiscrete category on the natural numbers, with the monoidal structure
`TensorCat.codiscreteZeroMonoidal` whose tensor product is constant with value `0`, is symmetric:
between any two objects there is exactly one morphism.  For the same reason the constant
functor at the object `1` is a braided monoidal functor, although its value `1` at the unit
object `0` is not the unit object.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

attribute [local instance] codiscreteZeroMonoidal

/-- The symmetry of the codiscrete category on the natural numbers with the constant tensor
product: the unique isomorphisms. -/
@[instance_reducible]
def codiscreteZeroSymmetric : SymmetricCategory (Codiscrete ℕ) where
  braiding _ _ := Codiscrete.iso _ _
  braiding_naturality_right _ _ _ _ := rfl
  braiding_naturality_left _ _ := rfl
  hexagon_forward _ _ _ := rfl
  hexagon_reverse _ _ _ := rfl
  symmetry _ _ := rfl

attribute [local instance] codiscreteZeroSymmetric

/-- The constant functor at the object `1` of the codiscrete category on the natural numbers is
a braided monoidal functor for the constant tensor product. -/
@[instance_reducible]
def codiscreteConstOneBraided :
    ((Functor.const (Codiscrete ℕ)).obj (Codiscrete.mk 1 : Codiscrete ℕ)).Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Codiscrete.iso _ _
      μIso := fun _ _ => Codiscrete.iso _ _
      μIso_hom_natural_left := fun _ _ => rfl
      μIso_hom_natural_right := fun _ _ => rfl
      associativity := fun _ _ _ => rfl
      left_unitality := fun _ => rfl
      right_unitality := fun _ => rfl }
  braided _ _ := rfl

end TensorCat
