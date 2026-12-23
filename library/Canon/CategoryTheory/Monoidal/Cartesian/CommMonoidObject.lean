import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# Commutative monoid objects in a category with finite products

A commutative monoid in a category `C` with finite products is an object `M` with a unit
`* ⟶ M` from the final object and a multiplication `M × M ⟶ M` that is associative, commutative
and unital.

## Main definitions

* `CategoryTheory.CommMonoidObject C`: the commutative monoids of a category `C` with chosen
  finite products. It is Mathlib's `CategoryTheory.CommMon C` for the monoidal structure given
  by the products.
-/

namespace CategoryTheory

universe v u

/-- The commutative monoids of a category `C` with finite products: an object `X` of `C` with a
unit `η : 𝟙_ C ⟶ X` from the final object and a multiplication `μ : X ⊗ X ⟶ X` on the product
of `X` with itself, such that `μ` is associative, `η` is a unit for `μ` on both sides, and the
exchange of the two factors of `X ⊗ X` followed by `μ` is `μ`.

Convention: the finite products of `C` are chosen, as a `CartesianMonoidalCategory C`: `𝟙_ C` is the final object, `X ⊗ Y` is the product of `X` and `Y`, and the braiding `BraidedCategory.ofCartesianMonoidalCategory` is the exchange of the two factors.

See more: lurie-ha p.292
See more: hopkins-lurie-ambidexterity p.8 -/
abbrev CommMonoidObject (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] :
    Type max u v :=
  @CommMon C _ _ BraidedCategory.ofCartesianMonoidalCategory

end CategoryTheory
