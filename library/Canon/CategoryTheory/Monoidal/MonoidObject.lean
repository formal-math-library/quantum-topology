import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Monoid objects in a monoidal category

A monoid object (associative algebra object) of a monoidal category is an object with a unit and
a multiplication that satisfy the unit laws and associativity. In a symmetric monoidal category
it is commutative when exchanging the two factors does not change the multiplication.

## Main definitions

* `CategoryTheory.MonoidObject C`: the monoid objects `(obj, unit, mul)` of the monoidal
  category `C`.
* `CategoryTheory.MonoidObject.IsCommutative A`: the symmetry followed by the multiplication of
  `A` is the multiplication of `A`.

The tests compare them with Mathlib's `CategoryTheory.Mon C` and `CategoryTheory.IsCommMonObj`.
-/

namespace CategoryTheory

open MonoidalCategory

universe v u

/-- A monoid object of a monoidal category `C`: an object `obj` of `C`, a unit
`unit : 𝟙_ C ⟶ obj` and a multiplication `mul : obj ⊗ obj ⟶ obj` such that
* `unit ⊗ id` followed by `mul` is the left unitor `𝟙_ C ⊗ obj ⟶ obj`;
* `id ⊗ unit` followed by `mul` is the right unitor `obj ⊗ 𝟙_ C ⟶ obj`;
* `mul ⊗ id` followed by `mul` is the associator `(obj ⊗ obj) ⊗ obj ⟶ obj ⊗ (obj ⊗ obj)`
  followed by `id ⊗ mul` and then by `mul`.

See more: lurie-ha p.453, hss-symmetric-spectra p.15 -/
structure MonoidObject (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  /-- The underlying object. -/
  obj : C
  /-- The unit. -/
  unit : 𝟙_ C ⟶ obj
  /-- The multiplication. -/
  mul : obj ⊗ obj ⟶ obj
  /-- The unit is a left unit for the multiplication. -/
  unit_mul : unit ▷ obj ≫ mul = (λ_ obj).hom
  /-- The unit is a right unit for the multiplication. -/
  mul_unit : obj ◁ unit ≫ mul = (ρ_ obj).hom
  /-- Associativity. -/
  mul_assoc : mul ▷ obj ≫ mul = (α_ obj obj obj).hom ≫ obj ◁ mul ≫ mul

/-- A monoid object `A` of a symmetric monoidal category is commutative when the symmetry
`A ⊗ A ⟶ A ⊗ A` that exchanges the two factors, followed by the multiplication of `A`, is the
multiplication of `A`.

See more: lurie-ha p.453
See more: hss-symmetric-spectra p.15
See more: hhr-annals p.119 -/
def MonoidObject.IsCommutative {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] (A : MonoidObject C) : Prop :=
  (β_ A.obj A.obj).hom ≫ A.mul = A.mul

end CategoryTheory
