import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Homomorphisms of bicategories

A homomorphism of bicategories, also called a pseudofunctor, sends objects to objects, is a
functor on each category of 1-morphisms, and preserves composition of 1-morphisms and identity
1-morphisms up to specified invertible 2-morphisms that are natural and compatible with the
associators and the unitors.

## Main definition

* `CategoryTheory.Bicategory.Homomorphism A B`: the homomorphisms from `A` to `B`. This is
  `CategoryTheory.Pseudofunctor A B` of Mathlib under its other name.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace CategoryTheory.Bicategory

/-- A *homomorphism* of bicategories from `A` to `B`, also called a pseudofunctor: a map `obj` on
objects; for all objects `a b` a functor from the 1-morphisms `a ⟶ b` to the 1-morphisms
`obj a ⟶ obj b`, given by `map` on 1-morphisms and `map₂` on 2-morphisms; invertible
2-morphisms `mapComp f g` between `map (f ≫ g)` and `map f ≫ map g`, natural in `f` and in `g`,
and `mapId a` between `map (𝟙 a)` and `𝟙 (obj a)`; such that `map₂` of an associator and of a
left or right unitor is the corresponding associator or unitor of `B`, conjugated by these
2-morphisms.

Convention: 1-morphisms compose in diagrammatic order, `f ≫ g` being `f` followed by `g`, and the invertible 2-morphisms are stored in the direction from `map (f ≫ g)` to `map f ≫ map g` and from `map (𝟙 a)` to `𝟙 (obj a)`, as in `Pseudofunctor`.

See more: schommer-pries-thesis-2d-extended-tqft p.276 -/
abbrev Homomorphism (A : Type u₁) [Bicategory.{w₁, v₁} A] (B : Type u₂)
    [Bicategory.{w₂, v₂} B] : Type (max u₁ u₂ v₁ v₂ w₁ w₂) :=
  Pseudofunctor A B

end CategoryTheory.Bicategory
