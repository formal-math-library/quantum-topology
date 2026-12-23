import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Separable monads in a bicategory

A monad on an object `a` of a bicategory is a monoid object `p` of the monoidal category `a ⟶ a`
of endomorphisms of `a`, with multiplication `μ : p ≫ p ⟶ p`. Both `p` and `p ≫ p` are
`p`-`p`-bimodules through `μ`, and the monad is *separable* if `μ` has a section that is a map of
bimodules.

## Main definitions

* `CategoryTheory.Bicategory.IsSeparableMonad p`: the monad `p` is separable.
-/

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- A monad `p` on an object `a` of a bicategory, with multiplication `μ : p ≫ p ⟶ p`, is
separable if some 2-morphism `c : p ⟶ p ≫ p` is a map of `p`-`p`-bimodules (`p` acts on `p` and
on the outer factors of `p ≫ p` through `μ`) and a section of the multiplication, `c ≫ μ = 𝟙 p`.
See more: douglas-reutter-fusion-2-categories-4-manifolds p.22
See more: douglas-reutter-fusion-2-categories-4-manifolds p.100 -/
def IsSeparableMonad {a : B} (p : a ⟶ a) [MonObj p] : Prop :=
  ∃ c : p ⟶ p ≫ p,
    (MonObj.mul : p ≫ p ⟶ p) ≫ c = p ◁ c ≫ (α_ p p p).inv ≫ (MonObj.mul : p ≫ p ⟶ p) ▷ p ∧
    (MonObj.mul : p ≫ p ⟶ p) ≫ c = c ▷ p ≫ (α_ p p p).hom ≫ p ◁ (MonObj.mul : p ≫ p ⟶ p) ∧
    c ≫ (MonObj.mul : p ≫ p ⟶ p) = 𝟙 p

end CategoryTheory.Bicategory
