/-
The scalar that a homomorphism into finite semisimple linear categories assigns to a closed
2-cell.
-/
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# The value of a linear 2-functor on a closed 2-cell

In a bordism bicategory a closed manifold of the top dimension is an endomorphism of the
identity 1-cell of the empty manifold.  A field theory with values in finite semisimple
`k`-linear categories sends the empty manifold to a category equivalent to the category of
vector spaces, the identity 1-cell to a functor isomorphic to the identity, and the closed
manifold to a natural endomorphism of that functor, which is multiplication by a scalar: the
number that the theory assigns to the closed manifold.

## Main definition

* `CategoryTheory.FinSemisimpleLinCat.IsClosedValue Z η z`: the natural transformation `Z(η)`,
  for an endomorphism `η` of an identity 1-cell, is `z` times the identity.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory

namespace CategoryTheory.FinSemisimpleLinCat

variable {k : Type w} [Field k] {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- The scalar `z` is the *value* on the closed 2-cell `η` of a homomorphism `Z` from a
bicategory `B` to the bicategory of finite semisimple `k`-linear categories, `k`-linear functors
and natural transformations.  Here `η` is an endomorphism of the identity 1-cell of an object
`e` of `B`, so that `Z(η)` is a natural transformation from the functor `Z(𝟙 e)`, an
endofunctor of the category `Z(e)`, to itself; and `z` is its value when `Z(η)` is `z` times the
identity transformation: the component of `Z(η)` at every object `x` of `Z(e)` is `z • 𝟙`.

For a bordism bicategory, with `e` the empty manifold and `η` a closed manifold of the top
dimension, this is the number that the field theory `Z` assigns to the closed manifold.

See more: carqueville-runkel-introductory-lectures-tqft p.34
Convention: a relation between the 2-cell and the scalar, for any object `e` of any bicategory. For the source's `e`, the empty manifold, where `Z(e)` is equivalent to the category of vector spaces, every `η` has exactly one value; in general none need exist, and if `Z(e)` is zero every scalar is a value. -/
def IsClosedValue (Z : Pseudofunctor B (FinSemisimpleLinCat.{w, v, u} k)) {e : B}
    (η : 𝟙 e ⟶ 𝟙 e) (z : k) : Prop :=
  ∀ x : Z.obj e, NatTrans.app (Z.map₂ η) x = z • 𝟙 ((Z.map (𝟙 e)).functor.obj x)

end CategoryTheory.FinSemisimpleLinCat
