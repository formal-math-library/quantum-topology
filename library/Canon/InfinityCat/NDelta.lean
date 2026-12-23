/-
The n-fold product of the simplex category and the nerve of its opposite.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Pi.Basic

/-!
# The nerve of the opposite of `Δⁿ`

The category `DeltaCat n`, the `n`-fold product `Δⁿ` of the simplex category with its objects
lifted to a universe, and the simplicial set `NDelta n`, the nerve of the opposite of `Δⁿ`: the
base of the infinity-categories with `n` compatible tensor products.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- The objects of the `n`-fold product `Δⁿ` of the simplex category, lifted to the universe
`u`: an object is a family `([i₁], …, [iₙ])` of `n` objects of the simplex category. -/
def DeltaN (n : ℕ) : Type u := ULift.{u} (Fin n → SimplexCategory)

namespace DeltaN

variable {n : ℕ}

/-- The object of `Δⁿ` given by a family of objects of the simplex category. -/
abbrev of (I : Fin n → SimplexCategory) : DeltaN.{u} n := ULift.up I

/-- The family of objects of the simplex category underlying an object of `Δⁿ`. -/
abbrev shape (X : DeltaN.{u} n) : Fin n → SimplexCategory := ULift.down X

/-- The category structure of `Δⁿ`, that of the `n`-fold product of the simplex category
carried over to the lifted objects: a morphism is a family of morphisms of the simplex
category, composed componentwise. -/
instance category : Category.{0} (DeltaN.{u} n) :=
  uliftCategory (Fin n → SimplexCategory)

end DeltaN

/-- The category `Δⁿ`, the `n`-fold product of the simplex category: an object, a multisimplex,
is a family `([i₁], …, [iₙ])` of `n` objects of the simplex category, a morphism from
`([i₁], …, [iₙ])` to `([j₁], …, [jₙ])` is a family of `n` order-preserving maps `[iₖ] → [jₖ]`,
and morphisms are composed componentwise.

Convention: the objects are lifted to the universe u, which replaces the product by an isomorphic category.

See more: grady-pavlov-geometric-cobordism-hypothesis p.7 ; grady-pavlov-extended-field-theories-local p.7 -/
def DeltaCat (n : ℕ) : Cat.{0, u} := Cat.of (DeltaN.{u} n)

/-- The infinity-category `(Δⁿ)ᵒᵖ`: the nerve of the opposite of the category `Δⁿ`, the base of
the infinity-categories with `n` compatible tensor products.  A vertex is a family
`([i₁], …, [iₙ])` of objects of the simplex category, an edge from `I` to `J` is a morphism
from `J` to `I` of `Δⁿ`, that is a family of monotone maps `[jₖ] → [iₖ]`, and an `m`-simplex is
a chain of `m` composable such morphisms. -/
def NDelta (n : ℕ) : SSet.{u} := nerve (DeltaN.{u} n)ᵒᵖ

end InfinityCat
