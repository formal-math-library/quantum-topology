/-
Finite sets, finite correspondences and morphisms of correspondences: the objects, the
1-morphisms and the 2-morphisms of the Burnside 2-category.
-/
import Mathlib.Data.Finite.Prod
import Mathlib.Logic.Equiv.Defs

/-!
# Correspondences between finite sets

A correspondence (or span) from a set `X` to a set `Y` is a set `A` with a source map
`A → X` and a target map `A → Y`. Correspondences compose by fibre product, and a morphism
of correspondences is a bijection over `X` and `Y`.

This file holds the data of the Burnside 2-category; the bicategory structure is in
`Canon.Burnside.Bicategory`.

## Main definitions

* `Burnside.FiniteSet`: a finite set, an object of the Burnside category.
* `Burnside.Correspondence X Y`: a finite correspondence from `X` to `Y`.
* `Burnside.Correspondence.id`, `Burnside.Correspondence.comp`: the identity correspondence
  and the composition of correspondences.
* `Burnside.Correspondence.Hom A B`: a morphism of correspondences.
-/

universe u

namespace Burnside

/-- A finite set: a type together with the fact that it is finite.

Convention: the type of the objects alone, as for a category in Mathlib. The source has finite sets as the objects of its categories; the morphisms are not part of this type: a map of finite sets is a function between carriers, and the Burnside category has `Burnside.Correspondence`.

See more: lawson-lipshitz-sarkar-burnside p.26 -/
structure FiniteSet : Type (u + 1) where
  /-- The underlying set. -/
  carrier : Type u
  /-- The underlying set is finite. -/
  finite : Finite carrier

/-- A finite correspondence (span) from `X` to `Y`: a finite set `A` with a source map
`A → X` and a target map `A → Y`.

See more: lawson-lipshitz-sarkar-burnside p.26 -/
structure Correspondence (X Y : FiniteSet.{u}) : Type (u + 1) where
  /-- The underlying set of the correspondence. -/
  carrier : Type u
  /-- The underlying set is finite. -/
  finite : Finite carrier
  /-- The source map. -/
  source : carrier → X.carrier
  /-- The target map. -/
  target : carrier → Y.carrier

namespace Correspondence

variable {X Y Z : FiniteSet.{u}}

/-- The identity correspondence of `X`: the set `X` itself, with the identity map as
source and as target.

See more: lawson-lipshitz-sarkar-burnside p.26 -/
def id (X : FiniteSet.{u}) : Correspondence X X where
  carrier := X.carrier
  finite := X.finite
  source x := x
  target x := x

/-- The composite `B ∘ A` of a correspondence `A` from `X` to `Y` and a correspondence `B`
from `Y` to `Z`: the fibre product `B ×_Y A` of the pairs `(b, a)` with `t(a) = s(b)`, with
`s(b, a) = s(a)` and `t(b, a) = t(b)`.

See more: lawson-lipshitz-sarkar-burnside p.26 -/
def comp (B : Correspondence Y Z) (A : Correspondence X Y) : Correspondence X Z where
  carrier := { p : B.carrier × A.carrier // A.target p.2 = B.source p.1 }
  finite :=
    have := A.finite
    have := B.finite
    inferInstance
  source p := A.source p.1.2
  target p := B.target p.1.1

/-- A morphism of correspondences from `A` to `B`: a bijection of the underlying sets that
commutes with the source maps and with the target maps.

See more: lawson-lipshitz-sarkar-burnside p.26 -/
structure Hom (A B : Correspondence X Y) : Type u where
  /-- The underlying bijection. -/
  toEquiv : A.carrier ≃ B.carrier
  /-- It commutes with the source maps. -/
  source_comm : ∀ a, B.source (toEquiv a) = A.source a
  /-- It commutes with the target maps. -/
  target_comm : ∀ a, B.target (toEquiv a) = A.target a

end Correspondence

end Burnside
