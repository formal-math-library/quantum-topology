import Mathlib.Algebra.Algebra.Hom

/-!
# Algebras over a not necessarily commutative algebra

Fix a commutative ring `k` and a `k`-algebra `A`, associative and unital but not necessarily
commutative. An `A`-algebra is a `k`-algebra `B` together with a morphism of `k`-algebras
`A → B`, its structure morphism. No centrality is asked of the image of `A`, so this is wider
than Mathlib's `Algebra A B`, which needs `A` commutative and the image of `A` central in `B`.

## Main definition

* `AlgebraOver k A`: the `A`-algebras, as pairs of a `k`-algebra and a structure morphism.
-/

universe u v w

/-- An `A`-algebra, for an algebra `A` over a commutative ring `k`: a `k`-algebra `carrier`
together with a morphism of `k`-algebras `structureMorphism : A → carrier`, that is, a `k`-linear
map that preserves products and the unit.

See more: rouquier-2-kac-moody p.5
See more: rouquier-2-kac-moody p.5 -/
structure AlgebraOver (k : Type u) (A : Type v) [CommRing k] [Ring A] [Algebra k A] where
  /-- The underlying `k`-algebra. -/
  carrier : Type w
  [ring : Ring carrier]
  [algebra : Algebra k carrier]
  /-- The structure morphism from `A`. -/
  structureMorphism : A →ₐ[k] carrier

namespace AlgebraOver

variable {k : Type u} {A : Type v} [CommRing k] [Ring A] [Algebra k A]

instance (X : AlgebraOver k A) : Ring X.carrier :=
  X.ring

instance (X : AlgebraOver k A) : Algebra k X.carrier :=
  X.algebra

end AlgebraOver
