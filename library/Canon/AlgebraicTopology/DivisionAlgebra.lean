import Mathlib.LinearAlgebra.BilinearMap

universe u v

namespace LinearMap

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- A bilinear multiplication `m : V × V → V` (an *algebra structure* on `V`, with no identity,
associativity or commutativity assumed) is a *division algebra structure* if `V ≠ 0` and for every
`a ≠ 0` the equations `a x = b` and `x a = b` can be solved for every `b`: the linear maps
`x ↦ a x` (that is, `m a`) and `x ↦ x a` (that is, `m.flip a`) are surjective. For
finite-dimensional `V` this is equivalent to `m` having no zero divisors. The zero space is not a
division algebra. On `ℝⁿ` this is Hatcher's division algebra structure on `ℝⁿ`.

See more: Friedl, Algebraic topology I-VI, §60.1, first definition, (5).
Original citation: Hatcher, Vector Bundles and K-Theory, §2.3.
See more: Friedl, Algebraic topology I-VI, §60.1, Definition (5).
Catalogue: ht-def-division-algebra-structure-on. -/
structure IsDivisionAlgebra (m : LinearMap.BilinMap K V V) : Prop where
  /-- The underlying space is not the zero space. -/
  nontrivial : Nontrivial V
  /-- For `a ≠ 0`, every equation `a x = b` has a solution `x`. -/
  surjective_left : ∀ a : V, a ≠ 0 → Function.Surjective (m a)
  /-- For `a ≠ 0`, every equation `x a = b` has a solution `x`. -/
  surjective_right : ∀ a : V, a ≠ 0 → Function.Surjective (m.flip a)

end LinearMap
