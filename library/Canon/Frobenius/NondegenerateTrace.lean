/-
Nondegenerate traces on finite-dimensional algebras.
-/
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Nondegenerate traces: symmetric Frobenius algebras as pairs `(A, tr)`

A Frobenius algebra over `ℂ`, in the sense of a pair `(A, tr)`, is a finite-dimensional algebra
`A` with a linear form `tr` that vanishes on the commutators and for which the bilinear form
`b (a, a') = tr (a a')` identifies `A` with its linear dual. Such a pair is also called a
symmetric Frobenius algebra, and `tr` a nondegenerate trace. The ground field may be any field
here.

## Main definitions

* `Frobenius.IsNondegenerateTrace`: the linear form `tr` on the finite-dimensional algebra `A`
  is a nondegenerate trace, so that `(A, tr)` is a symmetric Frobenius algebra.
-/

namespace Frobenius

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

/-- The pair `(A, tr)`, a finite-dimensional algebra `A` over the field `k` with a linear form
`tr : A → k`, is a Frobenius algebra (a symmetric Frobenius algebra): `tr` is a trace, which
means `tr (a a' − a' a) = 0` for all `a`, `a'`, and `tr` is nondegenerate, which means that the
map from `A` to its linear dual sending `a` to the form `b (a, −)`, where `b (a, a') = tr (a a')`,
is bijective. Then `tr` is called a nondegenerate trace on `A`.

See more: fhlt-tqft-compact-lie-groups p.9
See more: teleman-five-lectures-tft p.3
See more: fhlt-tqft-compact-lie-groups p.9
Convention: the ground field is any field in place of `ℂ`; the map `a ↦ b (a, −)` is asked to be bijective, and it is a map of bimodules because `tr` is a trace (test `tr_mul_mul_mul`), so it is then an isomorphism of bimodules. -/
structure IsNondegenerateTrace [FiniteDimensional k A] (tr : A →ₗ[k] k) : Prop where
  /-- The form `tr` vanishes on every commutator. -/
  map_commutator : ∀ a a' : A, tr (a * a' - a' * a) = 0
  /-- The map `A → A*`, `a ↦ (a' ↦ tr (a a'))`, is bijective. -/
  bijective : Function.Bijective fun a : A => (tr ∘ₗ LinearMap.mulLeft k a : Module.Dual k A)

end Frobenius
