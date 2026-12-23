import Mathlib.Algebra.Lie.DirectSum
import Mathlib.Algebra.Lie.Semisimple.Defs

/-!
# Semisimple Lie algebras

A Lie algebra is *semisimple* when it is isomorphic to the direct sum of finitely many simple Lie
algebras. A simple Lie algebra is one that is not abelian and has no ideals besides zero and
itself; this is Mathlib's `LieAlgebra.IsSimple`.

## Main definition

* `IsSemisimpleLieAlgebra R L`: the Lie algebra `L` over `R` is isomorphic to a direct sum
  `g 0 ⊕ ⋯ ⊕ g (k - 1)` of simple Lie algebras over `R`.
-/

universe u v

open DirectSum

/-- A Lie algebra `L` over a commutative ring `R` is *semisimple* when there are a finite number
`k` of simple Lie algebras `g 0, …, g (k - 1)` over `R` such that `L` is isomorphic, as a Lie
algebra, to the direct sum `g 0 ⊕ ⋯ ⊕ g (k - 1)`. A Lie algebra is simple
(`LieAlgebra.IsSimple`) when it is not abelian and its only ideals are zero and itself.

See more: cdm-vassiliev-book p.464
See more: cdm-vassiliev-book p.463
See more: cdm-vassiliev-book p.464
Convention: the scalars form any commutative ring and no finiteness is asked of `L`; the source considers Lie algebras of finite dimension over the complex numbers. The number `k` may be zero, so that the zero Lie algebra is semisimple. The summands are taken in the universe of `L`; each summand of such a decomposition is isomorphic to an ideal of `L`, so summands from any other universe give the same notion. -/
def IsSemisimpleLieAlgebra (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L] :
    Prop :=
  ∃ (k : ℕ) (g : Fin k → Type v) (_ : ∀ i, LieRing (g i)) (_ : ∀ i, LieAlgebra R (g i)),
    (∀ i, LieAlgebra.IsSimple R (g i)) ∧ Nonempty (L ≃ₗ⁅R⁆ ⨁ i, g i)
