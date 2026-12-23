import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.Defs
import Mathlib.Order.Interval.Finset.Nat

/-!
# The one-variable q-Pochhammer symbol

`qPochhammerSelf x n` is the finite product `(x)_n = (1 - x)(1 - x ^ 2) ⋯ (1 - x ^ n)` attached to
an element `x` of a commutative ring.
-/

/-- The q-Pochhammer symbol `(x)_n` of an element `x` of a commutative ring `R`: the product of
the factors `1 - x ^ i` over `i = 1, …, n`. For `n = 0` the index set is empty and the value
is `1`.

See more: murakami-murakami-colored-jones-volume p.10 -/
def qPochhammerSelf {R : Type*} [CommRing R] (x : R) (n : ℕ) : R :=
  ∏ i ∈ Finset.Icc 1 n, (1 - x ^ i)
