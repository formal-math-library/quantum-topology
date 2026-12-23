import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Defs

/-!
# The q-Pochhammer symbol

`Ring.qPochhammer x q n` is the finite product `(x; q)_n = (1 - x)(1 - x * q) ⋯ (1 - x * q ^ (n - 1))`
attached to two elements `x` and `q` of a commutative ring.
-/

/-- The q-Pochhammer symbol `(x; q)_n` of two elements `x` and `q` of a commutative ring `R`: the
product of the `n` factors `1 - x * q ^ j`, `j = 0, …, n - 1`. For `n = 0` the product is empty
and the value is `1`.

See more: habiro-le-unified-simple-lie p.5 -/
def Ring.qPochhammer {R : Type*} [CommRing R] (x q : R) (n : ℕ) : R :=
  ∏ j ∈ Finset.range n, (1 - x * q ^ j)
