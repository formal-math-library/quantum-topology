import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Ring.Defs

/-!
# The quantum factorial

For a unit `q` of a commutative ring the quantum factorial `[k]_q!` is the product of the
quantum integers `[1]_q, …, [k]_q`, where `[j]_q = q^(j-1) + q^(j-3) + ⋯ + q^(1-j)`. The formula
uses no division, so it applies to the indeterminate of `ℤ[q, q⁻¹]` as well as to a complex root
of unity.
-/

/-- The quantum factorial `[k]_q! = [k]_q [k-1]_q ⋯ [2]_q [1]_q` of a natural number `k` at a
unit `q` of a commutative ring `R`. The `(j+1)`-st factor is the quantum integer
`[j+1]_q = q^j + q^(j-2) + ⋯ + q^(-j)`, which equals `(q^(j+1) - q^(-(j+1))) / (q - q⁻¹)`
whenever `q - q⁻¹` is invertible; the empty product gives `[0]_q! = 1`. Taking `q` to be the
indeterminate of `ℤ[q, q⁻¹]` gives the generic quantum factorial, a Laurent polynomial, and taking
`q = exp(π √-1 / N)` in `ℂ` gives its value at that root of unity.

See more: murakami-murakami-colored-jones-volume p.5
See more: khovanov-lauda-i p.11 -/
def Units.quantumFactorial {R : Type*} [CommRing R] (q : Rˣ) (k : ℕ) : R :=
  ∏ j ∈ Finset.range k, ∑ i ∈ Finset.range (j + 1), ((q ^ ((j : ℤ) - 2 * (i : ℤ)) : Rˣ) : R)
