import Canon.Hyperbolic.Lobachevsky
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Nat.GCD.Basic

/-!
# Milnor's conjecture on the independence of the values of the Lobachevsky function

The values of the Lobachevsky function `Λ` at the rational multiples of `π` satisfy many linear
relations with rational coefficients: `Λ` is odd, it has period `π`, and it satisfies the
multiplication formulas `Λ(nθ) = n ∑_k Λ(θ + kπ/n)`. Among the angles `πj/N` with a fixed
denominator `N`, these relations express every value through the values with `0 < j < N/2` and
`j` prime to `N`. Milnor conjectured that no rational linear relation is left among the latter.

## Main definitions

* `Hyperbolic.MilnorConjectureB.Index N`: the set of the natural numbers `j` with `0 < j < N/2`
  that are prime to `N`.
* `Hyperbolic.MilnorConjectureB.values N`: the family of the numbers `Λ(πj/N)`, for `j` in this
  set.
* `Hyperbolic.MilnorConjectureB N`: this family is linearly independent over the rational numbers.
  The conjecture is that this is so for every `N ≥ 3`.
-/

namespace Hyperbolic

open Real

/-- The index set of the family of values for the denominator `N`: the natural numbers `j` with
`0 < j`, `2j < N` and `gcd(j, N) = 1`. -/
abbrev MilnorConjectureB.Index (N : ℕ) : Type :=
  {j : ℕ // 0 < j ∧ 2 * j < N ∧ j.Coprime N}

/-- The real numbers `Λ(πj/N)`, where `Λ` is the Lobachevsky function, as a family indexed by
the natural numbers `j` with `0 < j < N/2` and `gcd(j, N) = 1`. -/
noncomputable def MilnorConjectureB.values (N : ℕ) : MilnorConjectureB.Index N → ℝ :=
  fun j => lobachevsky (π * j.1 / N)

/-- **Milnor's conjecture (B)** for the denominator `N`: the real numbers `Λ(πj/N)`, where `Λ` is
the Lobachevsky function and `j` runs through the integers with `0 < j < N/2` and `gcd(j, N) = 1`,
are linearly independent over the rational numbers, that is, a combination of them with rational
coefficients is zero only if all its coefficients are zero.  Milnor conjectured this for every
integer `N ≥ 3`.  The conjecture is open; here it is only stated.

See more: thurston-gt3m-notes p.173
See more: thurston-gt3m-notes p.173
Convention: the denominator `N` is fixed, and the conjecture is the assertion for every `N ≥ 3`; for `N < 3` there is no such `j`, so nothing is asserted. -/
def MilnorConjectureB (N : ℕ) : Prop :=
  LinearIndependent ℚ (MilnorConjectureB.values N)

end Hyperbolic
