import Canon.Hyperbolic.Lobachevsky
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Milnor's conjecture on the relations between the values of the Lobachevsky function

The Lobachevsky function `Λ` is odd, it has period `π`, and it satisfies the multiplication
formulas `Λ(nθ) = n ∑_j Λ(θ + jπ/n)`. Each of these identities gives linear relations between
the values of `Λ` at the rational multiples of `π`. Milnor conjectured that every linear
relation with rational coefficients between these values is a consequence of them.

Formal combinations of the angles `πq`, `q ∈ ℚ`, are finitely supported functions on `ℚ` with
rational values; the symbol `[q]` is `Finsupp.single q 1`.

## Main definitions

* `Hyperbolic.MilnorConjectureA.eval`: the linear map that sends a formal combination
  `∑ x_q [q]` to the real number `∑ x_q Λ(πq)`.
* `Hyperbolic.MilnorConjectureA.relations`: the formal combinations that express the period,
  the oddness and the multiplication formulas.
* `Hyperbolic.MilnorConjectureA N`: every formal combination of angles `πj/N` that the first sends
  to zero lies in the span of the second. The conjecture is that this is so for every `N`.
-/

namespace Hyperbolic

open Real

/-- The evaluation of formal combinations of rational multiples of `π`: the `ℚ`-linear map that
sends the symbol `[q]` to the value `Λ(πq)` of the Lobachevsky function, so that `∑ x_q [q]` goes
to `∑ x_q Λ(πq)`. -/
noncomputable def MilnorConjectureA.eval : (ℚ →₀ ℚ) →ₗ[ℚ] ℝ :=
  Finsupp.linearCombination ℚ fun q : ℚ => lobachevsky (π * q)

/-- The formal combinations, for all rational numbers `q` and all integers `n ≠ 0`,
`[q + 1] - [q]`, which stands for the period `π` of the Lobachevsky function;
`[-q] + [q]`, which stands for its oddness; and `[nq] - n ∑_{j=0}^{|n|-1} [q + j/n]`, which
stands for the multiplication formula `Λ(nθ) = n ∑_j Λ(θ + jπ/n)`. -/
def MilnorConjectureA.relations : Set (ℚ →₀ ℚ) :=
  {x | ∃ q : ℚ, x = Finsupp.single (q + 1) 1 - Finsupp.single q 1} ∪
    {x | ∃ q : ℚ, x = Finsupp.single (-q) 1 + Finsupp.single q 1} ∪
    {x | ∃ (n : ℤ) (q : ℚ), n ≠ 0 ∧
      x = Finsupp.single (n * q) 1 -
        (n : ℚ) • ∑ j ∈ Finset.range n.natAbs, Finsupp.single (q + j / n) 1}

/-- **Milnor's conjecture (A)** for the denominator `N`: every formal combination `x = ∑ x_q [q]` of
rational numbers `q` whose denominators divide `N`, with rational coefficients, such that
`∑ x_q Λ(πq) = 0`, where `Λ` is the Lobachevsky function, lies in the `ℚ`-linear span of the
combinations `[q + 1] - [q]`, `[-q] + [q]` and `[nq] - n ∑_{j=0}^{|n|-1} [q + j/n]`, for `q`
rational and `n ≠ 0` an integer.  Milnor conjectured this for all rational numbers `q`, that is, for
every `N`: every linear relation with rational coefficients between the values of `Λ` at the
rational multiples of `π` follows from the period `π` of `Λ`, its oddness and its multiplication
formulas.  The conjecture is open; here it is only stated.

See more: thurston-gt3m-notes p.173
See more: thurston-gt3m-notes p.173
Convention: a bound `N` for the denominators is fixed, and the conjecture is the assertion for every `N`; every integer divides `0`, so `N = 0` puts no bound on the denominators and gives the conjecture itself. -/
def MilnorConjectureA (N : ℕ) : Prop :=
  ∀ x : ℚ →₀ ℚ, (∀ q ∈ x.support, q.den ∣ N) → MilnorConjectureA.eval x = 0 →
    x ∈ Submodule.span ℚ MilnorConjectureA.relations

end Hyperbolic
