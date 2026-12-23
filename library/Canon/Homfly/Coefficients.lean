/-
The coefficients of the HOMFLY polynomial of an oriented link after the substitution `a = e ^ h`.
-/
import Canon.Homfly.Polynomial
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Cast.Defs

/-!
# The coefficients `p_{k,l}` of the HOMFLY polynomial

The HOMFLY polynomial of an oriented link is a finite sum of terms `c a ^ i z ^ l` with integers
`c`.  Putting `a = e ^ h` for a formal variable `h` turns every power `a ^ i` into the power
series `∑ k, i ^ k h ^ k / k !`, and the polynomial into a power series in `h` whose coefficients
are Laurent polynomials in `z` with rational coefficients.  The numbers `p_{k,l}` are the
coefficients of this series.

## Main definitions

* `Homfly.taylorCoeff L k l`: the coefficient `p_{k,l}` of `h ^ k z ^ l` for the oriented link
  `L`, a rational number.

## Implementation notes

The polynomial is `Homfly.polynomial L`, an element of `ℤ[l, l⁻¹, m, m⁻¹]` with the skein
relation `l⁻¹ P(L₊) - l P(L₋) = m P(L₀)`; the variables `a` and `z` of the relation
`a P(L₊) - a⁻¹ P(L₋) = z P(L₀)` are `l⁻¹` and `m`, so that a term `c l ^ j m ^ l` is
`c a ^ (-j) z ^ l` and contributes `c (-j) ^ k / k !` to the coefficient of `h ^ k z ^ l`.  No
power series is formed: the coefficient is given by this finite sum.
-/

open scoped Manifold

namespace Homfly

/-- The coefficient `p_{k,l}(L)` of the HOMFLY polynomial of an oriented link `L` of the 3-sphere
with at least one component, for a natural number `k` and an integer `l`: the HOMFLY polynomial
is written in the variables `a` and `z` for which the skein relation reads
`a P(L₊) - a⁻¹ P(L₋) = z P(L₀)`, the variable `a` is replaced by `e ^ h`, every power `a ^ i`
becoming the series `∑ k, i ^ k h ^ k / k !`, and `p_{k,l}(L)` is the coefficient of `h ^ k z ^ l`
in the result.  It is the sum of the rational numbers `c i ^ k / k !` over the terms `c a ^ i z ^ l`
of the polynomial with this power of `z`.

See more: cdm-vassiliev-book p.401
See more: cdm-vassiliev-book p.401
Convention: the polynomial is `Homfly.polynomial L`, whose inner variable `l` is `a⁻¹` and whose outer variable `m` is `z`, the source's relation being `a P(L₊) - a⁻¹ P(L₋) = z P(L₀)`, so a term with `l ^ j` has `a ^ (-j)`; the link has `n + 1` components in the 3-sphere, the source's case being a knot. -/
noncomputable def taylorCoeff {n : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ) (k : ℕ)
    (l : ℤ) : ℚ :=
  ((polynomial L).coeff l).coeff.sum fun j c => (c : ℚ) * ((-(j : ℚ)) ^ k / (k.factorial : ℚ))

end Homfly
