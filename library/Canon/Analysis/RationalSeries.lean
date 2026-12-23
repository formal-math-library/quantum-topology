/-
Rational functions given by their expansions at infinity: poles and values.
-/
import Canon.LinearAlgebra.Matrix.MinimalPolynomial.LinearRecurrence
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.Basic

/-!
# Rational functions given by their expansions at infinity

A sequence `c₀, c₁, …` of vectors is the series `∑ r, c r u^(-r-1)`, a power series in `u⁻¹`
without constant term.  A polynomial `g` with `g(u) ∑ r, c r u^(-r-1)` a polynomial in `u` is a
generating polynomial of the sequence, `LinearRecurrence.IsGeneratingPoly`.  If there is one that
is not zero, the series is the expansion at infinity of a rational function, whose poles are the
common roots of these polynomials and whose value at any other point is found with one of them.

## Main definitions

* `RationalSeries.poles c`: the poles of the rational function with expansion `c`.
* `RationalSeries.value c u`: its value at `u`.
-/

open Polynomial

namespace RationalSeries

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The polynomial part of `g(u) ∑ r, c r u^(-r-1)`, evaluated at `u`: the sum over the
coefficients `a_k` of `g` of `a_k ∑ r < k, u^(k-1-r) c r`.  For a generating polynomial `g` this
is the whole product. -/
noncomputable def numerator (c : ℕ → V) (g : ℂ[X]) (u : ℂ) : V :=
  g.sum fun k a => a • ∑ r ∈ Finset.range k, u ^ (k - 1 - r) • c r

/-- The set of the **poles of the rational function** whose expansion at infinity is
`∑ r, c r u^(-r-1)`: the numbers at which every polynomial `g` vanishes for which
`g(u) ∑ r, c r u^(-r-1)` is a polynomial in `u`.  For a series with matrix coefficients it is the
union of the poles of the entries.

See more: gautam-toledano-laredo-yangians-quantum-loop p.19
Convention: the rational function is given by the sequence of the coefficients of its expansion at infinity, with no constant term; if only the zero polynomial makes the series polynomial, so that it is not rational, every number counts as a pole. -/
def poles (c : ℕ → V) : Set ℂ :=
  {a | ∀ g : ℂ[X], LinearRecurrence.IsGeneratingPoly g c → g.eval a = 0}

open Classical in
/-- The **value at `u` of the rational function** whose expansion at infinity is
`∑ r, c r u^(-r-1)`: the polynomial `g(u) ∑ r, c r u^(-r-1)` divided by `g(u)`, for a polynomial
`g` which makes it one and does not vanish at `u`.  At a pole, where there is no such `g`, the
value is `0`.

See more: gautam-toledano-laredo-yangians-quantum-loop p.18
Convention: the value does not depend on the polynomial `g` chosen; at a pole, and everywhere if the series is not rational, it is `0`. -/
noncomputable def value (c : ℕ → V) (u : ℂ) : V :=
  if h : ∃ g : ℂ[X], LinearRecurrence.IsGeneratingPoly g c ∧ g.eval u ≠ 0 then
    (h.choose.eval u)⁻¹ • numerator c h.choose u
  else 0

end RationalSeries
