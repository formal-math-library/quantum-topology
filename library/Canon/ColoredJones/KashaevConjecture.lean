/-
Kashaev's volume conjecture for a knot, in the form with the coloured Jones polynomials.
-/
import Canon.ColoredJones.OfLink
import Canon.Hyperbolic.Volume
import Canon.Knot.Complement
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Kashaev's volume conjecture for a knot

Kashaev conjectured that his invariants `⟨K⟩_N` of a hyperbolic knot `K` grow exponentially in
`N`, at a rate given by the hyperbolic volume of the complement of the knot.  By the theorem of
Murakami and Murakami the invariant `⟨K⟩_N` is the value at `q = exp (2πi/N)` of the coloured
Jones polynomial of `K` for the colour `N`, so that the conjecture is a statement on these
values.  This file names the assertion of the conjecture for one knot.

## Main definitions

* `ColoredJones.kashaevTerm K N`: the real number `2π log |J_N(K; exp (2πi/N))| / N`.
* `ColoredJones.KashaevConjectureFor K`: the numbers `ColoredJones.kashaevTerm K N` tend to the
  hyperbolic volume of the complement of `K` as `N` tends to infinity.
-/

open scoped Manifold Real

open LaurentPolynomial

namespace ColoredJones

/-- The term `2π log |J_N(K; exp (2πi/N))| / N` of the sequence of Kashaev's volume conjecture,
for a knot `K` of the 3-sphere: `J_N(K; q)` is the coloured Jones polynomial
`ColoredJones.ofLink K N` of the colour `N`, with the value `1` on the unknot, a Laurent
polynomial in `T = q^{1/4}`, taken at `T = exp (2πi/(4N))`. -/
noncomputable def kashaevTerm
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (N : ℕ) : ℝ :=
  2 * π * Real.log ‖eval₂ (Int.castRingHom ℂ)
    (Units.mk0 (Complex.exp (2 * π * Complex.I / N / 4)) (Complex.exp_ne_zero _))
    (ofLink K N)‖ / N

/-- The knot `K` of the 3-sphere has the property that **Kashaev's volume conjecture**, in the
form with the coloured Jones polynomials, asserts of every hyperbolic knot: the sequence
`2π log |J_N(K; exp (2πi/N))| / N` converges, as `N` tends to infinity, to the hyperbolic volume
of the complement of `K` in the 3-sphere.  Here `J_N(K; q)` is the coloured Jones polynomial of
`K` for the colour `N`, with the value `1` on the unknot, and its value at the root of unity
`q = exp (2πi/N)` is Kashaev's invariant `⟨K⟩_N`.  A knot is hyperbolic when its complement has a
complete hyperbolic metric of finite volume; the conjecture is that every hyperbolic knot has
the property.

See more: murakami-intro-volume-conjecture p.16
See more: murakami-intro-volume-conjecture p.17
See more: murakami-intro-volume-conjecture p.16
Convention: the source takes hyperbolic `K`, `N ≥ 2`: here any knot, the volume read as a real number, `0` if not hyperbolic (it has the property if the limit is `0`); terms of `N < 2` do not change the limit; `log 0 = 0`; `J_N` is `ColoredJones.ofLink K N` at `T = exp(2πi/(4N))`, `T⁴ = q = exp(2πi/N)`. -/
def KashaevConjectureFor
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  Filter.Tendsto (kashaevTerm K) Filter.atTop (nhds (Hyperbolic.volume ↥K.complement).toReal)

end ColoredJones
