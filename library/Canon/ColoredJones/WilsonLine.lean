/-
The expectation value of a Wilson line in Chern–Simons theory, as a value of the coloured Jones
polynomial.
-/
import Canon.ColoredJones.OfLink
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The expectation value of a Wilson line in `SU(2)` Chern–Simons theory

In Chern–Simons gauge theory on the 3-sphere with gauge group `SU(2)` and level `k`, a knot `K`
that carries the irreducible representation of dimension `N` gives an observable, the Wilson
line, and its expectation value is a value of the coloured Jones polynomial of `K`: the
polynomial of the colour `N`, with the value `[N]` on the unknot, at `q = exp (2πi/k)`.  The path
integral that the expectation value stands for is not constructed; the number is defined by the
polynomial.

## Main definition

* `ColoredJones.wilsonLineExpectation K N k`: the complex number `J_N(K, exp (2πi/k))`.
-/

open scoped Manifold Real

open LaurentPolynomial

namespace ColoredJones

/-- The **expectation value of the Wilson line** of a knot `K` of the 3-sphere in Chern–Simons
theory with gauge group `SU(2)`, where `K` carries the irreducible representation of spin `j`,
of dimension `N = 2j + 1`, and `k` is the level: the complex number `J_N(K, exp (2πi/k))`.  Here
`J_N(K, q)` is the coloured Jones polynomial of `K` for the colour `N` that has the value
`[N] = q^{(N-1)/2} + q^{(N-3)/2} + ⋯ + q^{-(N-1)/2}` on the unknot: the quantum integer `[N]`
times the polynomial `ColoredJones.ofLink K N`, which has the value `1` on the unknot.  It is a
Laurent polynomial in `q^{1/2}`, written in the variable `T = q^{1/4}`, and the expectation value
is its value at `T = exp (2πi/(4k))`, where `q^{1/2} = exp (πi/k)` and `q = exp (2πi/k)`.

See more: gukov-a-polynomial p.39
See more: gukov-a-polynomial p.40
See more: gukov-a-polynomial p.39
Convention: the source has `N ≥ 1`, `k ≠ 0`: `N = 0` gives `0`, and `k = 0` takes `T = 1`; the path integral is not constructed; `q` is that of `ColoredJones.ofLink`, the inverse of Jones's `t` (right-handed trefoil: `J_2 = (q^{1/2} + q^{-1/2})(q⁻¹ + q⁻³ - q⁻⁴)`); `K` is a smooth oriented knot in `S³ ⊂ ℝ⁴`. -/
noncomputable def wilsonLineExpectation
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (N : ℕ) (k : ℤ) :
    ℂ :=
  eval₂ (Int.castRingHom ℂ)
    (Units.mk0 (Complex.exp (2 * π * Complex.I / k / 4)) (Complex.exp_ne_zero _))
    (QuantumGroup.qInt v N * ofLink K N)

end ColoredJones
