/-
The deformed limit of the coloured Jones polynomials of a knot.
-/
import Canon.ColoredJones.OfLink
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The `u`-deformed limit of the coloured Jones polynomials

In the volume conjecture the `N`-dimensional coloured Jones polynomial of a knot is taken at the
root of unity `exp (2πi/N)`.  When `2πi` is deformed to `u + 2πi` the values
`J_N(K; exp ((u + 2πi)/N))` may still grow exponentially with `N`, and the limit of
`log J_N(K; exp ((u + 2πi)/N)) / N` is the `u`-deformed limit of the coloured Jones polynomials
of the knot.  It is a complex number: its real part is the rate of growth of `|J_N|` and its
imaginary part is the rate at which the argument of `J_N` turns, so the logarithm is not taken
in a fixed branch but followed along `N`.

## Main definition

* `ColoredJones.IsDeformedLimit K u L`: the number `L` is the `u`-deformed limit of the coloured
  Jones polynomials of the knot `K` of the 3-sphere.

## Helpers

* `ColoredJones.IsDeformedLimit.logAlong z N`: the logarithm of a sequence `z` of complex numbers
  followed along the sequence.
* `ColoredJones.IsDeformedLimit.IsLogLimit z L`: the number `L` is the limit of `log (z N) / N`.
* `ColoredJones.deformedValue K u N`: the value `J_N(K; exp ((u + 2πi)/N))`.
-/

open scoped Manifold

namespace ColoredJones

namespace IsDeformedLimit

/-- The logarithm of a sequence `z` of complex numbers followed along the sequence: the sum of
the principal logarithms of the ratios `z (M + 1) / z M` for `M < N`.  When `z M ≠ 0` for all
`M ≤ N` it is a logarithm of `z N / z 0`, the one that moves from each term to the next by a
logarithm with imaginary part in `(-π, π]`; a ratio with a zero term adds nothing. -/
noncomputable def logAlong (z : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ M ∈ Finset.range N, Complex.log (z (M + 1) / z M)

/-- The number `L` is the limit of `log (z N) / N` for a sequence `z` of complex numbers: the
terms `z N` are not zero for all large `N` and `logAlong z N / N` tends to `L` as `N → ∞`.
Then `log |z N| / N` tends to the real part of `L`. -/
def IsLogLimit (z : ℕ → ℂ) (L : ℂ) : Prop :=
  (∀ᶠ N : ℕ in Filter.atTop, z N ≠ 0) ∧
    Filter.Tendsto (fun N : ℕ => logAlong z N / N) Filter.atTop (nhds L)

end IsDeformedLimit

/-- The value `J_N(K; exp ((u + 2πi)/N))` of the `N`-dimensional coloured Jones polynomial of
the knot `K` of the 3-sphere, a Laurent polynomial in `T = q^{1/4}`, at
`T = exp ((u + 2πi)/(4N))`. -/
noncomputable def deformedValue
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (u : ℂ) (N : ℕ) :
    ℂ :=
  LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
    (Units.mk0 (Complex.exp ((u + 2 * Real.pi * Complex.I) / N / 4)) (Complex.exp_ne_zero _))
    (ofLink K N)

/-- The **`u`-deformed limit of the coloured Jones polynomials** of a knot `K` of the 3-sphere,
for a complex number `u`: the number `L` is this limit when the values
`J_N(K; exp ((u + 2πi)/N))` of the `N`-dimensional coloured Jones polynomials of `K` are not
zero for all large `N` and `log J_N(K; exp ((u + 2πi)/N)) / N` tends to `L` as `N → ∞`, the
logarithm being followed along `N`.  For `u = 0` it is the limit of the volume conjecture.

See more: murakami-intro-volume-conjecture p.29
See more: murakami-intro-volume-conjecture p.29
Convention: `K` is a smooth oriented knot in `S³ ⊂ ℝ⁴`; `J_N` is `ColoredJones.ofLink K N`, `1` on the unknot, at `q^{1/4} = exp ((u + 2πi)/(4N))`; the limit is complex: `log J_N` is followed along `N`, the sum of the principal logarithms of the ratios `J_{M+1} / J_M`, `M < N`, and `J_N ≠ 0` for all large `N`; the real part of this logarithm is `log |J_N|` up to a constant, and the limit is `L` whenever `J_{N+1} / J_N` tends to `exp L` with `|Im L| < π`; a relation: there is no limit when the sequence does not converge. -/
def IsDeformedLimit
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (u L : ℂ) : Prop :=
  IsDeformedLimit.IsLogLimit (deformedValue K u) L

end ColoredJones
