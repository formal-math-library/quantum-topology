/-
The contribution of the trivial connection to the coloured Jones polynomial of a knot.
-/
import Canon.ColoredJones.OfLink
import Mathlib.RingTheory.PowerSeries.Binomial

/-!
# The trivial connection in the coloured Jones polynomial

For a knot `K` and a colour `N` the coloured Jones polynomial `J_N(K; q) = [N] V_N(K; q)`, in the
normalisation in which the unknot has the value `[N] = (q^{N/2} - q^{-N/2}) / (q^{1/2} - q^{-1/2})`,
is a Laurent polynomial in `q^{1/2}`.  Putting `q = 1 + h`, with the binomial series for the roots
of `1 + h`, turns it into a power series in `h` with rational coefficients.

## Main definition

* `ColoredJones.trivialConnectionExpansion K N`: this power series.
-/

noncomputable section

namespace ColoredJones

open scoped Manifold

open LaurentPolynomial PowerSeries

/-- The binomial series of `(1 + h)^{1/4}`, as a unit of `ℚ⟦h⟧`. -/
def fourthRootOneAddX : ℚ⟦X⟧ˣ where
  val := binomialSeries ℚ (1 / 4 : ℚ)
  inv := binomialSeries ℚ (-1 / 4 : ℚ)
  val_inv := by rw [← binomialSeries_add]; norm_num
  inv_val := by rw [← binomialSeries_add]; norm_num

/-- The expansion at `q = 1` of a Laurent polynomial in `T = q^{1/4}` in powers of `h = q - 1`:
the ring map that sends `T` to `(1 + h)^{1/4}`. -/
def expandFourthRoot : ℤ[T;T⁻¹] →+* ℚ⟦X⟧ :=
  LaurentPolynomial.eval₂ (algebraMap ℤ ℚ⟦X⟧) fourthRootOneAddX

/-- The quantum integer `[N] = ∑_{j < N} q^{(N - 1 - 2j)/2}` written in `T = q^{1/4}`: the
coloured Jones polynomial of the unknot that is not divided by itself. -/
def unknotPolynomial (N : ℕ) : ℤ[T;T⁻¹] :=
  ∑ j ∈ Finset.range N, T (2 * ((N : ℤ) - 1 - 2 * j))

/-- The **trivial connection contribution** `J_N^{(tr)}(K, q)` to the coloured Jones polynomial
of a knot `K` in the colour `N`: the formal power series in `h = q - 1` with rational
coefficients that `J_N(K; q) = [N] V_N(K; q)` becomes when `q = 1 + h` and
`q^{1/2} = (1 + h)^{1/2}` is the binomial series.  Here `V_N(K; q)`, with the value `1` on the
unknot, is `ColoredJones.ofLink K N`, so that the unknot gives the expansion of `[N]`.

See more: gukov-a-polynomial p.46
See more: gukov-a-polynomial p.45
See more: gukov-a-polynomial p.46
Convention: `K` is a smooth knot of `S³ ⊂ ℝ⁴`; `N` is the dimension of the colour, and `N = 0`, outside the source's range, gives `0`; `J_N` is read in `T = q^{1/4}`, sent to the binomial series `(1 + h)^{1/4}`, whose square is the source's `(1 + h)^{1/2}`; `q` is as in `ColoredJones.ofLink`, so the right-handed trefoil has `V_2 = q⁻¹ + q⁻³ - q⁻⁴`. -/
def trivialConnectionExpansion
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (N : ℕ) : ℚ⟦X⟧ :=
  expandFourthRoot (unknotPolynomial N * ofLink K N)

end ColoredJones

end
