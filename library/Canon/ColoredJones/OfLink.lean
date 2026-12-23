/-
The coloured Jones polynomials of a link in the 3-sphere.
-/
import Canon.Braid.Closure
import Canon.ColoredJones.Braid
import Canon.Knot.Sphere

/-!
# The coloured Jones polynomials of a link

The `N`-dimensional coloured Jones polynomial of a link in the 3-sphere is computed from a braid
that presents the link: it is the normalised polynomial `ColoredJones.normalized` of a braid word
whose closed braid, a link of `ℝ³`, is the link up to isotopy in the 3-sphere, and it does not
depend on the word.

## Main definition

* `ColoredJones.ofLink L N`: the coloured Jones polynomial `J_N(L; q)` of an oriented link `L` in
  the 3-sphere with at least one component, a Laurent polynomial in `T = q^{1/4}` with integer
  coefficients, with the value `1` on the unknot.
-/

open scoped Manifold

open LaurentPolynomial

namespace ColoredJones

open Classical in
/-- The **coloured Jones polynomial** `J_N(L; q)` of an oriented link `L` in the 3-sphere with at
least one component, for the `N`-dimensional irreducible representation of `U_q(sl₂)` on every
component, with the value `1` on the unknot: a Laurent polynomial in `T = q^{1/4}` with integer
coefficients.  The link is presented by a braid: a braid word `w` on `m` strands presents `L` when
its braid has a closure `L₀`, a link of `ℝ³`, whose image in the 3-sphere `ℝ³ ∪ {∞}` is isotopic
to `L`.  Then `J_N(L; q)` is the normalised polynomial `ColoredJones.normalized N m w` of the word
with `T⁻¹` in place of `T`: it is the Laurent polynomial `P` such that every word that presents
`L` gives `P`.  Every link with a component is presented by a braid word (Alexander's theorem),
and all braid words that present it give the same polynomial (Markov's theorem), so there is
exactly one such `P`.

See more: murakami-intro-volume-conjecture p.8
Convention: `T = q^{1/4}`, `q` the source's, the inverse of Jones's `t` (right-handed trefoil: `J_2 = q⁻¹ + q⁻³ - q⁻⁴`), so `T⁻¹` for the `T` of `ColoredJones.normalized`; `L` is a smooth oriented link in `S³ ⊂ ℝ⁴`, not empty: there the formula gives `{1}/{N}`; `0` if no unique `P` (never) and for `N = 0`. -/
noncomputable def ofLink {k : ℕ} [NeZero k]
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) (N : ℕ) :
    ℤ[T;T⁻¹] :=
  if h : ∃! P : ℤ[T;T⁻¹], ∀ (m : ℕ) (w : List (Fin (m - 1) × Bool))
      (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k),
      Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) L₀ → L₀.toSphere.IsotopicB L →
        invert (normalized N m w) = P
  then h.choose else 0

end ColoredJones
