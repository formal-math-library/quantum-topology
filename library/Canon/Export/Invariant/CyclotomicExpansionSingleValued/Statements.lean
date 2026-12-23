import Canon.Export.Invariant.CyclotomicExpansion
import Canon.Manifold3.HomologySphere
import Canon.WRT.OhtsukiSeries
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Two cyclotomic expansions of one Ohtsuki series

For an oriented integral homology sphere we compare sequences of integral Laurent polynomials
through the sums that they give at `q = exp h`.
-/

open scoped Manifold ContDiff LaurentPolynomial

universe u

namespace Export

/-- An oriented integral homology sphere `M` has an Ohtsuki series whose expansion `s` in `h`,
under `q - 1 = exp h - 1`, has two distinct cyclotomic expansions: each is a sequence of integral
Laurent polynomials, evaluated at `q = exp h`.

Catalogue: qt-thm-w-export-exists-cyclotomicexpansion-of-singlevalued
Convention: `s` is the series in `q - 1` at `q - 1 = exp h - 1`; the `n`-th factor, cut off in the text, is `(q - 1) ⋯ (qⁿ - 1)`, `(q; q)ₙ` up to the sign `(-1)ⁿ`, which the polynomials absorb; presentation and single values (levels positive, `A` primitive of order `4r`) hold, so are not assumed. -/
theorem exists_two_cyclotomicExpansions_of_singleValued (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    ∃ s : PowerSeries ℚ,
      (∃ x : PowerSeries ℤ, WRT.IsOhtsukiSeries M o x ∧
        s = PowerSeries.subst (PowerSeries.exp ℚ - 1)
          (PowerSeries.map (Int.castRingHom ℚ) x)) ∧
      ∃ (q : (PowerSeries ℚ)ˣ) (c c' : ℕ → ℤ[T;T⁻¹]),
        (q : PowerSeries ℚ) = PowerSeries.exp ℚ ∧ c ≠ c' ∧
          IsCyclotomicExpansion q s c ∧ IsCyclotomicExpansion q s c' :=
  sorry

end Export
