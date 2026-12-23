import Canon.Export.Invariant.CyclotomicExpansion
import Canon.Manifold3.HomologySphere
import Canon.WRT.OhtsukiSeries
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Cyclotomic expansions of the Ohtsuki series

The Ohtsuki series of an integral homology sphere has more than one cyclotomic expansion.
-/

open scoped Manifold ContDiff LaurentPolynomial

universe u

namespace Export

/-- An integral homology sphere `M` has an Ohtsuki series, and every such series has two
different cyclotomic expansions at `q = 1 + X`: two different sequences of integer Laurent
polynomials, each satisfying `Export.IsCyclotomicExpansion`.

Catalogue: qt-thm-w-export-exists-cyclotomicexpansion-proved
Convention: `X` stands for `q - 1`, the series is read as a formal power series over `ℚ`, and `M` is smooth; no condition at roots of unity is part of an expansion, as none is stated. -/
theorem exists_two_cyclotomicExpansions (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    (∃ x : PowerSeries ℤ, WRT.IsOhtsukiSeries M o x) ∧
      ∀ x : PowerSeries ℤ, WRT.IsOhtsukiSeries M o x →
        ∃ (q : (PowerSeries ℚ)ˣ) (c c' : ℕ → ℤ[T;T⁻¹]),
          (q : PowerSeries ℚ) = 1 + PowerSeries.X ∧ c ≠ c' ∧
            IsCyclotomicExpansion q (PowerSeries.map (Int.castRingHom ℚ) x) c ∧
            IsCyclotomicExpansion q (PowerSeries.map (Int.castRingHom ℚ) x) c' :=
  sorry

end Export
