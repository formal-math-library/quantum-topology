import Canon.Export.Invariant.CyclotomicExpansions.Statements
import Canon.WRT.Unified.Proofs.CyclotomicExpansion

/-!
# Cyclotomic expansions of the Ohtsuki series: proof

The congruences modulo powers of `X` of the proved expansion are those of a cyclotomic
expansion.

## Main results

* `Export.exists_two_cyclotomicExpansions_proved`
-/

open scoped Manifold ContDiff LaurentPolynomial

universe u

namespace Export

/-- An integral homology sphere has an Ohtsuki series, and every Ohtsuki series has two different
cyclotomic expansions.

Route: Habiro's expansion, proved in this library as
`WRT.exists_cyclotomic_expansion_of_isOhtsukiSeries_proved` (from
`Canon.QuantumInvariant.exists_cyclotomicExpansion_proved`); its congruences modulo the powers of
`X` are those of a cyclotomic expansion at `q = 1 + X`. -/
theorem exists_two_cyclotomicExpansions_proved (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    (∃ x : PowerSeries ℤ, WRT.IsOhtsukiSeries M o x) ∧
      ∀ x : PowerSeries ℤ, WRT.IsOhtsukiSeries M o x →
        ∃ (q : (PowerSeries ℚ)ˣ) (c c' : ℕ → ℤ[T;T⁻¹]),
          (q : PowerSeries ℚ) = 1 + PowerSeries.X ∧ c ≠ c' ∧
            IsCyclotomicExpansion q (PowerSeries.map (Int.castRingHom ℚ) x) c ∧
            IsCyclotomicExpansion q (PowerSeries.map (Int.castRingHom ℚ) x) c' := by
  obtain ⟨hex, hall⟩ := WRT.exists_cyclotomic_expansion_of_isOhtsukiSeries_proved M o hM
  refine ⟨hex, fun x hx => ?_⟩
  obtain ⟨q, c, c', hq, hne, h⟩ := hall x hx
  have h0 : PowerSeries.constantCoeff (q : PowerSeries ℚ) = 1 := by simp [hq]
  exact ⟨q, c, c', hq, hne, ⟨h0, (h c (Or.inl rfl)).1⟩, ⟨h0, (h c' (Or.inr rfl)).1⟩⟩

end Export
