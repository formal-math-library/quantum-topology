/-
Lean contradicts our formal reading of the claim of an asymptotic expansion with polynomials in the logarithm of the level.
-/
import Canon.Gauge.AsymptoticExpansion.Statements
import Canon.Lemmas.FurtherProofs.FigureEightSurgery.Proofs.Refutation

/-!
# The asymptotic expansion with polynomials in the logarithm: Lean contradicts our formal reading

The claim of `Gauge.exists_asymptotic_expansion_quantumInvariant` is that the quantum invariants of
every closed 3-manifold have an expansion in half-integral powers of the level, with phases from the
values of the Chern-Simons functional and with polynomials in the logarithm of the level for
coefficients.

**The witness.**  Let `M_p` be the result of the surgery with the framing `0` on the connected sum
of `p` figure-eight knots, and take the group `SU(2)`.  When `3` divides the level `r`, the coloured
Jones values of the figure-eight knot have a peak at the dimension `r / 3`, where two critical
points of the phase meet, and its width is of the order of `r ^ (1 / 3)`.  So the invariants of
`M_16` and `M_32` cannot both have the size of a half-integral power of `r` times a power of
`log r`.

## Main results

* `Gauge.exists_asymptotic_expansion_quantumInvariant_refuted`: **the claim, as we read and formalise it, fails in Lean.**
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

namespace Gauge

/-- **The quantum `SU(2)` invariants have no such expansion in general.**  This is the negation of
`Gauge.exists_asymptotic_expansion_quantumInvariant`.

Route: the surgeries on sums of figure-eight knots and their invariants
(`FurtherProofs.FigureEight.exists_isValue_div`), whose growth no expansion has
(`FurtherProofs.FigureEight.false_of_hasExpansion`). -/
theorem exists_asymptotic_expansion_quantumInvariant_refuted :
    ¬ ∀ {n : ℕ} (G : Submonoid (Matrix (Fin n) (Fin n) ℂ)) (_ : IsCompactSimplyConnectedSimple G)
      {ι : Type} [Fintype ι] [DecidableEq ι] (C : QuantumGroup.CartanDatum ι) (_ : C.IsSimple)
      (_ : HasCartanType G C.cartan)
      {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M)
      {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N] (oN : Manifold.Orientation (𝓡 3) N)
      (_ : Nonempty (N ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯
        Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      (∀ r : ℕ, C.dualCoxeterNumber ≤ r →
        (∃ z : ℂ, WRT.Lie.IsValue C (Complex.exp (2 * Real.pi * Complex.I /
          (2 * C.rootLengthRatio * C.index * r))) M o z) ∧
        (∃ z₀ : ℂ, WRT.Lie.IsValue C (Complex.exp (2 * Real.pi * Complex.I /
          (2 * C.rootLengthRatio * C.index * r))) N oN z₀) ∧
        ∀ z₀ : ℂ, WRT.Lie.IsValue C (Complex.exp (2 * Real.pi * Complex.I /
          (2 * C.rootLengthRatio * C.index * r))) N oN z₀ → z₀ ≠ 0) ∧
      ∃ (m : ℕ) (c : Fin (m + 1) → ℝ), c 0 = 0 ∧
        Function.Injective (fun j => (c j : AddCircle (1 : ℝ))) ∧
        Set.range (fun j => (c j : AddCircle (1 : ℝ))) = flatChernSimonsValues o G ∧
        ∃ (d : Fin (m + 1) → ℤ) (b : Fin (m + 1) → ℕ → Polynomial ℂ),
          ∀ E : ℕ, ∃ cE pE : ℝ, ∀ r : ℕ, C.dualCoxeterNumber ≤ r → ∀ z z₀ : ℂ,
            WRT.Lie.IsValue C (Complex.exp (2 * Real.pi * Complex.I /
              (2 * C.rootLengthRatio * C.index * r))) M o z →
            WRT.Lie.IsValue C (Complex.exp (2 * Real.pi * Complex.I /
              (2 * C.rootLengthRatio * C.index * r))) N oN z₀ →
            ‖z / z₀ -
                ∑ j, Complex.exp (2 * Real.pi * Complex.I * r * c j) *
                  (((r : ℝ) ^ ((d j : ℝ) / 2) : ℝ) : ℂ) *
                  ∑ e ∈ Finset.range (E + 1),
                    (b j e).eval (Real.log r : ℂ) * (((r : ℝ) ^ (-(e : ℝ) / 2) : ℝ) : ℂ)‖ ≤
              cE * (1 + Real.log r) ^ pE *
                (r : ℝ) ^ ((⨆ j, (d j : ℝ) / 2) - (E + 1) / 2) :=
  FurtherProofs.FigureEight.not_forall_exists_asymptotic_expansion_quantumInvariant

end Gauge

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
