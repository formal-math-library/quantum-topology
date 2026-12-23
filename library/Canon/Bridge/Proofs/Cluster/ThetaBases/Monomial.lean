/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Cluster.Positivity.ClassicalSeeds
import Canon.Bridge.Proofs.Cluster.ThetaBases.Seeds

/-!
# Cluster monomials as theta series

A monomial with non-negative exponents at the exchangeable indices in the variables of a seed is
the sum of the series, at a point of the positive chamber, of the same combination of the vectors
of the seed.

## Main statements

* `Cluster.exists_lineSum_eq_clusterMonomial`.
-/

noncomputable section

open Matrix Finset MvPolynomial

namespace Cluster

open SkewSymmetrizableSeed ScatteringDiagram

variable {m : ℕ} {ex : Finset (Fin m)} {d : Fin m → ℕ+}

/-- A monomial with non-negative exponents at the exchangeable indices in the variables of a seed
reached from the variables is a finite sum of a series in the variables. -/
theorem exists_lineSum_eq_clusterMonomial {B : Matrix (Fin m) ex ℤ}
    {S : (Fin m → FractionRing (MvPolynomial (Fin m) ℚ)) × Matrix (Fin m) ex ℤ}
    (hS : LabelledReachable
      (fun i => algebraMap (MvPolynomial (Fin m) ℚ) (FractionRing (MvPolynomial (Fin m) ℚ)) (X i),
        B) S)
    (hB : IsScaledFullRank d B) {a : Fin m → ℤ} (ha : ∀ i ∈ ex, 0 ≤ a i) :
    ∃ g : Fin m → ℤ, ∀ 𝔇 : ScatteringDiagram (scaledMatrix d B) ℚ, 𝔇.IsClusterDiagram d →
      ∀ Q : Fin m → ℝ, IsGenericOn 0 Q → (∀ i ∈ ex, 0 < Q i) →
        (Function.support ((𝔇.rescale d).lineSum 1 (dualBasisPoint d g) Q)).Finite ∧
        ∑ᶠ ν : ex →₀ ℕ, algebraMap ℚ _ ((𝔇.rescale d).lineSum 1 (dualBasisPoint d g) Q ν) *
          ∏ i, algebraMap (MvPolynomial (Fin m) ℚ) (FractionRing (MvPolynomial (Fin m) ℚ)) (X i) ^
            (g + B *ᵥ (Nat.cast ∘ ν)) i = ∏ i, S.1 i ^ a i := by
  obtain ⟨v, hv⟩ := exists_isChamberVectors (d := d) (ex := ex) (Equiv.refl (Fin m))
    (fun _ => Iff.rfl) hS (fun U hU i => (isPositiveQuotient_of_labelledReachable hU i).ne_zero) hB
  exact ⟨∑ i, a i • v i, fun 𝔇 h Q hQ hQpos => hv.finsum_eq_prod hB ha h hQ hQpos⟩

end Cluster
