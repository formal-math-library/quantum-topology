/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.Positivity.Statements
import Canon.Bridge.Proofs.Cluster.Positivity.OfWalls
import Canon.Bridge.Proofs.Cluster.Positivity.Walls

/-!
# Proof of positivity for skew-symmetric cluster algebras
-/

open MvPolynomial

noncomputable section

-- the instance with which the statement was elaborated
attribute [local instance 10] NormMulClass.toNoZeroDivisors

namespace Cluster

/-- **Lee–Schiffler positivity.** The expansion of every cluster variable in every cluster has
non-negative integer coefficients.

Route: Gross, Hacking, Keel and Kontsevich's scattering diagrams. Principal coefficients give a
compatible pair (`Cluster.SkewSymmetrizableSeed.exists_quantumSeed_principal`), whose quantum seeds
lift those of the given pattern (`Cluster.SkewSymmetrizableSeed.exists_quantumLift`) and whose
scattering series has, at `v = 1`, wall functions with non-negative coefficients
(`Cluster.IsScalarCompatible.evalOne_coeff_wallProductAt_nonneg`), being products of
`(1 + X ^ j) ^ e` with `e ≥ 0` (`Cluster.IsConsistentFamily.isGoodExponent_eulerExponent`); so the
monomial of a variable, a Laurent polynomial in every cluster by the Laurent phenomenon
(`Canon.QuantumSeed.quantumClusterAlgebra_le_upper`) and the theta function of its own chamber
(`Canon.QuantumSeed.isThetaSeries_one`), seen through the chambers between two seeds
(`Canon.QuantumSeed.exists_isSeenThrough`) and transported across the walls as a sum over broken
lines (`Cluster.IsScalarCompatible.map_lineSum_eq_transportedTheta`,
`Cluster.IsScalarCompatible.exists_laurentHom_eq_coeff_transportFamily`), has non-negative
coefficients (`Canon.QuantumSeed.exists_expansion_evalOne_nonneg`,
`Cluster.clusterVariable_eq_sum_monomial_nat_of_walls`). Departure: Lee and Schiffler argue by a
combinatorial formula for rank two sub-cluster algebras; and the positivity of the walls is proved
by sorting products of rank two pentagon identities by slope at each joint, not by perturbing the
walls. -/
theorem clusterVariable_eq_sum_monomial_nat_proved {m : ℕ} {ex : Finset (Fin m)}
    (_hex : ex.Nonempty) (B : Matrix (Fin m) ex ℤ)
    (hB : (principalPart B).transpose = -principalPart B)
    (S T : (Fin m → FractionRing (MvPolynomial (Fin m) ℚ)) × Matrix (Fin m) ex ℤ)
    (hS : SkewSymmetrizableSeed.LabelledReachable
      (fun i => algebraMap (MvPolynomial (Fin m) ℚ) (FractionRing (MvPolynomial (Fin m) ℚ)) (X i),
        B) S)
    (hT : SkewSymmetrizableSeed.LabelledReachable
      (fun i => algebraMap (MvPolynomial (Fin m) ℚ) (FractionRing (MvPolynomial (Fin m) ℚ)) (X i),
        B) T)
    (j : ex) :
    T.1 j ∈ nonnegativeLaurent S.1 := by
  obtain ⟨P, hP⟩ : ∃ P : (Fin m → ℤ) →₀ ℕ, T.1 j =
      P.sum fun a c => (c : FractionRing (MvPolynomial (Fin m) ℚ)) * ∏ i, S.1 i ^ a i := by
    refine clusterVariable_eq_sum_monomial_nat_of_walls ?_ (fun i k => congrFun (congrFun hB k) i)
      hS hT j
    intro ι _ _ ex B Λ h v hv 𝔇 h𝔇 n hn y hy N k hk
    exact h.evalOne_coeff_wallProductAt_nonneg (by simpa using map_laurentHom_pow hv 1) h𝔇 hn hy hk
  rw [hP]
  refine sum_mem fun a _ => mul_mem (natCast_mem _ _) (prod_mem fun i _ => ?_)
  have hu : S.1 i ∈ nonnegativeLaurent S.1 := Subsemiring.subset_closure (Or.inl ⟨i, rfl⟩)
  have hi : (S.1 i)⁻¹ ∈ nonnegativeLaurent S.1 := Subsemiring.subset_closure (Or.inr ⟨i, rfl⟩)
  obtain ⟨c, hc | hc⟩ := (a i).eq_nat_or_neg <;> rw [hc]
  · exact zpow_natCast (S.1 i) c ▸ pow_mem hu c
  · rw [_root_.zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_mem hi c

end Cluster
