/-
The cup product pairing of a closed oriented manifold is unimodular.
-/
import Canon.Bordism.Lagrangian
import Canon.Bridge.Proofs.Manifold.PoincareDualMap
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.SingularCohomology.FreeRank
import Canon.Lemmas.SingularCohomology.IntegralExtension

/-!
# The cup product pairing is unimodular

The integral cup product pairing of a closed oriented manifold, in complementary positive degrees,
identifies the cohomology in one degree modulo torsion with the dual of the cohomology in the other.

## Main results

* `Checks.CupPairing.apply_eq_zero_iff`: only the torsion classes pair to zero with every class.
* `Checks.CupPairing.surjective`: every homomorphism to the integers is the pairing with a class.
-/

open AlgebraicTopology BordismB BordismB.ClosedOrientedManifold
open scoped Manifold

namespace Checks.CupPairing

variable {p q : ℕ} {M : ClosedOrientedManifold (q + 1 + (p + 1))}
  {β : singularCohomologyB ℤ M.carrier ℤ (q + 1) →ₗ[ℤ]
    singularCohomologyB ℤ M.carrier ℤ (p + 1) →ₗ[ℤ] ℤ}

/-- A class pairs to zero with every class of the complementary degree exactly when it is
torsion. -/
theorem apply_eq_zero_iff (h : M.IsCupPairing ℤ β) (a : singularCohomologyB ℤ M.carrier ℤ (q + 1)) :
    β a = 0 ↔ ∃ m : ℤ, m ≠ 0 ∧ m • a = 0 := by
  constructor
  · intro ha
    obtain ⟨n, hn⟩ := exists_isHomologyFinite_of_compactSpace (𝓡 (q + 1 + (p + 1))) M.carrier
    refine exists_zsmul_eq_zero_of_kronecker_eq_zero (hn.1 q) (LinearMap.ext fun y => ?_)
    obtain ⟨b, rfl⟩ := (bijective_poincareDualMap M).2 y
    rw [h.kronecker_poincareDualMap, ha]
    rfl
  · rintro ⟨m, hm, hma⟩
    have h0 : m • β a = 0 := by rw [← map_smul, hma, map_zero]
    exact (smul_eq_zero.1 h0).resolve_left hm

/-- Every homomorphism from the cohomology to the integers is the pairing with a class. -/
theorem surjective (h : M.IsCupPairing ℤ β) : Function.Surjective β := fun f => by
  let D := LinearEquiv.ofBijective _ (bijective_poincareDualMap M)
  obtain ⟨φ, hφ⟩ := exists_singularCocycleEval_eq (f ∘ₗ D.symm.toLinearMap)
  exact ⟨Submodule.Quotient.mk φ, LinearMap.ext fun b =>
    (h.kronecker_poincareDualMap _ b).symm.trans
      ((LinearMap.congr_fun hφ _).trans (congrArg f (D.symm_apply_apply b)))⟩

end Checks.CupPairing
