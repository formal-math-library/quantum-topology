import Canon.AlgebraicTopology.SteenrodAlgebra.Basic
import Mathlib.Tactic.NormNum

open MvPolynomial

namespace SteenrodAlgebra.DualAtFive

local instance fact_prime_five : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

theorem tau_five_zero_ne_zero : DualOdd.tau 5 (0 : ℕ) ≠ 0 := by
  rw [DualOdd.tau, Ne, ExteriorAlgebra.ι_eq_zero_iff, Finsupp.single_eq_zero]
  exact one_ne_zero

theorem five_ne_three : (5 : ℕ) ≠ 3 := by decide

theorem comul_five_tau_zero :
    DualOdd.comul 5 (DualOdd.tau 5 0) = DualOdd.tau 5 (Sum.inl 0) + DualOdd.tau 5 (Sum.inr 0) := by
  simp [DualOdd.comul, DualOdd.comulTau, DualOdd.tau, milnorXi]

theorem comulPoly_five_xi_two :
    DualOdd.comulPoly 5 (X 1) =
      X (Sum.inl 1) + X (Sum.inl 0) ^ 5 * X (Sum.inr 0) + X (Sum.inr 1) := by
  simp [DualOdd.comulPoly, milnorXi, Finset.sum_range_succ]

theorem comulPoly_three_xi_two :
    DualOdd.comulPoly 3 (X 1) =
      X (Sum.inl 1) + X (Sum.inl 0) ^ 3 * X (Sum.inr 0) + X (Sum.inr 1) := by
  simp [DualOdd.comulPoly, milnorXi, Finset.sum_range_succ]

end SteenrodAlgebra.DualAtFive
