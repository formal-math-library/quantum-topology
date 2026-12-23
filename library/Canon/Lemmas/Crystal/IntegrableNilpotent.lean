/-
Local nilpotency of the generators of `f` on the integrable highest weight module `V(λ)`.
-/
import Canon.QuantumGroup.IntegrableCarrier
import Canon.Lemmas.QuantumGroup.LusztigSerre

/-!
# The generators `θ_i` act locally nilpotently on `V(λ)`

Let `f` be Lusztig's algebra of a Cartan datum and `V` a module over `f`.  By the quantum Serre
relations, the vectors of `V` killed by some power of `θ_i` form an `f`-submodule: if `θ_i ^ M`
kills `y`, then `θ_i ^ (M + 1 - a_ij)` kills `θ_j • y` for `j ≠ i`.  Since the highest weight
vector of the integrable module `V(λ)` is killed by `θ_i ^ (⟨h_i, λ⟩ + 1)` and generates `V(λ)`,
every `θ_i` acts locally nilpotently on `V(λ)`.

## Main results

* `QuantumGroup.LusztigAlgebraB.theta_pow_serreExp_mul_theta`: the quantum Serre relation solved
  for its leading term `θ_i ^ (1 - a_ij) θ_j`.
* `QuantumGroup.LusztigAlgebraB.theta_pow_smul_theta_smul_eq_zero`: the higher Serre relations, in
  the form used here.
* `QuantumGroup.LusztigAlgebraB.exists_theta_pow_smul_smul_eq_zero`: the `θ_i`-nilpotent vectors
  of a module over `f` are stable under `f`.
* `QuantumGroup.IntegrableModule.exists_theta_pow_smul_eq_zero`: local nilpotency of `θ_i` on
  `V(λ)`.
-/

namespace QuantumGroup

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- The quantum Serre relation solved for its leading term: with `a = 1 - a_ij`, the element
`θ_i ^ a θ_j` is minus the sum over `l < a` of
`(-1)^(l + 1) [a choose l + 1] θ_i ^ (a - l - 1) θ_j θ_i ^ (l + 1)`. -/
theorem theta_pow_serreExp_mul_theta {i j : I} (hij : i ≠ j) :
    theta C i ^ C.serreExp i j * theta C j =
      -∑ l ∈ Finset.range (C.serreExp i j),
        ((-1 : RatFunc ℚ) ^ (l + 1) *
            qBinomial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
              (C.serreExp i j) (l + 1)) •
          (theta C i ^ (C.serreExp i j - (l + 1)) * theta C j * theta C i ^ (l + 1)) := by
  have h := qSerre_theta C hij
  rw [qSerre, Finset.sum_range_succ', pow_zero, one_mul, qBinomial_zero_right, one_smul,
    Nat.sub_zero, pow_zero, mul_one] at h
  exact eq_neg_of_add_eq_zero_right h

variable {V : Type*} [AddCommGroup V] [Module (LusztigAlgebraB C) V]

/-- The higher quantum Serre relations on a module over `f`: if `θ_i ^ M` kills `y` and `j ≠ i`,
then `θ_i ^ N` kills `θ_j • y` for every `N ≥ M + (1 - a_ij)`. -/
theorem theta_pow_smul_theta_smul_eq_zero {i j : I} (hij : i ≠ j) (N : ℕ) :
    ∀ (M : ℕ) (y : V), theta C i ^ M • y = 0 → M + C.serreExp i j ≤ N →
      theta C i ^ N • theta C j • y = 0 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro M y hy hN
    obtain ⟨K, rfl⟩ : ∃ K, N = K + C.serreExp i j :=
      ⟨N - C.serreExp i j, (Nat.sub_add_cancel (le_trans (Nat.le_add_left _ _) hN)).symm⟩
    rw [← mul_smul, pow_add, mul_assoc, theta_pow_serreExp_mul_theta C hij, mul_neg, neg_smul,
      neg_eq_zero, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_eq_zero fun l hl => ?_
    have hl' : l + 1 ≤ C.serreExp i j := Finset.mem_range.mp hl
    rw [mul_smul_comm, Algebra.smul_def, mul_smul, ← mul_assoc, ← mul_assoc, ← pow_add, mul_smul,
      mul_smul]
    rcases le_or_gt (l + 1) M with hM | hM
    · rw [ih (K + (C.serreExp i j - (l + 1))) (by omega) (M - (l + 1)) (theta C i ^ (l + 1) • y)
        (by rw [← mul_smul, ← pow_add, Nat.sub_add_cancel hM, hy]) (by omega), smul_zero]
    · have hy' : theta C i ^ (l + 1) • y = 0 := by
        rw [← Nat.sub_add_cancel hM.le, pow_add, mul_smul, hy, smul_zero]
      rw [hy', smul_zero, smul_zero, smul_zero]

/-- In a module over `f`, the vectors killed by a power of `θ_i` are stable under the action of
`f`: if `θ_i ^ M • y = 0` for some `M`, then for every `u` in `f` some power of `θ_i` kills
`u • y`. -/
theorem exists_theta_pow_smul_smul_eq_zero (i : I) (u : LusztigAlgebraB C) {y : V}
    (hy : ∃ M : ℕ, theta C i ^ M • y = 0) : ∃ N : ℕ, theta C i ^ N • u • y = 0 := by
  induction u using induction_on with
  | h a =>
    induction a using FreeAlgebra.induction generalizing y with
    | grade0 r =>
      obtain ⟨M, hM⟩ := hy
      refine ⟨M, ?_⟩
      rw [AlgHom.commutes, ← mul_smul, ← Algebra.commutes, mul_smul, hM, smul_zero]
    | grade1 j =>
      obtain ⟨M, hM⟩ := hy
      rw [mk_ι]
      by_cases hij : i = j
      · subst hij
        refine ⟨M, ?_⟩
        rw [← mul_smul, ← pow_succ, pow_succ', mul_smul, hM, smul_zero]
      · exact ⟨M + C.serreExp i j, theta_pow_smul_theta_smul_eq_zero C hij _ M y hM le_rfl⟩
    | mul a b ha hb =>
      rw [map_mul, mul_smul]
      exact ha (hb hy)
    | add a b ha hb =>
      obtain ⟨Na, hNa⟩ := ha hy
      obtain ⟨Nb, hNb⟩ := hb hy
      refine ⟨Na + Nb, ?_⟩
      rw [map_add, add_smul, smul_add, pow_add, mul_smul, mul_smul, hNb, smul_zero, add_zero,
        ← mul_smul, (Commute.pow_pow_self (theta C i) Na Nb).eq, mul_smul, hNa, smul_zero]

end LusztigAlgebraB

namespace IntegrableModule

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The highest weight vector `v_λ` of `V(λ)` is killed by `θ_i ^ (n i + 1)`, where
`n i = ⟨h_i, λ⟩`. -/
theorem theta_pow_smul_vector (i : I) :
    LusztigAlgebraB.theta C i ^ (n i + 1) • Carrier.vector C n = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  change LusztigAlgebraB.theta C i ^ (n i + 1) • (1 : LusztigAlgebraB C) ∈ _
  rw [smul_eq_mul, mul_one]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- The highest weight vector generates `V(λ)` over `f`: every vector is `u • v_λ` for some `u`
in `f`. -/
theorem exists_smul_vector (x : Carrier C n) :
    ∃ u : LusztigAlgebraB C, u • Carrier.vector C n = x := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine ⟨u, ?_⟩
  change Submodule.Quotient.mk (u • (1 : LusztigAlgebraB C)) = _
  rw [smul_eq_mul, mul_one]

/-- Each generator `θ_i` of `f` acts locally nilpotently on the integrable highest weight module
`V(λ)`: every vector is killed by some power of `θ_i`. -/
theorem exists_theta_pow_smul_eq_zero (i : I) (x : Carrier C n) :
    ∃ N : ℕ, LusztigAlgebraB.theta C i ^ N • x = 0 := by
  obtain ⟨u, rfl⟩ := exists_smul_vector C n x
  exact LusztigAlgebraB.exists_theta_pow_smul_smul_eq_zero C i u
    ⟨n i + 1, theta_pow_smul_vector C n i⟩

end IntegrableModule

end QuantumGroup
