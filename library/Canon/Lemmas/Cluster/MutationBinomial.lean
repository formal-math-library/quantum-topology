import Canon.Lemmas.Cluster.Mutation
import Canon.Lemmas.QuantumGroup.QBinomialTheorem

/-!
# The binomial expansion of the mutated toric frame

Everything here is a helper for proofs; no notion of the library is defined in this file.

The two monomials of the exchange binomial of a quantum seed at an exchangeable index commute
up to a power of the parameter, so that the natural powers of the binomial are given by the
quantum binomial theorem. This expands the values of the mutated toric frame at the vectors
with a nonnegative entry at the index as sums of monomials of the old frame with Gaussian
binomial coefficients: the formula by which Berenstein and Zelevinsky define the mutation of a
toric frame.

## Main results

* `Cluster.QuantumSeed.exch_pow`: the powers of the exchange binomial.
* `Cluster.QuantumSeed.mutM_eq_sum`: the values of the mutated frame as sums of monomials.
-/

namespace Cluster

namespace QuantumSeed

open Matrix QuantumGroup

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- The natural powers of the exchange binomial at `i` are sums of monomials with Gaussian
binomial coefficients in the power of the parameter by which the two monomials of the binomial
commute. -/
theorem exch_pow (S : QuantumSeed v F ex) (i : ex) (n : ℕ) :
    S.exch i ^ n = ∑ s ∈ Finset.range (n + 1),
      qBinomial (v ^ S.form (S.ePlus i) (S.eMinus i)) n s •
        S.M ((s : ℤ) • S.ePlus i + ((n : ℤ) - s) • S.eMinus i) := by
  have hqc : S.M (S.eMinus i) * S.M (S.ePlus i) =
      (((v ^ (-S.form (S.ePlus i) (S.eMinus i)) : kˣ) : k) ^ 2) •
        (S.M (S.ePlus i) * S.M (S.eMinus i)) := by
    rw [S.M_comm (S.eMinus i) (S.ePlus i), S.form_skew (S.eMinus i) (S.ePlus i),
      ← Units.val_pow_eq_pow_val, ← Units.smul_def, ← zpow_natCast, ← zpow_mul]
    congr 2
    push_cast
    ring
  rw [exch, add_pow_of_qcomm (v ^ (-S.form (S.ePlus i) (S.eMinus i))) hqc n]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : s ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
  rw [S.M_pow, S.M_pow, S.M_mul_M, ← natCast_zsmul (S.ePlus i), ← natCast_zsmul (S.eMinus i),
    Nat.cast_sub hs', S.form_smul_left, S.form_smul_right, Units.smul_def, smul_smul, zpow_neg,
    qBinomial_inv]
  congr 1
  rw [mul_comm, ← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
    ← inv_zpow, ← zpow_mul, inv_zpow, ← zpow_neg, ← zpow_add]
  have h0 : (s : ℤ) * (((n : ℤ) - s) * S.form (S.ePlus i) (S.eMinus i)) +
      -(S.form (S.ePlus i) (S.eMinus i) * ((s * (n - s) : ℕ) : ℤ)) = 0 := by
    push_cast [Nat.cast_sub hs']
    ring
  rw [h0, zpow_zero, Units.val_one, one_mul]

/-- The value of the mutated toric frame at a vector `α` with the natural number `n` as its
entry at `i` is a sum of monomials of the old frame with Gaussian binomial coefficients. -/
theorem mutM_eq_sum (S : QuantumSeed v F ex) (i : ex) (α : ι → ℤ) (n : ℕ) (hn : α i = n) :
    S.mutM i α = ∑ s ∈ Finset.range (n + 1),
      qBinomial (v ^ S.form (S.ePlus i) (S.eMinus i)) n s •
        S.M (Function.update α (i : ι) 0 +
          ((s : ℤ) • S.ePlus i + ((n : ℤ) - s) • S.eMinus i)) := by
  have h0 : Function.update α (i : ι) 0 i = 0 := Function.update_self _ _ _
  have hform : S.form (Function.update α (i : ι) 0) (S.eMinus i) =
      S.form (Function.update α (i : ι) 0) (S.ePlus i) := by
    rw [S.form_skew _ (S.eMinus i), S.form_skew _ (S.ePlus i), S.form_ePlus_eq_form_eMinus i h0]
  rw [mutM, hn, zpow_natCast, S.exch_pow, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_smul_comm, S.M_mul_M, S.form_add_right, S.form_smul_right, S.form_smul_right, hform,
    Units.smul_def, Units.smul_def, smul_smul, smul_smul, mul_comm _ (qBinomial _ n s),
    mul_assoc, ← Units.val_mul, ← zpow_add]
  have h1 : -((n : ℤ) * S.form (Function.update α (i : ι) 0) (S.ePlus i)) +
      ((s : ℤ) * S.form (Function.update α (i : ι) 0) (S.ePlus i) +
        ((n : ℤ) - s) * S.form (Function.update α (i : ι) 0) (S.ePlus i)) = 0 := by ring
  rw [h1, zpow_zero, Units.val_one, mul_one]

end QuantumSeed

end Cluster
