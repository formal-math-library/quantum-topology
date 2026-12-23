/-
Mumford's relation among the Chern classes of the Hodge bundle.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.TaylorPart

/-!
# Mumford's relation

The classes `λ_j` are an exponential sequence in the odd Chern characters, so the sign of the
degree inverts their series: `c(t) c(-t) = 1`.

## Main results

* `GromovWitten.sum_neg_one_pow_mul_chernClassPolynomial`: Mumford's relation.
-/

noncomputable section

open Finset MvPolynomial
open scoped Nat

namespace GromovWitten

/-- **Mumford's relation** `c(t) c(-t) = 1` in degree `k`. -/
theorem sum_neg_one_pow_mul_chernClassPolynomial {k : ℕ} (hk : k ≠ 0) :
    ∑ a ∈ range (k + 1),
      (-1) ^ a * (chernClassPolynomial a * chernClassPolynomial (k - a)) = 0 := by
  have h := (isExponentialSequence_chernClassPolynomial (A := ℚ))
  have e := ((h.scale (-1)).mul h).recursion k
  simp only [show ∀ p : ℕ, ((-1 : ℚ) ^ (2 * p + 1) * ((2 * p + 1)! : ℚ) + ((2 * p + 1)! : ℚ)) = 0
      from fun p => by simp [pow_succ, pow_mul],
    map_zero, zero_mul, sum_const_zero] at e
  simpa [hk, MvPolynomial.map_id, mul_assoc, map_pow, map_neg] using e

end GromovWitten
