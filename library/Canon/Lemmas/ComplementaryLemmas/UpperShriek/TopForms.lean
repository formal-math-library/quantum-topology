import Canon.Lemmas.ComplementaryLemmas.UpperShriek.Taylor
import Mathlib.Algebra.Polynomial.HasseDeriv

/-!
# Top forms on the affine line

The differential forms on the affine line are a right module over the differential operators
(`topForms`).
-/

noncomputable section

universe u

open CategoryTheory Polynomial

namespace ComplementaryLemmas.UpperShriek

theorem hasseDeriv_X_mul {R : Type*} [CommRing R] (i : ℕ) (p : R[X]) :
    hasseDeriv (i + 1) (X * p) = X * hasseDeriv (i + 1) p + hasseDeriv i p := by
  ext n
  rcases n with _ | n
  · simp [hasseDeriv_coeff, coeff_X_mul]
  · rw [coeff_add, coeff_X_mul, hasseDeriv_coeff, hasseDeriv_coeff, hasseDeriv_coeff,
      ← add_assoc, coeff_X_mul, add_right_comm n 1 i, ← add_assoc,
      Nat.choose_succ_succ' (n + i + 1)]
    push_cast
    ring

variable (k : CommRingCat.{u})

/-- The top forms on the affine line as a right module over the differential operators: the form
`p dX` times the `i`-th divided power of the derivation is `(-1) ^ i` times the `i`-th Hasse
derivative of `p`. -/
def topForms : DifferentialAction (ModuleCat.of (CommRingCat.of k[X]) k[X]) where
  op i := (-1 : ℤ) ^ i • (hasseDeriv i : k[X] →ₗ[k] k[X]).toAddMonoidHom
  op_zero (m : k[X]) := by
    change (-1 : ℤ) ^ 0 • hasseDeriv 0 m = m
    rw [pow_zero, one_smul, hasseDeriv_zero']
  op_C_smul i a (m : k[X]) := by
    change (-1 : ℤ) ^ i • hasseDeriv i (C a * m) = C a * ((-1 : ℤ) ^ i • hasseDeriv i m)
    rw [← smul_eq_C_mul, map_smul, ← smul_eq_C_mul, smul_comm]
  X_smul_op i (m : k[X]) := by
    change X * ((-1 : ℤ) ^ (i + 1) • hasseDeriv (i + 1) m) =
      (-1 : ℤ) ^ (i + 1) • hasseDeriv (i + 1) (X * m) + (-1 : ℤ) ^ i • hasseDeriv i m
    rw [hasseDeriv_X_mul, smul_add, mul_smul_comm, pow_succ, mul_neg_one, neg_smul, neg_smul]
    abel
  op_op i j (m : k[X]) := by
    change (-1 : ℤ) ^ i • hasseDeriv i ((-1 : ℤ) ^ j • hasseDeriv j m) =
      (i + j).choose i • ((-1 : ℤ) ^ (i + j) • hasseDeriv (i + j) m)
    have h := congr($(hasseDeriv_comp (R := k) i j) m)
    rw [map_zsmul, ← mul_smul, ← pow_add, smul_comm ((i + j).choose i)]
    exact congrArg _ h

end ComplementaryLemmas.UpperShriek
