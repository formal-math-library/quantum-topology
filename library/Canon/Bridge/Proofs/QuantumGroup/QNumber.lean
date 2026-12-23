/-
Quantum integers, factorials and binomial coefficients in the two parts of the library.
-/
import Canon.QuantumGroup.Idempotented
import Canon.QuantumGroup.IntegralForm
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Other.Proofs.QuantumGroup.GenericParameter
import Canon.Other.Proofs.QuantumGroup.QuantumInteger
import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial

/-!
# Quantum integers, factorials and binomial coefficients in the two parts of the library

The balanced quantum integers, factorials and binomial coefficients of the two parts of the library agree,
as do the two evaluations of Laurent polynomials at the variable of `ℚ(q)`.
-/

noncomputable section

namespace QuantumGroup

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- The quantum integers agree. -/
theorem otherQInt_eq (n : ℤ) : Canon.qInt v n = qInt v n := by
  rw [Canon.qInt, qInt]
  rcases lt_trichotomy n 0 with h | rfl | h
  · rw [if_neg h.not_ge, Int.sign_eq_neg_one_of_neg h]
    simp [Canon.qNat]
  · simp [Canon.qNat]
  · rw [if_pos h.le, Int.sign_eq_one_of_pos h]
    simp [Canon.qNat]

/-- The quantum factorials agree. -/
theorem otherQFactorial_eq (n : ℕ) : Canon.qFactorial v n = qFactorial v n := by
  simp [Canon.qFactorial, qFactorial, otherQInt_eq]

/-- The Gaussian binomial coefficients agree. -/
theorem otherQBinom_eq (n m : ℕ) : Canon.qBinom v n m = qBinomial v n m := by
  rw [← Canon.qBinom_inv]
  induction n generalizing m with
  | zero => cases m <;> simp [Canon.qBinom_zero_succ]
  | succ n ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [Canon.qBinom_succ_succ, qBinomial_succ_succ, ih, ih, inv_zpow', inv_zpow', neg_sub]

/-- The variables of `ℚ(q)` of the two parts of the library agree. -/
theorem qVar_eq_indeterminate : Canon.qVar = Udot.indeterminate := rfl

/-- The evaluations of Laurent polynomials at the variable of `ℚ(q)` agree. -/
theorem integralLaurentHom_eq :
    Canon.integralLaurentHom = UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate :=
  rfl

end QuantumGroup
