import Canon.Bridge.Proofs.Manifold3.TorusBundle.Necklace
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The sign of a chain

A chain of integers `c₁, …, c_m` has the product of the matrices `!![c, -1; 1, 0]`, whose first
column holds the numerator and the denominator of its continued fraction. The sign of the chain adds
the signs of the quotients of successive continuants.

## Main definitions

* `WRT.chainSign`: the sum of these signs.

## Main results

* `WRT.sign_eq_I_pow_mul_exp`: the sign of the first continuant.
-/

noncomputable section

open Canon Matrix

namespace WRT

/-- The sum of the signs of the quotients of successive continuants of a chain: the signature of
its linking matrix when no continuant vanishes. -/
def chainSign : List ℤ → ℤ
  | [] => 0
  | c :: cs => (chainMatrix (c :: cs) 0 0 * chainMatrix cs 0 0).sign + chainSign cs

/-- The matrix of a longer chain. -/
theorem chainMatrix_cons (c : ℤ) (cs : List ℤ) :
    chainMatrix (c :: cs) 0 0 = c * chainMatrix cs 0 0 - chainMatrix cs 1 0 ∧
      chainMatrix (c :: cs) 1 0 = chainMatrix cs 0 0 ∧
      chainMatrix (c :: cs) 0 1 = c * chainMatrix cs 0 1 - chainMatrix cs 1 1 ∧
      chainMatrix (c :: cs) 1 1 = chainMatrix cs 0 1 := by
  simp [chainMatrix, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]

/-- The determinant of the matrix of a chain is one. -/
theorem det_chainMatrix_eq_one (cs : List ℤ) : (chainMatrix cs).det = 1 := by
  induction cs with
  | nil => simp [chainMatrix]
  | cons c cs ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := chainMatrix_cons c cs
    rw [det_fin_two] at ih ⊢
    rw [h₁, h₂, h₃, h₄]
    linarith

/-- The sign of the first continuant through the sign of the chain. -/
theorem sign_eq_I_pow_mul_exp : ∀ {cs : List ℤ}, (∀ t, t <:+ cs → chainMatrix t 0 0 ≠ 0) →
    ((chainMatrix cs 0 0).sign : ℂ) =
      Complex.I ^ cs.length * Complex.exp (-(Real.pi * Complex.I / 2) * chainSign cs)
  | [], _ => by simp [chainMatrix, chainSign]
  | c :: cs, h => by
    have h' : ∀ t, t <:+ cs → chainMatrix t 0 0 ≠ 0 := fun t ht =>
      h t (ht.trans (List.suffix_cons c cs))
    set P := chainMatrix (c :: cs) 0 0
    set P' := chainMatrix cs 0 0
    have hs : ((P * P').sign : ℂ) * P'.sign = P.sign := by
      rw [← Int.cast_mul, Int.sign_mul, mul_assoc, ← Int.sign_mul,
        Int.sign_eq_one_of_pos (mul_self_pos.2 (h' cs List.suffix_rfl)), mul_one]
    have he : ((P * P').sign : ℂ) =
        Complex.I * Complex.exp (-(Real.pi * Complex.I / 2) * (P * P').sign) := by
      have hne := mul_ne_zero (h (c :: cs) List.suffix_rfl) (h' cs List.suffix_rfl)
      rcases lt_or_gt_of_ne hne with hz | hz
      · rw [Int.sign_eq_neg_one_of_neg hz]
        simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_neg]
        rw [show Real.pi * Complex.I / 2 = (Real.pi : ℂ) / 2 * Complex.I by ring,
          Complex.exp_pi_div_two_mul_I, Complex.I_mul_I]
      · rw [Int.sign_eq_one_of_pos hz]
        simp only [Int.cast_one, mul_one]
        rw [show -(Real.pi * Complex.I / 2) = -(Real.pi : ℂ) / 2 * Complex.I by ring,
          Complex.exp_neg_pi_div_two_mul_I]
        simp
    rw [← hs, he, sign_eq_I_pow_mul_exp h', chainSign, List.length_cons, pow_succ, Int.cast_add,
      mul_add, Complex.exp_add]
    ring

end WRT
