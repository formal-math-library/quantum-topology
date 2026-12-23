/-
The Kirby colour at a root of unity is the product of the factors that kill the other colours.
-/
import Canon.Lemmas.Skein.Chebyshev
import Canon.Lemmas.WRT.ChebyshevSum
import Canon.WRT.KirbyColor
import Mathlib.LinearAlgebra.Lagrange

/-!
# The Kirby colour as a product

The Kirby colour of detcherry-kalfagianni-yang-tv-volume p. 6 is the sum `∑_{i=0}^{r-2} ⟨e_i⟩ e_i`.
At a primitive `4r`-th root of unity it is, up to the sign `(-1)^r`, the monic polynomial whose
roots are the factors `-A^(2j+2) - A^(-2j-2)` by which a loop around a strand of colour `e_j`
multiplies the bracket, `1 ≤ j ≤ r - 2`.

## Main results

* `Checks.SurgeryInvariant.kirbyColor_eq_prod`
-/

open Polynomial Finset

namespace Checks.SurgeryInvariant

variable {R : Type*} [CommRing R] [IsDomain R]

/-- **The Kirby colour as a product** over the colours that a loop with this colour kills. -/
theorem kirbyColor_eq_prod {A : Rˣ} {r : ℕ} (hr : 2 ≤ r) (hA : IsPrimitiveRoot (A : R) (4 * r)) :
    WRT.kirbyColor A r = C ((-1) ^ r) * ∏ j ∈ Icc 1 (r - 2),
      (X - C (-((A ^ (2 * j + 2) : Rˣ) : R) - ((A ^ (2 * j + 2))⁻¹ : Rˣ))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hAB : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  set B : R := ((A⁻¹ : Rˣ) : R)
  have hAr := WRT.pow_two_mul_eq_neg_one hA (by omega)
  have hBr := WRT.inv_pow_two_mul_eq_neg_one hA (by omega) hAB
  have hAB' (k : ℕ) : (A : R) ^ k * B ^ k = 1 := by rw [← mul_pow, hAB, one_pow]
  let v (j : ℕ) : R := -(A : R) ^ (2 * j + 2) - B ^ (2 * j + 2)
  have hv (j : ℕ) : -((A ^ (2 * j + 2) : Rˣ) : R) - ((A ^ (2 * j + 2))⁻¹ : Rˣ) = v j := by
    simp [v, B]
  have hinj : Set.InjOn v (Icc 1 m) := fun i hi j hj h => by
    rw [coe_Icc, Set.mem_Icc] at hi hj
    have h0 : ((A : R) ^ (2 * i + 2) - (A : R) ^ (2 * j + 2)) *
        (1 - B ^ (2 * i + 2 + (2 * j + 2))) = 0 := by
      rw [pow_add B]
      linear_combination -h - B ^ (2 * j + 2) * hAB' (2 * i + 2) +
        B ^ (2 * i + 2) * hAB' (2 * j + 2)
    rcases mul_eq_zero.1 h0 with h1 | h1
    · have := hA.pow_inj (by omega) (by omega) (sub_eq_zero.1 h1)
      omega
    · exact absurd (hAB' (2 * i + 2 + (2 * j + 2)))
        (by rw [← sub_eq_zero.1 h1, mul_one]; exact WRT.pow_ne_one_of_lt hA (by omega) (by omega))
  have hc : (Chebyshev.S R m).eval (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) = (-1) ^ (m + 2) := by
    have h := WRT.eval_S_mul_sub (x := -(A : R) ^ 2) (y := -B ^ 2)
      (by linear_combination hAB' 2) m
    have h1 : (-(A : R) ^ 2) ^ (m + 1) = (-1) ^ (m + 2) * B ^ 2 := by
      rw [neg_pow, ← pow_mul]
      linear_combination (-1) ^ (m + 1) * B ^ 2 * hAr -
        (-1) ^ (m + 1) * (A : R) ^ (2 * (m + 1)) * hAB' 2
    have h2 : (-B ^ 2) ^ (m + 1) = (-1) ^ (m + 2) * (A : R) ^ 2 := by
      rw [neg_pow, ← pow_mul]
      linear_combination (-1) ^ (m + 1) * (A : R) ^ 2 * hBr -
        (-1) ^ (m + 1) * B ^ (2 * (m + 1)) * hAB' 2
    have h3 : (A : R) ^ 2 - B ^ 2 ≠ 0 := fun h =>
      WRT.pow_ne_one_of_lt hA (k := 4) (by omega) (by omega)
        (by linear_combination (A : R) ^ 2 * h + hAB' 2)
    rw [show -((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ) = -(A : R) ^ 2 + -B ^ 2 by simp [B]; ring]
    exact mul_right_cancel₀ h3 (by linear_combination -h - h1 + h2)
  have hP : (∏ j ∈ Icc 1 m, (X - C (v j))).Monic :=
    monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hPd : (∏ j ∈ Icc 1 m, (X - C (v j))).natDegree = m := by
    rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _]
    simp
  simp only [hv, Nat.add_sub_cancel]
  refine eq_of_degree_sub_lt_of_eval_index_eq (Icc 1 m) hinj ?_ fun j hj => ?_
  · rw [WRT.kirbyColor, show m + 2 - 1 = m + 1 from rfl, sum_range_succ, hc, add_sub_assoc,
      ← mul_sub, Nat.card_Icc, Nat.add_sub_cancel]
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (degree_sum_le _ _).trans_lt
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe m)).2 fun i hi => ?_)
      rw [← smul_eq_C_mul]
      refine (degree_smul_le _ _).trans_lt ?_
      rw [degree_eq_natDegree (Chebyshev.monic_S_natCast R i).ne_zero,
        Chebyshev.natDegree_S_natCast]
      exact WithBot.coe_lt_coe.2 (Nat.cast_lt.2 (mem_range.1 hi))
    · rw [← smul_eq_C_mul]
      refine (degree_smul_le _ _).trans_lt ?_
      have hS := Chebyshev.monic_S_natCast R m
      have hd : (Chebyshev.S R m).degree = m := by
        rw [degree_eq_natDegree hS.ne_zero, Chebyshev.natDegree_S_natCast]
      rw [← hd]
      exact degree_sub_lt_left (by rw [hd, degree_eq_natDegree hP.ne_zero, hPd]) hS.ne_zero
        (by rw [hS.leadingCoeff, hP.leadingCoeff])
  · rw [mem_Icc] at hj
    rw [eval_mul, eval_prod, prod_eq_zero (mem_Icc.2 hj) (by simp), mul_zero]
    have h := WRT.sum_eval_S_mul_eval_S_eq_zero hA hAB hj.1 (by omega)
    simp only [WRT.kirbyColor, eval_finsetSum, eval_mul, eval_C]
    have e1 : (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) = -(A : R) ^ 2 - B ^ 2 := by
      simp [B]
    rw [e1]
    exact h

end Checks.SurgeryInvariant
