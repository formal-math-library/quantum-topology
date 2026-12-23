import Canon.ChernSimons.SeifertEigenvalue

/-!
# The functions `f(β, x)` under translations by roots

When `β` moves by `l P α`, for `α` in the root lattice, the function `f(β, x)` of the surgery sum of
a Seifert fibred manifold is multiplied by a phase, and `x` moves by `l H α`.

## Main results

* `ChernSimons.seifertWeightFunction_add_mul_root`
-/

open Finset
open scoped Real

namespace ChernSimons

variable {n N : ℕ} {α : Fin N → ℤ}

/-- The signs of a sum. -/
private theorem negOnePow_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).negOnePow = ∏ i ∈ s, (f i).negOnePow := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha h => rw [sum_insert ha, prod_insert ha, Int.negOnePow_add, h]

/-- The square of a vector in the root lattice is even. -/
private theorem even_sum_sq (hα : ∑ i, α i = 0) : Even (∑ i, α i ^ 2) := by
  have h : ∑ i, α i ^ 2 = ∑ i, α i * (α i - 1) := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hα, sub_zero, sq]
  rw [h]
  exact even_sum _ fun i _ => Int.even_mul_pred_self _

/-- The sum of the differences of its coordinates is even. -/
private theorem even_sum_sub (hα : ∑ i, α i = 0) : Even (∑ i, ∑ j ∈ Ioi i, (α i - α j)) := by
  have h := sum_sum_Ioi_add_eq_sum_sum_off_diag fun j _ : Fin N => α j
  have h' : ∑ i, ∑ j ∈ ({i}ᶜ : Finset (Fin N)), α j = 0 := by
    refine (sum_congr rfl fun i _ => ?_).trans ((sum_neg_distrib α).trans (by rw [hα, neg_zero]))
    rw [eq_neg_iff_add_eq_zero, ← hα, ← sum_singleton α i, add_comm, sum_add_sum_compl]
  refine ⟨-∑ i, ∑ j ∈ Ioi i, α j, ?_⟩
  rw [h', sum_congr rfl fun i _ => sum_add_distrib, sum_add_distrib] at h
  simp only [sum_sub_distrib] at *
  linarith

/-- **The functions `f(β, x)` under translations by roots**: for `α` in the root lattice of `U(N)`,
`f(β + l P α, x) = exp (2πi P α·x) f(β, x - l H α)`. -/
theorem seifertWeightFunction_add_mul_root (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ) (hl : 0 < k + N)
    (hp : ∀ m, p m ≠ 0) (hα : ∑ i, α i = 0) (β x : Fin N → ℂ) :
    seifertWeightFunction k p q (fun i => β i + (k + N : ℕ) * (∏ m, p m : ℕ) * α i) x =
      Complex.exp (2 * π * Complex.I * (∏ m, p m : ℕ) * ∑ i, α i * x i) *
        seifertWeightFunction k p q β fun i => x i - (k + N : ℕ) * seifertH p q * α i := by
  have hP0 : ((∏ m, p m : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (prod_ne_zero_iff.2 fun m _ => hp m)
  have hL0 : ((k + N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl.ne'
  simp only [seifertWeightFunction]
  generalize seifertH p q = H, ∏ m, p m = P, k + N = l at *
  have hD (i j : Fin N) : Complex.exp (π * Complex.I / l * (β i + l * P * α i -
      (β j + l * P * α j))) - Complex.exp (-(π * Complex.I / l * (β i + l * P * α i -
        (β j + l * P * α j)))) = (((P * (α i - α j)).negOnePow : ℤ) : ℂ) *
      (Complex.exp (π * Complex.I / l * (β i - β j)) -
        Complex.exp (-(π * Complex.I / l * (β i - β j)))) := by
    have h (z : ℂ) : Complex.exp z - Complex.exp (-z) = 2 * Complex.sinh z := by
      rw [Complex.sinh]; ring
    rw [h, h, mul_left_comm, ← Complex.sinh_antiperiodic.add_int_mul_eq]
    congr 2
    push_cast
    field_simp
    ring
  have hsign : ∏ i, ∏ j ∈ Ioi i, (((P * (α i - α j)).negOnePow : ℤ) : ℂ) ^ ((n : ℤ) - 2) = 1 := by
    simp only [prod_zpow, ← Int.cast_prod, ← Units.coe_prod, ← negOnePow_sum, ← mul_sum]
    rw [Int.negOnePow_even _ ((even_sum_sub hα).mul_left _), Units.val_one, Int.cast_one, one_zpow]
  simp only [hD, mul_zpow, prod_mul_distrib, hsign, one_mul]
  rw [← mul_div_assoc]
  congr 1
  obtain ⟨e, he⟩ := even_sum_sq hα
  have he' : ∑ i, (α i : ℂ) ^ 2 = e + e := by exact_mod_cast he
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(H * l * P * e), ?_⟩
  have h₁ : ∑ i, (β i + l * P * α i) ^ 2 =
      ∑ i, β i ^ 2 + 2 * l * P * ∑ i, α i * β i + (l * P) ^ 2 * (e + e) := by
    rw [← he', mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h₂ : ∑ i, (β i + l * P * α i) * x i = ∑ i, β i * x i + l * P * ∑ i, α i * x i := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h₃ : ∑ i, β i * (x i - l * H * α i) = ∑ i, β i * x i - l * H * ∑ i, α i * β i := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h₁, h₂, h₃]
  push_cast
  field_simp
  ring

end ChernSimons
