import Canon.ChernSimons.SeifertEigenvalue

/-!
# The labels of the reducible connections

The eigenvalue integrand of a Seifert fibred manifold depends on the label `t` of a reducible
connection only modulo `H`, up to a sign and a translation of the eigenvalues.

## Main results

* `ChernSimons.exists_seifertEigenvalueIntegrand_add_smul`
-/

open Finset
open scoped Real

namespace ChernSimons

variable {n N : ℕ}

/-- **Reducible connections are labelled modulo `H`.**  When the eigenvalues move by `2πi P s`, the
integrand of `t` becomes that of `t + H s`, up to a sign. -/
theorem exists_seifertEigenvalueIntegrand_add_smul (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hl : 0 < k + N) (hp : ∀ m, p m ≠ 0) (hH : seifertH p q ≠ 0) (t s : Fin N → ℤ) :
    ∃ ε : ℤˣ, ∀ β : Fin N → ℂ,
      seifertEigenvalueIntegrand p
          ((∏ m, p m : ℕ) * (2 * π * Complex.I / ((k + N : ℕ) : ℂ)) / (seifertH p q : ℂ)) (k + N)
          t (fun i => β i + 2 * π * Complex.I * (∏ m, p m : ℕ) * s i) =
        ((ε : ℤ) : ℂ) * seifertEigenvalueIntegrand p
          ((∏ m, p m : ℕ) * (2 * π * Complex.I / ((k + N : ℕ) : ℂ)) / (seifertH p q : ℂ)) (k + N)
          (t + seifertH p q • s) β := by
  set P : ℕ := ∏ m, p m
  set H : ℤ := seifertH p q
  have hP0 : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (prod_ne_zero_iff.2 fun m _ => hp m)
  have hL0 : ((k + N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl.ne'
  let a : ℤ := -(P * (k + N : ℕ) * H * ∑ i, s i ^ 2) - 2 * ((k + N : ℕ) * P * ∑ i, t i * s i)
  refine ⟨a.negOnePow * ∏ i, ∏ j ∈ Ioi i, ((∏ m, (((P / p m : ℕ) : ℤ) * (s i - s j)).negOnePow) /
    (P * (s i - s j)).negOnePow ^ ((n : ℤ) - 2)), fun β => ?_⟩
  simp only [seifertEigenvalueIntegrand, Units.val_mul, Int.cast_mul, Units.coe_prod, Int.cast_prod]
  rw [mul_mul_mul_comm]
  congr 1
  · rw [← Complex.exp_antiperiodic.add_int_mul_eq]
    congr 1
    simp only [a]
    push_cast
    have hg : 2 * ((P : ℂ) * (2 * π * Complex.I / ((k + N : ℕ) : ℂ)) / H) =
        4 * (π * Complex.I) * P / (((k + N : ℕ) : ℂ) * H) := by field_simp; ring
    push_cast at hg hL0
    rw [hg]
    simp only [add_sq, mul_add, add_mul, sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Int.cast_add, Int.cast_mul]
    have e1 : ∑ i, 2 * β i * (2 * π * Complex.I * P * s i) =
        4 * (π * Complex.I) * P * ∑ i, (s i : ℂ) * β i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, (2 * π * Complex.I * P * (s i : ℂ)) ^ 2 =
        4 * (π * Complex.I) ^ 2 * P ^ 2 * ∑ i, (s i : ℂ) ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    have e3 : ∑ i, (t i : ℂ) * (2 * π * Complex.I * P * s i) =
        2 * (π * Complex.I) * P * ∑ i, (t i : ℂ) * s i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    have e4 : ∑ i, (H : ℂ) * s i * β i = H * ∑ i, (s i : ℂ) * β i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [e1, e2, e3, e4]
    field_simp
    ring
  · simp only [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    have h1 (m : Fin n) : Complex.sinh ((β i + 2 * π * Complex.I * P * s i -
        (β j + 2 * π * Complex.I * P * s j)) / (2 * (p m : ℂ))) =
        ((((P / p m : ℕ) : ℤ) * (s i - s j)).negOnePow : ℤ) *
          Complex.sinh ((β i - β j) / (2 * (p m : ℂ))) := by
      have hm : (p m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hp m)
      have hd : ((P / p m : ℕ) : ℂ) * p m = P := by
        exact_mod_cast Nat.div_mul_cancel (dvd_prod_of_mem p (mem_univ m))
      rw [← Complex.sinh_antiperiodic.add_int_mul_eq, ← hd]
      generalize P / p m = c
      push_cast
      congr 1
      field_simp
      ring
    have h2 : Complex.sinh ((β i + 2 * π * Complex.I * P * s i -
        (β j + 2 * π * Complex.I * P * s j)) / 2) =
        ((P * (s i - s j)).negOnePow : ℤ) * Complex.sinh ((β i - β j) / 2) := by
      rw [← Complex.sinh_antiperiodic.add_int_mul_eq]
      push_cast
      ring_nf
    have h3 (u : ℤˣ) (z : ℤ) : (((u ^ z : ℤˣ) : ℤ) : ℂ) = ((u : ℤ) : ℂ) ^ z := by
      rcases Int.units_eq_one_or u with rfl | rfl
      · simp
      · exact (Int.cast_negOnePow ℂ z).trans (by simp)
    simp only [h1, h2]
    simp only [prod_mul_distrib, mul_zpow, div_eq_mul_inv, mul_inv, Units.val_mul, Units.coe_prod,
      Int.cast_mul, Int.cast_prod, ← zpow_neg, h3]
    ring

end ChernSimons
