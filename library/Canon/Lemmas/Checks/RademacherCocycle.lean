/-
The cocycle law of Rademacher's function on the modular group.
-/
import Canon.Lemmas.TorusBundle.Rademacher

/-!
# The cocycle law of Rademacher's function

Rademacher's function `Φ` on `SL(2, ℤ)` fails to be a homomorphism by three times a sign: with `c`,
`c'` and `c''` the lower left entries of `A`, `B` and `B A`,
`Φ (B A) = Φ A + Φ B - 3 sign (c c' c'')` (`rademacherPhi_mul`). This law and the values `0` at `S`
and `1` at `T` determine it (`eq_rademacherPhi`).
-/

open Matrix Matrix.SpecialLinearGroup TorusBundle
open scoped MatrixGroups

namespace Checks.Rademacher

/-- The signs of the products of the entries of two plane vectors `(p, r)` and `(x, y)` and of
their determinant. -/
theorem sign_add_sign {p r x y : ℤ} (h : p ≠ 0 ∨ r ≠ 0) (h' : x ≠ 0 ∨ y ≠ 0) :
    (r * (p * y - r * x) * y).sign + (x * y).sign =
      (p * r).sign + (p * (p * y - r * x) * x).sign := by
  simp only [Int.sign_mul]
  rcases lt_trichotomy p 0 with hp | rfl | hp <;> rcases lt_trichotomy r 0 with hr | rfl | hr <;>
    rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy <;>
    simp_all [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos]
  all_goals
    first
    | ring1
    | rw [Int.sign_eq_neg_one_of_neg (by nlinarith)]; rfl
    | rw [Int.sign_eq_one_of_pos (by nlinarith)]

/-- The first column of a matrix of `SL(2, ℤ)` does not vanish. -/
theorem column_ne_zero (A : SL(2, ℤ)) : A 0 0 ≠ 0 ∨ A 1 0 ≠ 0 := by
  by_contra h
  push Not at h
  have := A.det_coe
  rw [det_fin_two, h.1, h.2] at this
  simp at this

/-- If the cocycle law holds for `B`, then it holds for `S B`. -/
theorem rademacherPhi_S_mul_mul {B : SL(2, ℤ)} (hB : ∀ A : SL(2, ℤ), rademacherPhi (B * A) =
      rademacherPhi A + rademacherPhi B - 3 * ((A 1 0 * B 1 0 * (B * A) 1 0).sign : ℚ))
    (A : SL(2, ℤ)) : rademacherPhi (ModularGroup.S * B * A) =
      rademacherPhi A + rademacherPhi (ModularGroup.S * B) -
        3 * ((A 1 0 * (ModularGroup.S * B) 1 0 * (ModularGroup.S * B * A) 1 0).sign : ℚ) := by
  have hd := B.det_coe
  rw [det_fin_two] at hd
  have e : ∀ C : SL(2, ℤ), (ModularGroup.S * C) 1 0 = C 0 0 := fun C => by
    simp [mul_apply, Fin.sum_univ_two, ModularGroup.coe_S]
  have h0 : ∀ i, (B * A) i 0 = B i 0 * A 0 0 + B i 1 * A 1 0 := fun i => by
    simp [mul_apply, Fin.sum_univ_two]
  have hc : A 1 0 = B 0 0 * (B * A) 1 0 - B 1 0 * (B * A) 0 0 := by
    rw [h0, h0]
    linear_combination -A 1 0 * hd
  have h := sign_add_sign (column_ne_zero B) (column_ne_zero (B * A))
  rw [← hc] at h
  have h' : ((B 1 0 * A 1 0 * (B * A) 1 0).sign : ℚ) + ((B * A) 0 0 * (B * A) 1 0).sign =
      (B 0 0 * B 1 0).sign + (B 0 0 * A 1 0 * (B * A) 0 0).sign := by exact_mod_cast h
  rw [mul_assoc, rademacherPhi_S_mul, rademacherPhi_S_mul, hB, e, e, mul_comm (A 1 0),
    mul_comm (A 1 0)]
  linear_combination -3 * h'

/-- **The cocycle law.** `Φ` is additive up to three times the sign of the product of the lower left
entries of `A`, `B` and `B A`. -/
theorem rademacherPhi_mul (B A : SL(2, ℤ)) :
    rademacherPhi (B * A) =
      rademacherPhi A + rademacherPhi B - 3 * ((A 1 0 * B 1 0 * (B * A) 1 0).sign : ℚ) := by
  have hmem : B ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]
    exact Subgroup.mem_top B
  have hT : ∀ (n : ℤ) (C : SL(2, ℤ)), (ModularGroup.T ^ n * C) 1 0 = C 1 0 := fun n C => by
    simp only [SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, mul_apply, Fin.sum_univ_two]
    simp
  induction hmem using Subgroup.closure_induction_left generalizing A with
  | one => simp [rademacherPhi_one]
  | mul_left x hx y _ ih =>
    rcases hx with rfl | rfl
    · exact rademacherPhi_S_mul_mul ih A
    · have h := rademacherPhi_T_zpow_mul 1
      have h' := hT 1
      rw [zpow_one] at h h'
      rw [mul_assoc, h, h, h', h', ih]
      ring
  | inv_mul_cancel x hx y _ ih =>
    rcases hx with rfl | rfl
    · have hS : ModularGroup.S * (ModularGroup.S * ModularGroup.S) = ModularGroup.S⁻¹ :=
        eq_inv_of_mul_eq_one_left (by decide)
      rw [show ModularGroup.S⁻¹ * y = ModularGroup.S * (ModularGroup.S * (ModularGroup.S * y)) by
        rw [← hS, mul_assoc, mul_assoc]]
      exact rademacherPhi_S_mul_mul (rademacherPhi_S_mul_mul (rademacherPhi_S_mul_mul ih)) A
    · have h := rademacherPhi_T_zpow_mul (-1)
      have h' := hT (-1)
      rw [zpow_neg_one] at h h'
      rw [mul_assoc, h, h, h', h', ih]
      ring

/-- `Φ` is the only function with the cocycle law, the value `0` at `S` and the value `1` at `T`. -/
theorem eq_rademacherPhi {f : SL(2, ℤ) → ℚ}
    (hf : ∀ B A : SL(2, ℤ), f (B * A) = f A + f B - 3 * ((A 1 0 * B 1 0 * (B * A) 1 0).sign : ℚ))
    (hS : f ModularGroup.S = 0) (hT : f ModularGroup.T = 1) : f = rademacherPhi := by
  have hg : ∀ B A, f (B * A) - rademacherPhi (B * A) =
      f B - rademacherPhi B + (f A - rademacherPhi A) := fun B A => by
    rw [hf, rademacherPhi_mul]
    ring
  have h1 : f 1 - rademacherPhi 1 = 0 := by simpa using hg 1 1
  funext A
  have hmem : A ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]
    exact Subgroup.mem_top A
  refine sub_eq_zero.1 ?_
  induction hmem using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · simpa [rademacherPhi_one, hS] using rademacherPhi_S_mul 1
    · simpa [rademacherPhi_one, hT, sub_eq_zero] using (rademacherPhi_T_zpow_mul 1 1).symm
  | one => exact h1
  | mul x y _ _ hx hy => rw [hg, hx, hy, add_zero]
  | inv x _ hx => simpa [hx, h1] using (hg x x⁻¹).symm

end Checks.Rademacher
