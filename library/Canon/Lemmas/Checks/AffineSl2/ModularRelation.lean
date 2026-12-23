import Canon.AffineSl2.ModularInvariant
import Canon.Lemmas.Analysis.QuadraticGaussSum

/-!
# The modular relations of affine `sl₂`

The matrices `S` and `T` of affine `sl₂` satisfy the relations `(S T)³ = S²` and `S⁴ = 1` of the
modular group, at every level.  The entries of `S T S` are quadratic Gauss sums.

## Main results

* `Checks.AffineSl2.sMatrix_pow_two`: the square of `S` is the identity.
* `Checks.AffineSl2.sMatrix_mul_tMatrix_pow_three`: the relation `(S T)³ = S²`.
-/

open Finset AffineSl2 Complex
open scoped Real

noncomputable section

namespace Checks.AffineSl2

section Periodic

variable {N : ℕ} {p : ℤ → ℂ}

/-- The sum of a periodic function over a period does not depend on where it begins. -/
theorem sum_range_shift (hp : ∀ b, p (b + N) = p b) (m : ℤ) :
    ∑ b ∈ range N, p (b + m) = ∑ b ∈ range N, p b := by
  have step : ∀ m : ℤ, ∑ b ∈ range N, p (b + (m + 1)) = ∑ b ∈ range N, p (b + m) := fun m => by
    have h := (sum_range_succ (fun b : ℕ => p (b + m)) N).symm.trans
      (sum_range_succ' (fun b : ℕ => p (b + m)) N)
    rw [add_comm (N : ℤ), hp, Nat.cast_zero, zero_add] at h
    refine (sum_congr rfl fun b _ => ?_).trans (add_right_cancel h).symm
    congr 1
    push_cast
    ring
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih => rw [step, ih]
  | pred m ih => rw [← ih, ← step (-m - 1), sub_add_cancel]

end Periodic

variable {k : ℕ}

/-- The sum over a period of an even function that vanishes at `0` and half way is twice the sum
over the first half. -/
theorem sum_range_even {F : ℤ → ℂ} (hF : ∀ b, F (b + (2 * (k + 2) : ℕ)) = F b)
    (he : ∀ b, F (-b) = F b) (h0 : F 0 = 0) (hn : F (k + 2) = 0) :
    ∑ b ∈ range (2 * (k + 2)), F b = 2 * ∑ b : Fin (k + 1), F (b + 1) := by
  have h₁ : ∑ b ∈ range (k + 2), F b = ∑ b ∈ range (k + 1), F (b + 1) := by
    rw [sum_range_succ', Nat.cast_zero, h0, add_zero]
    exact sum_congr rfl fun b _ => by rw [Nat.cast_succ]
  have h₂ : ∑ b ∈ range (k + 2), F (k + 2 + b : ℕ) = ∑ b ∈ range (k + 1), F (b + 1) := by
    rw [sum_range_succ', add_zero, Nat.cast_add, Nat.cast_two, hn, add_zero, ← sum_range_reflect]
    refine sum_congr rfl fun b hb => ?_
    rw [← he, ← hF]
    congr 1
    have := mem_range.1 hb
    omega
  rw [two_mul, sum_range_add, h₁, h₂, two_mul,
    Fin.sum_univ_eq_sum_range (fun b : ℕ => F ((b : ℤ) + 1)) (k + 1)]

/-- The character `exp (πi m / (k + 2))` of the integers. -/
def phase (k : ℕ) (m : ℤ) : ℂ := cexp (π * I * m / (k + 2))

/-- The character is multiplicative. -/
theorem phase_add (m m' : ℤ) : phase k (m + m') = phase k m * phase k m' := by
  rw [phase, phase, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The character has period `2 (k + 2)`. -/
theorem phase_period (j : ℤ) : phase k (2 * (k + 2) * j) = 1 := by
  have hn : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (k + 1).succ_ne_zero
  rw [phase, Complex.exp_eq_one_iff]
  exact ⟨j, by push_cast; field_simp⟩

/-- The sine in terms of the character. -/
theorem sin_eq_phase (m : ℤ) :
    Complex.sin (π * m / (k + 2)) = (phase k (-m) - phase k m) * I / 2 := by
  rw [Complex.sin, phase, phase]
  congr 4 <;> push_cast <;> ring

/-- Sums of products of two sines with an even periodic function, in terms of its Fourier
transform. -/
theorem sum_sin_mul_sin {g G : ℤ → ℂ} (hg : ∀ b, g (b + (2 * (k + 2) : ℕ)) = g b)
    (hge : ∀ b, g (-b) = g b) (hG : ∀ m, ∑ b ∈ range (2 * (k + 2)), phase k (m * b) * g b = G m)
    (hGe : ∀ m, G (-m) = G m) (a c : ℤ) :
    ∑ b : Fin (k + 1), Complex.sin (π * (a * (b + 1) : ℤ) / (k + 2)) * g (b + 1) *
      Complex.sin (π * ((b + 1) * c : ℤ) / (k + 2)) = (G (a - c) - G (a + c)) / 4 := by
  have hn : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (k + 1).succ_ne_zero
  let F : ℤ → ℂ := fun b => Complex.sin (π * (a * b : ℤ) / (k + 2)) * g b *
    Complex.sin (π * (b * c : ℤ) / (k + 2))
  have hs : ∀ m j : ℤ, Complex.sin (π * (m + 2 * (k + 2) * j : ℤ) / (k + 2)) =
      Complex.sin (π * m / (k + 2)) := fun m j => by
    rw [sin_eq_phase, sin_eq_phase, phase_add, phase_period, mul_one,
      show -(m + 2 * (k + 2) * j : ℤ) = -m + 2 * (k + 2) * (-j) by ring, phase_add, phase_period,
      mul_one]
  have h := sum_range_even (F := F)
    (fun b => by
      show _ * g _ * _ = _ * g b * _
      rw [hg, ← hs (a * b) a, ← hs (b * c) c]
      congr 6 <;> push_cast <;> ring)
    (fun b => by
      simp only [F, hge]
      rw [mul_neg, neg_mul, Int.cast_neg, Int.cast_neg, mul_neg, mul_neg, neg_div, neg_div,
        Complex.sin_neg, Complex.sin_neg]
      ring)
    (by simp [F])
    (by
      have : (π : ℂ) * (a * (k + 2 : ℤ) : ℤ) / (k + 2) = a * π := by
        push_cast
        field_simp
      simp only [F, this, Complex.sin_int_mul_pi, zero_mul])
  have h' : ∑ b ∈ range (2 * (k + 2)), F b = (G (a - c) - G (a + c)) / 2 := by
    have e : ∀ b : ℤ, F b = (phase k ((a - c) * b) * g b + phase k (-(a - c) * b) * g b -
        phase k ((a + c) * b) * g b - phase k (-(a + c) * b) * g b) / 4 := fun b => by
      simp only [F, sin_eq_phase]
      rw [show (a - c) * b = a * b + -(b * c) by ring, show -(a - c) * b = -(a * b) + b * c by ring,
        show (a + c) * b = a * b + b * c by ring, show -(a + c) * b = -(a * b) + -(b * c) by ring]
      simp only [phase_add]
      linear_combination (phase k (-(a * b)) - phase k (a * b)) * g b *
        (phase k (-(b * c)) - phase k (b * c)) / 4 * I_sq
    simp only [e, ← sum_div, sum_sub_distrib, sum_add_distrib, hG, hGe]
    ring
  linear_combination (h' - h) / 2

/-- The sum of a character over a period. -/
theorem sum_phase (m : ℤ) : ∑ b ∈ range (2 * (k + 2)), phase k (m * b) =
    if (2 * (k + 2) : ℤ) ∣ m then (2 * (k + 2) : ℂ) else 0 := by
  have hn : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (k + 1).succ_ne_zero
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    simp [mul_assoc (2 * (k + 2 : ℤ)), phase_period]
  · have h₁ := sum_range_shift (N := 2 * (k + 2)) (p := fun b => phase k (m * b))
      (fun b => by
        rw [show m * (b + (2 * (k + 2) : ℕ)) = m * b + 2 * (k + 2) * m by push_cast; ring,
          phase_add, phase_period, mul_one]) 1
    have e : ∀ b : ℤ, phase k (m * (b + 1)) = phase k (m * b) * phase k m := fun b => by
      rw [mul_add, mul_one, phase_add]
    simp only [e, ← sum_mul] at h₁
    refine (mul_right_eq_self₀.1 h₁).resolve_left fun h₂ => h ?_
    rw [phase, Complex.exp_eq_one_iff] at h₂
    obtain ⟨j, hj⟩ := h₂
    refine ⟨j, ?_⟩
    have : (m : ℂ) = 2 * (k + 2) * j := by
      have := Complex.two_pi_I_ne_zero
      field_simp at hj
      linear_combination hj
    exact_mod_cast this

/-- The entries of `S`. -/
theorem sMatrix_apply (a b : Fin (k + 1)) : sMatrix k a b =
    √(2 / (k + 2)) * Complex.sin (π * ((a + 1) * (b + 1) : ℤ) / (k + 2)) := by
  simp only [sMatrix, Matrix.of_apply]
  push_cast
  rfl

/-- The entries of `S D S` for the diagonal matrix `D` of an even periodic function. -/
theorem sum_sMatrix {g G : ℤ → ℂ} (hg : ∀ b, g (b + (2 * (k + 2) : ℕ)) = g b)
    (hge : ∀ b, g (-b) = g b) (hG : ∀ m, ∑ b ∈ range (2 * (k + 2)), phase k (m * b) * g b = G m)
    (hGe : ∀ m, G (-m) = G m) (a c : Fin (k + 1)) :
    ∑ b, sMatrix k a b * g (b + 1) * sMatrix k b c =
      (G ((a + 1) - (c + 1)) - G ((a + 1) + (c + 1))) / (2 * (k + 2)) := by
  have hr : ((√(2 / (k + 2)) : ℝ) : ℂ) ^ 2 = 2 / (k + 2) := by
    rw [← ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  have e : ∀ b, sMatrix k a b * g (b + 1) * sMatrix k b c = 2 / (k + 2) *
      (Complex.sin (π * ((a + 1) * (b + 1) : ℤ) / (k + 2)) * g (b + 1) *
        Complex.sin (π * ((b + 1) * (c + 1) : ℤ) / (k + 2))) := fun b => by
    rw [← hr, sMatrix_apply, sMatrix_apply]
    ring
  have hn : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (k + 1).succ_ne_zero
  simp only [e, ← mul_sum, sum_sin_mul_sin hg hge hG hGe]
  field_simp
  ring

/-- The square of the matrix `S` is the identity. -/
theorem sMatrix_pow_two (k : ℕ) : sMatrix k ^ 2 = 1 := by
  have hn : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (k + 1).succ_ne_zero
  ext a c
  have h := sum_sMatrix (k := k) (g := 1) (fun _ => rfl) (fun _ => rfl)
    (fun m => (sum_congr rfl fun b _ => mul_one _).trans (sum_phase m)) (fun m => by simp) a c
  have h₁ : ¬ (2 * (k + 2) : ℤ) ∣ (a + 1) + (c + 1) := fun h => by
    have := Int.le_of_dvd (by omega) h
    omega
  have h₂ : (2 * (k + 2) : ℤ) ∣ (a + 1) - (c + 1) ↔ a = c := by
    refine ⟨fun h => ?_, fun h => by simp [h]⟩
    have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; omega)
    omega
  rw [if_neg h₁, if_congr h₂ rfl rfl] at h
  simp only [Pi.one_apply, mul_one] at h
  rw [pow_two, Matrix.mul_apply, h, Matrix.one_apply]
  split_ifs <;> simp [hn]

/-- The quadratic character `exp (πi m² / 2n)`, `n = k + 2`. -/
def gauss (k : ℕ) (m : ℤ) : ℂ := cexp (π * I * m ^ 2 / (2 * (k + 2)))

/-- The quadratic character has period `2 (k + 2)`. -/
theorem gauss_add_period (m : ℤ) : gauss k (m + (2 * (k + 2) : ℕ)) = gauss k m := by
  have hn : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (k + 1).succ_ne_zero
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨m + k + 2, ?_⟩
  push_cast
  field_simp
  ring

/-- The Fourier transform of the quadratic character. -/
theorem sum_phase_mul_gauss (m : ℤ) : ∑ b ∈ range (2 * (k + 2)), phase k (m * b) * gauss k b =
    (gauss k m)⁻¹ * (√(2 * (k + 2)) * cexp (π * I / 4)) := by
  have hn : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (k + 1).succ_ne_zero
  have e : ∀ b : ℤ, phase k (m * b) * gauss k b = (gauss k m)⁻¹ * gauss k (b + m) := fun b => by
    rw [phase, gauss, gauss, gauss, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have h := sum_range_exp_pi_I_sq_div (k + 2) (by omega)
  push_cast at h
  simp only [e, ← mul_sum]
  rw [sum_range_shift gauss_add_period, ← h]
  rfl

/-- The matrix `T` in terms of the quadratic character. -/
theorem tMatrix_eq (k : ℕ) : tMatrix k =
    Matrix.diagonal fun a : Fin (k + 1) => cexp (-(π * I / 4)) * gauss k (a + 1) := by
  have hn : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (k + 1).succ_ne_zero
  refine congrArg Matrix.diagonal (funext fun a => ?_)
  rw [gauss, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-- **The modular relation** `(S T)³ = S²`. -/
theorem sMatrix_mul_tMatrix_pow_three (k : ℕ) : (sMatrix k * tMatrix k) ^ 3 = sMatrix k ^ 2 := by
  have hn : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (k + 1).succ_ne_zero
  have ht : cexp (-(π * I / 4)) * cexp (π * I / 4) = 1 := by rw [← Complex.exp_add]; simp
  have ht2 : cexp (-(π * I / 4)) ^ 2 = -I := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg_pi_div_two_mul_I]
    congr 1
    push_cast
    ring
  have hr : ((√(2 * (k + 2)) : ℝ) : ℂ) = (k + 2) * √(2 / (k + 2)) := by
    rw [show (2 * ((k : ℝ) + 2)) = (k + 2) ^ 2 * (2 / (k + 2)) by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    push_cast
    rfl
  have hge : ∀ b, gauss k (-b) = gauss k b := fun b => by simp [gauss]
  have key : tMatrix k * (sMatrix k * tMatrix k * sMatrix k) * tMatrix k = sMatrix k := by
    ext a c
    have h := sum_sMatrix gauss_add_period hge sum_phase_mul_gauss (fun m => by rw [hge]) a c
    have h₁ : (gauss k ((a + 1) - (c + 1)))⁻¹ =
        (gauss k (a + 1))⁻¹ * (gauss k (c + 1))⁻¹ * phase k ((a + 1) * (c + 1)) := by
      simp only [gauss, phase, ← Complex.exp_neg, ← Complex.exp_add]
      congr 1
      push_cast
      field_simp
      ring
    have h₂ : (gauss k ((a + 1) + (c + 1)))⁻¹ =
        (gauss k (a + 1))⁻¹ * (gauss k (c + 1))⁻¹ * phase k (-((a + 1) * (c + 1))) := by
      simp only [gauss, phase, ← Complex.exp_neg, ← Complex.exp_add]
      congr 1
      push_cast
      field_simp
      ring
    have e : ∀ b, sMatrix k a b * (cexp (-(π * I / 4)) * gauss k (b + 1)) * sMatrix k b c =
        cexp (-(π * I / 4)) * (sMatrix k a b * gauss k (b + 1) * sMatrix k b c) := fun b => by ring
    rw [tMatrix_eq, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, e, ← mul_sum]
    rw [h, h₁, h₂, sMatrix_apply, sin_eq_phase, hr]
    have ha : gauss k (a + 1) ≠ 0 := Complex.exp_ne_zero _
    have hc : gauss k (c + 1) ≠ 0 := Complex.exp_ne_zero _
    field_simp
    linear_combination √(2 / (k + 2)) * (phase k ((a + 1) * (c + 1)) -
      phase k (-((a + 1) * (c + 1)))) * (cexp (-(π * I / 4)) ^ 2 * ht + ht2)
  calc (sMatrix k * tMatrix k) ^ 3
      = sMatrix k * (tMatrix k * (sMatrix k * tMatrix k * sMatrix k) * tMatrix k) := by
        simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
    _ = sMatrix k ^ 2 := by rw [key, pow_two]

end Checks.AffineSl2
