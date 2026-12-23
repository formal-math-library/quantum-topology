import Canon.Bridge.Proofs.WRT.StarSurgery.Chain
import Mathlib.Analysis.Fourier.Notation

/-!
# The sum over the colour of the centre as a quadratic phase sum

The summand at the colour `j` of the centre is even of period `2 r`. Expanding the three Gauss
kernels turns the sum into a sum over `x` in the box of the multiplicities `pᵢ` of sums over a
period `2 D r`, `D = ∏ pᵢ`, of `exp (2πi (-H n² / (4 r) - A n))` times
`∏ sin (π (n / r + 2 xᵢ) / pᵢ) / sin (π n / r)`, with `H = ∑ qᵢ / pᵢ` and `A = ∑ qᵢ xᵢ / pᵢ`.

## Main results

* `WRT.sum_star_levelKernel_eq`
-/

noncomputable section

open Finset Canon
open scoped FourierTransform Real

namespace WRT

/-- Half a turn as a character. -/
theorem expPiI_eq_coe_fourierChar (x : ℚ) : expPiI x = (𝐞 ((x : ℝ) / 2) : ℂ) := by
  rw [expPiI_apply, Real.fourierChar_apply]
  congr 1
  push_cast
  ring

/-- The kernel of `(1, 0)` is a sine. -/
theorem expPiI_sub_expPiI_neg (x : ℚ) :
    expPiI x - expPiI (-x) = 2 * Complex.I * Complex.sin ((π : ℂ) * (x : ℂ)) := by
  rw [expPiI_apply, expPiI_apply, Complex.sin]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The kernel as a sum of phases times sines. -/
theorem levelKernel_eq_sum_sin {p r : ℕ} (hp : 0 < p) (hr : 0 < r) (q n : ℤ) :
    levelKernel p q r n = 2 * Complex.I * ∑ x ∈ range p,
      (𝐞 (-((q : ℝ) * (x : ℝ) ^ 2 / p) * r) : ℂ) *
        (𝐞 (-((q : ℝ) / p) / 4 * (n : ℝ) ^ 2 / r + -((q : ℝ) * x / p) * n) : ℂ) *
        Complex.sin ((π : ℂ) * (((n : ℂ) / r + 2 * x) / p)) := by
  rw [levelKernel, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  simp only [neg_div]
  rw [expPiI_sub_expPiI_neg, expPiI_eq_coe_fourierChar, ← Circle.coe_mul,
    ← AddChar.map_add_eq_mul]
  push_cast
  rw [show ((n : ℂ) + 2 * r * x) / (p * r) = ((n : ℂ) / r + 2 * x) / p by
    have : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
    field_simp]
  rw [show -((q : ℝ) * ((n : ℝ) + 2 * r * x) ^ 2 / (2 * p * r)) / 2 =
    -((q : ℝ) * (x : ℝ) ^ 2 / p) * r +
      (-((q : ℝ) / p) / 4 * (n : ℝ) ^ 2 / r + -((q : ℝ) * x / p) * n) by
    field_simp
    ring]
  ring_nf

variable {r : ℕ}

/-- A function of period `2 r` summed over `D` periods. -/
theorem sum_range_mul_of_periodic {f : ℤ → ℂ} (hf : ∀ j, f (j + 2 * r) = f j) : ∀ D : ℕ,
    ∑ j ∈ range (D * (2 * r)), f j = D * ∑ j ∈ range (2 * r), f j
  | 0 => by simp
  | D + 1 => by
    rw [Nat.succ_mul, sum_range_add, sum_range_mul_of_periodic hf D, Nat.cast_succ, add_one_mul]
    refine congrArg _ (sum_congr rfl fun j _ => ?_)
    have h : ∀ d : ℕ, f (j + d * (2 * r)) = f j := fun d => by
      induction d with
      | zero => simp
      | succ d ih => rw [← ih, ← hf (j + d * (2 * r))]; congr 1; push_cast; ring
    rw [← h D]
    congr 1
    push_cast
    ring

/-- The summand at a colour of the centre of a star. -/
def starTerm {s : ℕ} (p : Fin s → ℕ) (q : Fin s → ℤ) (r : ℕ) (j : ℤ) : ℂ :=
  levelKernel 1 0 r j ^ 2 * ∏ i, (levelKernel (p i) (q i) r j / levelKernel 1 0 r j)

/-- The summand is even. -/
theorem starTerm_neg {s : ℕ} {p : Fin s → ℕ} (hp : ∀ i, 0 < p i) (hr : 0 < r) (q : Fin s → ℤ)
    (j : ℤ) : starTerm p q r (-j) = starTerm p q r j := by
  simp only [starTerm, levelKernel_neg _ (hp _) hr, levelKernel_neg _ one_pos hr, neg_sq,
    neg_div_neg_eq]

/-- The summand has the period `2 r`. -/
theorem starTerm_periodic {s : ℕ} {p : Fin s → ℕ} (hp : ∀ i, 0 < p i) (hr : 0 < r) (q : Fin s → ℤ)
    (j : ℤ) : starTerm p q r (j + 2 * r) = starTerm p q r j := by
  simp only [starTerm, levelKernel_add_two_mul _ (hp _) hr, levelKernel_add_two_mul _ one_pos hr]

/-- **The sum over the colour of the centre as a quadratic phase sum.** -/
theorem sum_star_levelKernel_eq (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) (q : Fin 3 → ℤ) (k : ℕ) :
    ∑ i ∈ range (k + 1), starTerm p q (k + 2) ((i : ℤ) + 1) =
      -2 / (∏ i, (p i : ℂ)) * ∑ x ∈ Fintype.piFinset fun i => range (p i),
        (𝐞 (-(∑ i, (q i : ℝ) * (x i : ℝ) ^ 2 / p i) * (k + 2 : ℕ)) : ℂ) *
          ∑ n ∈ range (2 * (∏ i, p i) * (k + 2)) with ¬ (k + 2) ∣ n,
            (𝐞 (-(∑ i, (q i : ℝ) / p i) / 4 * (n : ℝ) ^ 2 / (k + 2 : ℕ) +
                -(∑ i, (q i : ℝ) * x i / p i) * n) : ℂ) *
              ((∏ i, Complex.sin ((π : ℂ) * ((((n / (k + 2 : ℕ) : ℝ) : ℂ) + 2 * x i) / p i))) /
                (Real.sin (π * (n / (k + 2 : ℕ))) : ℂ)) := by
  set r := k + 2 with hr
  have hr0 : 0 < r := by omega
  set D := ∏ i, p i with hD
  set f : ℤ → ℂ := starTerm p q r with hf
  have hS : ∀ n : ℤ, levelKernel 1 0 r n = 2 * Complex.I * Complex.sin ((π : ℂ) * ((n : ℂ) / r)) :=
    fun n => by
      rw [levelKernel_one_zero, neg_div, expPiI_sub_expPiI_neg]
      push_cast
      rfl
  have hzero : ∀ n : ℕ, r ∣ n → f n = 0 := fun n ⟨c, hc⟩ => by
    have : levelKernel 1 0 r (n : ℤ) = 0 := by
      rw [hS, hc, show (((r * c : ℕ) : ℤ) : ℂ) / r = ((c : ℤ) : ℂ) by
          have : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr0.ne'
          push_cast
          field_simp,
        mul_comm (π : ℂ), Complex.sin_int_mul_pi, mul_zero]
    simp [hf, starTerm, this]
  have hhalf := sum_range_two_mul_eq_of_even (starTerm_periodic hp hr0 q)
    (starTerm_neg hp hr0 q) (hzero 0 (dvd_zero r)) (hzero r dvd_rfl)
  rw [show r - 1 = k + 1 by omega] at hhalf
  have hlong := sum_range_mul_of_periodic (starTerm_periodic hp hr0 q) D
  rw [hhalf] at hlong
  have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (prod_pos fun i _ => hp i).ne'
  rw [show (∏ i, (p i : ℂ)) = (D : ℂ) by rw [hD, Nat.cast_prod], div_mul_eq_mul_div,
    eq_div_iff hD0, mul_sum]
  refine mul_left_cancel₀ (two_ne_zero (α := ℂ)) ?_
  rw [← mul_assoc, mul_right_comm, mul_comm 2 (D : ℂ), mul_assoc, ← hlong,
    show D * (2 * r) = 2 * D * r by ring,
    ← sum_filter_add_sum_filter_not (range (2 * D * r)) (fun n => r ∣ n),
    sum_eq_zero fun n hn => hzero n (mem_filter.1 hn).2, zero_add, mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  simp only [starTerm, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  simp only [levelKernel_eq_sum_sin (hp _) hr0, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin, prod_univ_sum, hS]
  simp only [mul_sum, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [Complex.ofReal_sin]
  simp only [Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast]
  have e1 : ∏ i, (𝐞 (-((q i : ℝ) * (x i : ℝ) ^ 2 / p i) * r) : ℂ) =
      (𝐞 (-(∑ i, (q i : ℝ) * (x i : ℝ) ^ 2 / p i) * r) : ℂ) := by
    simp only [Fin.prod_univ_three, Fin.sum_univ_three, ← Circle.coe_mul,
      ← AddChar.map_add_eq_mul]
    congr 2
    ring
  have e2 : ∏ i, (𝐞 (-((q i : ℝ) / p i) / 4 * (n : ℝ) ^ 2 / r + -((q i : ℝ) * x i / p i) * n) : ℂ)
      = (𝐞 (-(∑ i, (q i : ℝ) / p i) / 4 * (n : ℝ) ^ 2 / r +
          -(∑ i, (q i : ℝ) * x i / p i) * n) : ℂ) := by
    simp only [Fin.prod_univ_three, Fin.sum_univ_three, ← Circle.coe_mul,
      ← AddChar.map_add_eq_mul]
    congr 2
    ring
  rw [e1, e2]
  generalize (𝐞 (-(∑ i, (q i : ℝ) * (x i : ℝ) ^ 2 / p i) * r) : ℂ) = a
  generalize (𝐞 (-(∑ i, (q i : ℝ) / p i) / 4 * (n : ℝ) ^ 2 / r +
      -(∑ i, (q i : ℝ) * x i / p i) * n) : ℂ) = b
  generalize ∏ i, Complex.sin ((π : ℂ) * (((n : ℂ) / r + 2 * x i) / p i)) = P
  rcases eq_or_ne (Complex.sin ((π : ℂ) * ((n : ℂ) / r))) 0 with h | h
  · simp [h]
  · field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring

end WRT

end
