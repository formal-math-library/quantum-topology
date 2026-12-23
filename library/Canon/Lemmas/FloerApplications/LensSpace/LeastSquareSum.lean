/-
The sum of the least squares of a linear lattice over its classes.
-/
import Canon.Lemmas.FloerApplications.LensSpace.LeastSquare
import Canon.Lemmas.NumberTheory.DedekindInverse
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Least squares and Dedekind sums

For a string of length `n` with numerator `p` and denominator `q` the least square in the class of
`1 - p - q` is `n + 12 s(q, p) + 2 (p - 1) / p`, by reciprocity, and the least squares of the `p`
classes add up to `p n + 4 p s(q, p)`.  This is the relation between the correction terms of a
lens space and its Casson–Walker invariant.

## Main results

* `FarFloer.LensSpace.leastSquare_one_sub`: the value at `1 - p - q`.
* `FarFloer.LensSpace.sum_leastSquare`: the sum over the classes.
-/

open Finset Greene

noncomputable section

namespace FarFloer.LensSpace

/-- **The least square in the class of `1 - p - q`.** -/
theorem leastSquare_one_sub : ∀ (l : List ℤ) (_ : ∀ b ∈ l, (2 : ℤ) ≤ b),
    leastSquare l (1 - num l - den l) =
      (l.length : ℚ) + 12 * dedekindSum (den l) (num l).toNat + 2 * ((num l : ℚ) - 1) / num l
  | [], _ => by simp [leastSquare, dedekindSum]
  | a :: t, hl => by
    have ht : ∀ b ∈ t, (2 : ℤ) ≤ b := fun b hb => hl b (List.mem_cons_of_mem a hb)
    have ih := leastSquare_one_sub t ht
    obtain ⟨hq, hqp, hr, hrq⟩ := num_tail_bounds hl
    have hC := linearSteps t ht
    have hp : 0 < num (a :: t) := hq.trans hqp
    rw [den_cons, leastSquare_eq_leastTerm hl hC ⟨1, by ring⟩
      (abs_le.2 ⟨by omega, by omega⟩), leastTerm]
    rw [show 1 - num (a :: t) - num t + num (a :: t) + den t = 1 - num t - den t + 2 * den t by
      ring]
    have hstep := hC (1 - num t - den t) ⟨1, by ring⟩ (abs_le.2 ⟨by omega, by omega⟩)
    push_cast at hstep
    rw [eq_add_of_sub_eq hstep, ih]
    -- the Dedekind sums
    obtain ⟨p, hpN⟩ := Int.eq_ofNat_of_zero_le hp.le
    obtain ⟨q, hqN⟩ := Int.eq_ofNat_of_zero_le hq.le
    have hcop : p.Coprime q := by
      have := isCoprime_num_den (a :: t)
      rw [den_cons, hpN, hqN] at this
      exact Nat.isCoprime_iff_coprime.1 this
    have hrec := dedekindSum_reciprocity (M := p) (N := q) (by omega) (by omega) hcop
    have hneg : dedekindSum (den t) q = -dedekindSum (p : ℤ) q := by
      rw [← dedekindSum_neg]
      refine dedekindSum_congr (Int.modEq_iff_dvd.2 ⟨-a, ?_⟩)
      rw [← hpN, num_cons, hqN]
      ring
    rw [hpN, hqN, Int.toNat_natCast, Int.toNat_natCast, hneg]
    rw [show dedekindSum (p : ℤ) q = (((p : ℚ) / q + q / p + 1 / ((p : ℚ) * q) - 3) / 12
      - dedekindSum q p) by linarith]
    have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    push_cast [List.length_cons]
    field_simp
    ring

/-- Weighted partial sums: `∑_{j<N} ∑_{l<j} f l = ∑_{l<N} (N - 1 - l) f l`. -/
theorem sum_range_sum_range (f : ℕ → ℚ) (N : ℕ) :
    ∑ j ∈ range N, ∑ i ∈ range j, f i = ∑ i ∈ range N, ((N : ℚ) - 1 - i) * f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => (((N + 1 : ℕ) : ℚ) - 1 - i) * f i),
      ← sum_add_distrib]
    push_cast
    rw [add_sub_cancel_right, sub_self, zero_mul, add_zero]
    exact sum_congr rfl fun i _ => by ring

/-- The least squares along the classes `1 - p - q + 2 q j`, by the residues of `q l`. -/
theorem leastSquare_one_sub_add {l : List ℤ} (hl : ∀ b ∈ l, (2 : ℤ) ≤ b) (j : ℕ) :
    leastSquare l (1 - num l - den l + 2 * den l * j) =
      leastSquare l (1 - num l - den l) +
        ∑ i ∈ range j, 4 * (2 * (((den l * i) % num l : ℤ) : ℚ) + 1 - num l) / num l := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hp := num_pos l hl
    have h0 := Int.emod_nonneg (den l * j) hp.ne'
    have h1 := Int.emod_lt_of_pos (den l * j) hp
    have hd := Int.mul_ediv_add_emod (den l * j) (num l)
    set i := den l * j % num l with hi
    set k := den l * j / num l with hk
    have hstep := leastSquare_add_two_den hl (N := 1 - num l - den l + 2 * i) ⟨1 + i, by ring⟩
      (abs_le.2 ⟨by omega, by omega⟩)
    rw [sum_range_succ, ← add_assoc, ← ih]
    rw [show 1 - num l - den l + 2 * den l * ((j + 1 : ℕ) : ℤ) =
      1 - num l - den l + 2 * i + 2 * den l + 2 * num l * k by
        push_cast; linear_combination -2 * hd,
      show 1 - num l - den l + 2 * den l * (j : ℤ) =
        1 - num l - den l + 2 * i + 2 * num l * k by linear_combination -2 * hd,
      leastSquare_add_mul, leastSquare_add_mul, eq_add_of_sub_eq hstep]
    push_cast
    ring

/-- **The sum of the least squares over the classes.** -/
theorem sum_leastSquare {l : List ℤ} (hl : ∀ b ∈ l, (2 : ℤ) ≤ b) :
    ∑ j ∈ range (num l).toNat, leastSquare l (1 - num l - den l + 2 * den l * j) =
      (num l : ℚ) * l.length + 4 * num l * dedekindSum (den l) (num l).toNat := by
  have hp := num_pos l hl
  obtain ⟨hd0, hdp⟩ := den_nonneg_and_lt_num l hl
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le hp.le
  obtain ⟨M, hM⟩ := Int.eq_ofNat_of_zero_le hd0
  have hN0 : 0 < N := by omega
  have hcop : M.Coprime N := by
    have := isCoprime_num_den l
    rw [hN, hM] at this
    exact (Nat.isCoprime_iff_coprime.1 this).symm
  rw [sum_congr rfl fun j _ => leastSquare_one_sub_add hl j, sum_add_distrib, sum_const,
    card_range, nsmul_eq_mul, sum_range_sum_range, leastSquare_one_sub l hl]
  simp only [hN, hM, Int.toNat_natCast, Int.cast_natCast]
  have hres : ∀ i : ℕ, (M : ℤ) * i % (N : ℤ) = ((M * i % N : ℕ) : ℤ) := fun i => by push_cast; rfl
  simp only [hres, Int.cast_natCast]
  have h1 : ∑ i ∈ range N, ((M * i % N : ℕ) : ℚ) = ∑ i ∈ range N, (i : ℚ) :=
    Nat.sum_range_mul_mod hN0 hcop fun r => (r : ℚ)
  have h2 : ∑ i ∈ range N, (i : ℚ) = (N : ℚ) * (N - 1) / 2 := by
    have := congrArg (fun x : ℤ => (x : ℚ)) (Nat.two_mul_sum_range N)
    push_cast at this
    linarith
  have h3 : ∑ i ∈ range N, (i : ℚ) * ((M * i % N : ℕ) : ℚ) =
      (N : ℚ) ^ 2 * dedekindSum M N + (N : ℚ) ^ 2 * (N - 1) / 4 := by
    have hN' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN0.ne'
    rw [dedekindSum_eq_residues hN0 hcop, Int.cast_sum]
    simp only [Int.cast_mul, Int.cast_natCast]
    field_simp
    ring
  have h4 : ∑ i ∈ range N, ((N : ℚ) - 1 - i) *
      (4 * (2 * ((M * i % N : ℕ) : ℚ) + 1 - N) / N) =
      4 / (N : ℚ) * (((N : ℚ) - 1) * (2 * ∑ i ∈ range N, ((M * i % N : ℕ) : ℚ))
        + ((N : ℚ) - 1) * (1 - N) * N
        - 2 * ∑ i ∈ range N, (i : ℚ) * ((M * i % N : ℕ) : ℚ)
        - (1 - N) * ∑ i ∈ range N, (i : ℚ)) := by
    conv_rhs => enter [2, 1, 1, 2]; rw [show ((N : ℚ) - 1) * (1 - N) * N =
      ∑ _i ∈ range N, ((N : ℚ) - 1) * (1 - N) by rw [sum_const, card_range, nsmul_eq_mul]; ring]
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h4, h1, h2, h3]
  have hN' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN0.ne'
  field_simp
  ring

end FarFloer.LensSpace
