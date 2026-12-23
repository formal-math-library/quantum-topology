/-
Least squares of a linear lattice as a function of the class modulo the numerator.
-/
import Canon.Lemmas.FloerApplications.LensSpace.LeastSquareSum
import Mathlib.Data.ZMod.Basic

/-!
# Least squares as a function of the class

The least square in the class of `1 - p - q + 2 m` depends on `m` modulo `p`.  Its mixed difference
along `1` and `q` is `8 / p - 8 δ`, its values are a quadratic function of the class modulo eight,
and their sum is `p n + 4 p s(q, p)`.

## Main definitions

* `FarFloer.LensSpace.classSquare l x`: the least square in a class.

## Main results

* `FarFloer.LensSpace.classSquare_mixed_difference`.
* `FarFloer.LensSpace.exists_classSquare_den_mul`: the quadratic function modulo eight.
* `FarFloer.LensSpace.sum_classSquare`.
* `FarFloer.LensSpace.apply_eq_of_add_apply_sub`: a periodic function with constant differences
  along a generator is constant.
-/

open Finset Greene

noncomputable section

namespace FarFloer.LensSpace

variable {p : ℕ} [NeZero p]

/-- A function on the classes with constant differences along a generator is constant, and the
difference is zero. -/
theorem apply_eq_of_add_apply_sub {c c' : ZMod p} (hc : c' * c = 1) {f : ZMod p → ℚ} {C : ℚ}
    (h : ∀ x, f (x + c) - f x = C) : C = 0 ∧ ∀ x, f x = f 0 := by
  have hC : C = 0 := by
    have e : ∑ x, (f (x + c) - f x) = 0 := by
      rw [sum_sub_distrib, sub_eq_zero]
      exact Equiv.sum_comp (Equiv.addRight c) f
    simp only [h, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero,
      NeZero.ne p, false_or] at e
    exact e
  refine ⟨hC, fun x => ?_⟩
  have hn : ∀ n : ℕ, f ((n : ZMod p) * c) = f 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := h ((n : ZMod p) * c)
      rw [Nat.cast_succ, add_one_mul, ← ih]
      linarith
  have := hn (x * c').val
  rwa [ZMod.natCast_zmod_val, mul_assoc, hc, mul_one] at this

/-- A function on the classes with the same mixed differences along two generators as zero is
constant. -/
theorem apply_eq_of_mixed_difference {c d c' d' : ZMod p} (hc : c' * c = 1) (hd : d' * d = 1)
    {f : ZMod p → ℚ} (h : ∀ x, f (x + c + d) - f (x + c) - f (x + d) + f x = 0) :
    ∀ x, f x = f 0 := by
  obtain ⟨-, h1⟩ := apply_eq_of_add_apply_sub (f := fun x => f (x + d) - f x) (C := 0) hc
    fun x => by linear_combination h x
  exact (apply_eq_of_add_apply_sub (C := f (0 + d) - f 0) hd h1).2

/-- The least square in the class `1 - p - q + 2 x`. -/
def classSquare (l : List ℤ) (x : ZMod p) : ℚ :=
  leastSquare l (1 - num l - den l + 2 * (x.val : ℤ))

variable {l : List ℤ} (hl : ∀ b ∈ l, (2 : ℤ) ≤ b) (hnum : num l = p)

include hnum in
/-- The value at the class of an integer. -/
theorem classSquare_intCast (m : ℤ) :
    classSquare l (m : ZMod p) = leastSquare l (1 - num l - den l + 2 * m) := by
  rw [classSquare, ZMod.val_intCast]
  have := Int.emod_add_mul_ediv m p
  rw [← leastSquare_add_mul l _ (m / p), hnum]
  congr 1
  linear_combination 2 * this

include hl hnum in
/-- The step along the denominator. -/
theorem classSquare_add_den_sub (x : ZMod p) :
    classSquare l (x + (den l : ZMod p)) - classSquare l x = 4 * (2 * (x.val : ℚ) + 1 - p) / p := by
  have hx : (x.val : ℤ) < p := by exact_mod_cast ZMod.val_lt x
  have h := leastSquare_add_two_den hl (N := 1 - num l - den l + 2 * (x.val : ℤ))
    ⟨1 + x.val, by ring⟩ (abs_le.2 ⟨by omega, by omega⟩)
  rw [show x + (den l : ZMod p) = (((x.val : ℤ) + den l : ℤ) : ZMod p) by simp,
    classSquare_intCast hnum, classSquare,
    show 1 - num l - den l + 2 * ((x.val : ℤ) + den l) =
      1 - num l - den l + 2 * (x.val : ℤ) + 2 * den l by ring, h, hnum]
  push_cast
  ring

/-- The representative of the successor of a class. -/
theorem val_add_one (x : ZMod p) :
    ((x + 1).val : ℚ) = x.val + 1 - if x + 1 = 0 then (p : ℚ) else 0 := by
  have hlt := ZMod.val_lt x
  have e : (x + 1).val = (x.val + 1) % p := by
    rw [← ZMod.val_natCast, Nat.cast_succ, ZMod.natCast_zmod_val]
  rcases (show x.val + 1 < p ∨ x.val + 1 = p by omega) with h | h
  · rw [Nat.mod_eq_of_lt h] at e
    rw [if_neg, e]
    · simp
    · intro h0
      rw [h0, ZMod.val_zero] at e
      omega
  · rw [h, Nat.mod_self] at e
    rw [if_pos ((ZMod.val_eq_zero _).1 e), e]
    have h' := congrArg (fun n : ℕ => (n : ℚ)) h
    push_cast at h' ⊢
    linarith

include hl hnum in
/-- **The mixed difference along `1` and the denominator.** -/
theorem classSquare_mixed_difference (x : ZMod p) :
    classSquare l (x + 1 + (den l : ZMod p)) - classSquare l (x + 1) -
        classSquare l (x + (den l : ZMod p)) + classSquare l x =
      8 / p - if x + 1 = 0 then 8 else 0 := by
  have h1 := classSquare_add_den_sub hl hnum (x + 1)
  have h0 := classSquare_add_den_sub hl hnum x
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [val_add_one] at h1
  split_ifs at h1 ⊢ <;> field_simp at h0 h1 ⊢ <;> linarith

include hl hnum in
/-- **The least squares along multiples of the denominator, modulo eight.** -/
theorem exists_classSquare_den_mul (j : ℕ) :
    ∃ k : ℤ, classSquare l ((den l : ZMod p) * (j : ZMod p)) = classSquare l (0 : ZMod p) +
      (4 * j * (1 - (p : ℚ)) + 4 * (den l : ℚ) * j * ((j : ℚ) - 1)) / p + 8 * k := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨k, hk⟩ := ih
    have h := classSquare_add_den_sub hl hnum ((den l : ZMod p) * j)
    have hdvd : (p : ℤ) ∣ (((den l : ZMod p) * j).val : ℤ) - den l * j :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).1 (by simp)
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨k + c, ?_⟩
    have hc' : (((den l : ZMod p) * j).val : ℚ) = (den l : ℚ) * j + p * c := by
      have := congrArg (fun t : ℤ => (t : ℚ)) hc
      push_cast at this ⊢
      linarith
    rw [hc'] at h
    rw [Nat.cast_succ, mul_add_one, eq_add_of_sub_eq h, hk]
    have hp : (p : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne p
    push_cast
    field_simp
    ring

include hl hnum in
/-- **The sum over the classes.** -/
theorem sum_classSquare :
    ∑ x : ZMod p, classSquare l x = (p : ℚ) * l.length + 4 * p * dedekindSum (den l) p := by
  have h := sum_leastSquare hl
  rw [hnum, Int.toNat_natCast] at h
  push_cast at h
  have hd : IsUnit (den l : ZMod p) := by
    obtain ⟨a, b, hab⟩ := isCoprime_num_den l
    refine IsUnit.of_mul_eq_one (b : ZMod p) ?_
    have := congrArg (fun t : ℤ => (t : ZMod p)) hab
    simp only [hnum, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
      zero_add, Int.cast_one] at this
    rw [mul_comm]
    exact this
  rw [← h, ← Equiv.sum_comp (Units.mulLeft hd.unit) (classSquare l)]
  refine sum_nbij' (fun x : ZMod p => x.val) (fun j : ℕ => (j : ZMod p))
    (fun x _ => mem_range.2 (ZMod.val_lt x)) (fun j _ => mem_univ _)
    (fun x _ => ZMod.natCast_zmod_val x)
    (fun j hj => ZMod.val_natCast_of_lt (mem_range.1 hj)) fun x _ => ?_
  simp only [Units.mulLeft_apply, IsUnit.unit_spec]
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ← Int.cast_natCast, ← Int.cast_mul,
    classSquare_intCast hnum, hnum]
  congr 1
  ring

end FarFloer.LensSpace
