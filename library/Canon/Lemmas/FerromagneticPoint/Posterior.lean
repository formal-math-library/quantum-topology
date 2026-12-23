/-
The truth and a sample of its posterior.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The truth and a sample of its posterior

A point `x` of a finite group `G` is chosen uniformly and `d x`, in a finite group `A`, is observed
with an error of law `ω`.  The posterior of `x` given the observation is sampled once more, which
gives a second point `s` of `G`.  Before the observation is known, `x` and `s` play the same part:
this is the symmetry of the Nishimori line.

## Main definitions

* `ComparisonTheorems.RandomBond.pairMean`: the mean of a function of the truth and the sample.
* `ComparisonTheorems.RandomBond.pairProb`: the probability of a relation between the two.

## Main results

* `ComparisonTheorems.RandomBond.pairProb_le_two_mul_sum`: a relation is at most twice as likely as the
  failure of any rule that tells related points apart.
* `ComparisonTheorems.RandomBond.pairMean_eq_sum`: a mean that does not depend on the truth.
-/

open Finset
open scoped Classical

namespace ComparisonTheorems.RandomBond

variable {A G : Type*} [AddCommGroup A] [AddCommGroup G] [Fintype A] [Fintype G]

/-- The mean of `F x s` over the truth `x`, which is uniform in `G`, and a sample `s` of its
posterior, when `d x` is observed with an error of law `ω`: for the observation `t` the errors that
belong to `x` and to `s` are `t + d x` and `t + d s`. -/
noncomputable def pairMean (ω : A → ℝ) (d : G →+ A) (F : G → G → ℝ) : ℝ :=
  (∑ t, (∑ x, ∑ s, ω (t + d x) * ω (t + d s) * F x s) / ∑ x, ω (t + d x)) / Fintype.card G

/-- The probability that the truth `x` and a sample `s` of its posterior are in the relation `r`. -/
noncomputable def pairProb (ω : A → ℝ) (d : G →+ A) (r : G → G → Prop) : ℝ :=
  pairMean ω d fun x s => if r x s then 1 else 0

variable {ω : A → ℝ} {d : G →+ A}

/-- The mean is monotone. -/
theorem pairMean_mono (hω : ∀ a, 0 ≤ ω a) {F F' : G → G → ℝ} (h : ∀ x s, F x s ≤ F' x s) :
    pairMean ω d F ≤ pairMean ω d F' := by
  unfold pairMean
  gcongr with t _ x _ s _
  · exact sum_nonneg fun x _ => hω _
  · exact mul_nonneg (hω _) (hω _)
  · exact h x s

/-- The mean is additive. -/
theorem pairMean_add (F F' : G → G → ℝ) :
    pairMean ω d (fun x s => F x s + F' x s) = pairMean ω d F + pairMean ω d F' := by
  simp only [pairMean, mul_add, sum_add_distrib, add_div]

/-- Probabilities are not negative. -/
theorem pairProb_nonneg (hω : ∀ a, 0 ≤ ω a) (r : G → G → Prop) : 0 ≤ pairProb ω d r :=
  div_nonneg (sum_nonneg fun t _ => div_nonneg (sum_nonneg fun x _ => sum_nonneg fun s _ =>
    mul_nonneg (mul_nonneg (hω _) (hω _)) (by dsimp only; split_ifs <;> norm_num))
      (sum_nonneg fun x _ => hω _)) (Nat.cast_nonneg _)

/-- The mean of a sum. -/
theorem pairMean_sum {ι : Type*} (J : Finset ι) (F : ι → G → G → ℝ) :
    pairMean ω d (fun x s => ∑ j ∈ J, F j x s) = ∑ j ∈ J, pairMean ω d (F j) := by
  induction J using Finset.induction_on with
  | empty => simp [pairMean]
  | insert j J hj ih => simp only [sum_insert hj, pairMean_add, ih]

/-- The union bound for finitely many relations. -/
theorem pairProb_le_sum (hω : ∀ a, 0 ≤ ω a) {ι : Type*} {J : Finset ι} {r : G → G → Prop}
    {R : ι → G → G → Prop} (h : ∀ x s, r x s → ∃ j ∈ J, R j x s) :
    pairProb ω d r ≤ ∑ j ∈ J, pairProb ω d (R j) := by
  simp only [pairProb, ← pairMean_sum]
  refine pairMean_mono hω fun x s => ?_
  have h₀ : ∀ j ∈ J, (0 : ℝ) ≤ if R j x s then 1 else 0 := fun j _ => by positivity
  split_ifs with hr
  · obtain ⟨j, hj, hR⟩ := h x s hr
    exact (if_pos hR).symm.le.trans (single_le_sum h₀ hj)
  · exact sum_nonneg h₀

/-- The mean of a constant. -/
theorem pairMean_const (hω : ∑ a, ω a = 1) (c : ℝ) : pairMean ω d (fun _ _ => c) = c := by
  have h : ∀ t, (∑ x, ∑ s, ω (t + d x) * ω (t + d s) * c) / ∑ x, ω (t + d x) =
      (∑ x, ω (t + d x)) * c := fun t => by
    simp only [← sum_mul, ← mul_sum]
    rcases eq_or_ne (∑ x, ω (t + d x)) 0 with h | h
    · simp [h]
    · field_simp
  rw [pairMean, sum_congr rfl fun t _ => h t, ← sum_mul, sum_comm]
  have h' : ∀ x, ∑ t, ω (t + d x) = 1 := fun x => by
    rw [← hω]
    exact Fintype.sum_equiv (Equiv.addRight (d x)) _ _ fun _ => rfl
  have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [h', sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- **Rules.** If a number `F c ≥ 0` can be read off the wrong bonds `c` such that the numbers of
the truth and of a sample in the relation `r` add up to at least `1`, then `r` has at most twice the
mean of `F` as its probability. -/
theorem pairProb_le_two_mul_sum (hω : ∀ a, 0 ≤ ω a) {r : G → G → Prop} {F : A → ℝ}
    (hF : ∀ a, 0 ≤ F a) (h : ∀ a x s, r x s → 1 ≤ F (a + d x) + F (a + d s)) :
    pairProb ω d r ≤ 2 * ∑ a, ω a * F a := by
  have hG : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have h₁ : ∀ t, (∑ x, ∑ s, ω (t + d x) * ω (t + d s) * if r x s then 1 else 0) /
      ∑ x, ω (t + d x) ≤ 2 * ∑ x, ω (t + d x) * F (t + d x) := fun t => by
    have hF₀ : 0 ≤ 2 * ∑ x, ω (t + d x) * F (t + d x) :=
      mul_nonneg zero_le_two (sum_nonneg fun x _ => mul_nonneg (hω _) (hF _))
    refine div_le_of_le_mul₀ (sum_nonneg fun x _ => hω _) hF₀ ?_
    calc _ ≤ ∑ x, ∑ s, ω (t + d x) * ω (t + d s) * (F (t + d x) + F (t + d s)) := by
          refine sum_le_sum fun x _ => sum_le_sum fun s _ =>
            mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hω _) (hω _))
          split_ifs with h₂
          exacts [h t x s h₂, add_nonneg (hF _) (hF _)]
      _ = _ := by
          simp only [mul_add, sum_add_distrib, two_mul, add_mul, sum_mul_sum]
          rw [add_comm]
          congr 1
          · rw [sum_comm]
            exact sum_congr rfl fun x _ => sum_congr rfl fun s _ => by ring
          · exact sum_congr rfl fun x _ => sum_congr rfl fun s _ => by ring
  rw [pairProb, pairMean, div_le_iff₀ hG]
  refine (sum_le_sum fun t _ => h₁ t).trans_eq ?_
  have h₂ : ∀ x, ∑ t, ω (t + d x) * F (t + d x) = ∑ a, ω a * F a := fun x =>
    Equiv.sum_comp (Equiv.addRight (d x)) fun a => ω a * F a
  rw [← mul_sum, sum_comm, sum_congr rfl fun x _ => h₂ x, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- If `F` does not change when the truth and the sample are shifted together, then the truth can be
taken to be zero: the mean is a sum over the errors. -/
theorem pairMean_eq_sum {F : G → G → ℝ}
    (hF : ∀ x s g, F (x + g) (s + g) = F x s) :
    pairMean ω d F = ∑ z, ω z * ((∑ s, ω (z + d s) * F 0 s) / ∑ s, ω (z + d s)) := by
  have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h : ∀ x, ∑ t, (∑ s, ω (t + d x) * ω (t + d s) * F x s) / ∑ s, ω (t + d s) =
      ∑ z, ω z * ((∑ s, ω (z + d s) * F 0 s) / ∑ s, ω (z + d s)) := fun x => by
    rw [← Equiv.sum_comp (Equiv.subRight (d x))]
    refine sum_congr rfl fun z _ => ?_
    have h₁ : ∀ f : G → ℝ, ∑ s, ω (z - d x + d s) * f s = ∑ s, ω (z + d s) * f (s + x) :=
      fun f => by
        rw [← Equiv.sum_comp (Equiv.addRight x)]
        refine sum_congr rfl fun s _ => ?_
        rw [Equiv.coe_addRight, map_add, add_comm (d s), ← add_assoc, sub_add_cancel]
    have h₂ := h₁ fun _ => 1
    simp only [mul_one] at h₂
    rw [Equiv.subRight_apply, sub_add_cancel, h₂, mul_div_assoc']
    congr 1
    simp only [mul_assoc]
    rw [← mul_sum, h₁]
    refine congrArg _ (sum_congr rfl fun s _ => ?_)
    rw [← hF 0 s x, zero_add]
  rw [pairMean, sum_congr rfl fun t _ => sum_div _ _ _, sum_comm, sum_congr rfl fun x _ => h x,
    sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hG]

/-- The mean does not change when a known error is added to all errors. -/
theorem pairMean_add_right (a : A) (F : G → G → ℝ) :
    pairMean (fun c => ω (c + a)) d F = pairMean ω d F := by
  refine congrArg (· / _) (Fintype.sum_equiv (Equiv.addRight a) _ _ fun t => ?_)
  simp only [Equiv.coe_addRight, add_right_comm _ _ a]

end ComparisonTheorems.RandomBond
