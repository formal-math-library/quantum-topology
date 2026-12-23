import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Archimedean
import Mathlib.Tactic.LinearCombination

/-!
# Extension of scalar cocycles from subgroups of the integers

A normalised non-vanishing two-cocycle on a subgroup of the integers with values in a field is
the coboundary of a function, so it is the restriction of such a cocycle on all the integers.

## Main results

* `Canon.exists_scalar_extension`
-/

open Finset

namespace Canon

variable {K : Type*} [Field K]

/-- A normalised non-vanishing cocycle on the integers is a coboundary. -/
theorem exists_coboundary {e : ℤ → ℤ → K} (hne : ∀ a b, e a b ≠ 0)
    (he : ∀ a b d, e a b * e (a + b) d = e b d * e a (b + d))
    (h₁ : ∀ a, e a 0 = 1) (h₂ : ∀ b, e 0 b = 1) :
    ∃ f : ℤ → K, f 0 = 1 ∧ (∀ a, f a ≠ 0) ∧ ∀ a b, e a b * f (a + b) = f a * f b := by
  let f : ℤ → K
    | (n : ℕ) => ∏ i ∈ range n, (e i 1)⁻¹
    | Int.negSucc n => ∏ i ∈ range (n + 1), e (Int.negSucc i) 1
  have fp : ∀ n : ℕ, f n = ∏ i ∈ range n, (e i 1)⁻¹ := fun _ => rfl
  have fn : ∀ n : ℕ, f (Int.negSucc n) = ∏ i ∈ range (n + 1), e (Int.negSucc i) 1 := fun _ => rfl
  have f0 : f 0 = 1 := rfl
  have hf : ∀ a, f a ≠ 0
    | (n : ℕ) => prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hne _ _)
    | Int.negSucc n => prod_ne_zero_iff.2 fun i _ => hne _ _
  have hstep : ∀ a, e a 1 * f (a + 1) = f a := by
    rintro (n | n)
    · change e n 1 * f ((n + 1 : ℕ) : ℤ) = f n
      rw [fp, fp, prod_range_succ, mul_left_comm, mul_inv_cancel₀ (hne _ _), mul_one]
    · rcases n with _ | n
      · rw [show Int.negSucc 0 + 1 = ((0 : ℕ) : ℤ) from rfl, fp, fn]
        simp
      · rw [show Int.negSucc (n + 1) + 1 = Int.negSucc n by omega, fn, fn,
          prod_range_succ _ (n + 1), mul_comm]
  have f1 : f 1 = 1 := by simpa [h₂, f0] using hstep 0
  refine ⟨f, f0, hf, fun a b => ?_⟩
  have key : ∀ b, e a (b + 1) * f (a + (b + 1)) = f a * f (b + 1) ↔
      e a b * f (a + b) = f a * f b := fun b => by
    rw [← mul_right_inj' (hne b 1), ← mul_assoc, ← he a b 1, mul_assoc, ← add_assoc, hstep,
      mul_left_comm (e b 1), hstep]
  induction b with
  | zero => simp [h₁, f0]
  | succ b ih => exact (key b).2 ih
  | pred b ih => exact (key (-(b : ℤ) - 1)).1 (by simpa using ih)

/-- A normalised non-vanishing cocycle on a subgroup of the integers extends to all integers. -/
theorem exists_scalar_extension (L : AddSubgroup ℤ) {c : ℤ → ℤ → K} {u : K} (hu : u ≠ 0)
    (hne : ∀ k ∈ L, ∀ l ∈ L, c k l ≠ 0)
    (hc : ∀ k ∈ L, ∀ l ∈ L, ∀ m ∈ L, c k l * c (k + l) m = c l m * c k (l + m))
    (h₁ : ∀ k ∈ L, c k 0 = u) (h₂ : ∀ l ∈ L, c 0 l = u) :
    ∃ c' : ℤ → ℤ → K, (∀ k l, c' k l ≠ 0) ∧
      (∀ k l m, c' k l * c' (k + l) m = c' l m * c' k (l + m)) ∧
      (∀ k, c' k 0 = u) ∧ (∀ l, c' 0 l = u) ∧ ∀ k ∈ L, ∀ l ∈ L, c' k l = c k l := by
  classical
  obtain ⟨d, rfl⟩ := Int.subgroup_cyclic L
  have hL : ∀ k, k ∈ AddSubgroup.closure {d} ↔ d ∣ k := fun k => by
    rw [AddSubgroup.mem_closure_singleton]
    exact ⟨fun ⟨n, hn⟩ => ⟨n, by rw [← hn, smul_eq_mul, mul_comm]⟩,
      fun ⟨n, hn⟩ => ⟨n, by rw [hn, smul_eq_mul, mul_comm]⟩⟩
  simp only [hL] at hne hc h₁ h₂ ⊢
  let e : ℤ → ℤ → K := fun a b => c (a * d) (b * d) / u
  obtain ⟨f, f0, hf, hfe⟩ := exists_coboundary (e := e)
    (fun a b => div_ne_zero (hne _ (dvd_mul_left _ _) _ (dvd_mul_left _ _)) hu)
    (fun a b k => by
      have h := hc _ (dvd_mul_left d a) _ (dvd_mul_left d b) _ (dvd_mul_left d k)
      simp only [e, add_mul]
      field_simp
      linear_combination h)
    (fun a => by simp [e, h₁ _ (dvd_mul_left d a), hu])
    (fun b => by simp [e, h₂ _ (dvd_mul_left d b), hu])
  let g : ℤ → K := fun k => if d ∣ k then f (k / d) else 1
  have hg : ∀ k, g k ≠ 0 := fun k => by
    simp only [g]
    split_ifs
    exacts [hf _, one_ne_zero]
  have g0 : g 0 = 1 := by simp [g, f0]
  refine ⟨fun k l => u * g k * g l / g (k + l), fun k l => div_ne_zero
    (mul_ne_zero (mul_ne_zero hu (hg _)) (hg _)) (hg _), fun k l m => ?_, fun k => ?_,
    fun l => ?_, fun k hk l hl => ?_⟩
  · have := hg (k + l)
    have := hg (l + m)
    have := hg (k + l + m)
    simp only [← add_assoc k l m]
    field_simp
  · simp [g0, hg k]
  · simp [g0, hg l]
  · have h := hfe (k / d) (l / d)
    simp only [g, if_pos hk, if_pos hl, if_pos (dvd_add hk hl), Int.add_ediv_of_dvd_left hk]
    simp only [e, Int.ediv_mul_cancel hk, Int.ediv_mul_cancel hl] at h
    rw [div_eq_iff (hf _)]
    rw [div_mul_eq_mul_div, div_eq_iff hu] at h
    linear_combination -h

end Canon
