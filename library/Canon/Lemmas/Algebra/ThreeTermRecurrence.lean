/-
Three-term recurrences whose characteristic roots have the same power.
-/
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Three-term recurrences with two roots of the same power

Let `y` be a doubly infinite sequence in a module which satisfies the recurrence
`y (j + 1) + s₁ s₂ y (j - 1) = (s₁ + s₂) y j`, whose characteristic polynomial has the roots
`s₁` and `s₂`.  When `s₂ - s₁` acts injectively, every term is determined by `y 0` and `y 1`;
when moreover `s₁ ^ n = s₂ ^ n`, the term `y n` is `s₁ ^ n • y 0` whatever `y 1` is.

## Main results

* `Canon.ThreeTerm.sub_smul_eq`: the solution formula
  `(s₂ - s₁) y n = s₂ ^ n (y 1 - s₁ y 0) - s₁ ^ n (y 1 - s₂ y 0)`.
* `Canon.ThreeTerm.eq_pow_smul`: `y n = s₁ ^ n • y 0` when `s₁ ^ n = s₂ ^ n`.
* `Canon.ThreeTerm.neg_eq_inv_pow_smul`: for units, `y (-n) = s₁⁻¹ ^ n • y 0` as well.
* `Canon.ThreeTerm.twist_eq`: the recurrence `a ^ n y (k + 1) + b ^ n y (k - 1) =
  -(a² + b²) y k` with `a b = 1` and `a ^ (4 n) = 1` gives
  `y n = (-1) ^ n b ^ (n² + 2 n) y 0`.
-/

namespace Canon.ThreeTerm

variable {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]

/-- For a sequence with `y (j + 1) + s₁ s₂ y (j - 1) = (s₁ + s₂) y j`, the differences
`y (j + 1) - s₂ y j` form a geometric sequence of ratio `s₁`. -/
theorem succ_sub_smul (y : ℤ → N) (s₁ s₂ : R)
    (h : ∀ j : ℤ, y (j + 1) + (s₁ * s₂) • y (j - 1) = (s₁ + s₂) • y j) (n : ℕ) :
    y (n + 1) - s₂ • y n = s₁ ^ n • (y 1 - s₂ • y 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h' := h (n + 1)
    rw [add_sub_cancel_right] at h'
    have e : y ((n : ℤ) + 1 + 1) = (s₁ + s₂) • y ((n : ℤ) + 1) - (s₁ * s₂) • y (n : ℤ) :=
      eq_sub_of_add_eq h'
    have e2 : y ((n : ℤ) + 1 + 1) - s₂ • y ((n : ℤ) + 1) =
        s₁ • (y ((n : ℤ) + 1) - s₂ • y (n : ℤ)) := by
      rw [e, add_smul, smul_sub, mul_smul]
      abel
    push_cast
    rw [e2, ih, pow_succ', mul_smul]

/-- The solution formula for the recurrence `y (j + 1) + s₁ s₂ y (j - 1) = (s₁ + s₂) y j`:
`(s₂ - s₁) y n = s₂ ^ n (y 1 - s₁ y 0) - s₁ ^ n (y 1 - s₂ y 0)`. -/
theorem sub_smul_eq (y : ℤ → N) (s₁ s₂ : R)
    (h : ∀ j : ℤ, y (j + 1) + (s₁ * s₂) • y (j - 1) = (s₁ + s₂) • y j) (n : ℕ) :
    (s₂ - s₁) • y n = s₂ ^ n • (y 1 - s₁ • y 0) - s₁ ^ n • (y 1 - s₂ • y 0) := by
  have h1 := succ_sub_smul y s₁ s₂ h n
  have h2 := succ_sub_smul y s₂ s₁ (fun j => by rw [mul_comm s₂ s₁, add_comm s₂ s₁]; exact h j) n
  rw [← h1, ← h2, sub_smul]
  abel

/-- If the two roots `s₁`, `s₂` of the characteristic polynomial of the recurrence
`y (j + 1) + s₁ s₂ y (j - 1) = (s₁ + s₂) y j` have the same `n`-th power and their difference
acts injectively, then `y n = s₁ ^ n • y 0`. -/
theorem eq_pow_smul (y : ℤ → N) (s₁ s₂ : R)
    (h : ∀ j : ℤ, y (j + 1) + (s₁ * s₂) • y (j - 1) = (s₁ + s₂) • y j)
    (hreg : ∀ x : N, (s₂ - s₁) • x = 0 → x = 0) {n : ℕ} (hn : s₁ ^ n = s₂ ^ n) :
    y n = s₁ ^ n • y 0 := by
  have h1 := sub_smul_eq y s₁ s₂ h n
  rw [← hn] at h1
  refine sub_eq_zero.1 (hreg _ ?_)
  rw [smul_sub, h1, smul_sub, smul_sub, smul_smul, smul_smul, sub_smul, smul_smul, smul_smul]
  rw [mul_comm s₂ (s₁ ^ n), mul_comm s₁ (s₁ ^ n)]
  abel

/-- The same conclusion in the other direction: for units `s₁`, `s₂` with the same `n`-th power
whose difference acts injectively, `y (-n) = s₁⁻¹ ^ n • y 0`. -/
theorem neg_eq_inv_pow_smul (y : ℤ → N) (s₁ s₂ : Rˣ)
    (h : ∀ j : ℤ, y (j + 1) + ((s₁ : R) * s₂) • y (j - 1) = ((s₁ : R) + s₂) • y j)
    (hreg : ∀ x : N, ((s₂ : R) - s₁) • x = 0 → x = 0) {n : ℕ} (hn : s₁ ^ n = s₂ ^ n) :
    y (-(n : ℤ)) = ((s₁⁻¹ : Rˣ) : R) ^ n • y 0 := by
  set t₁ : R := ((s₁⁻¹ : Rˣ) : R) with ht₁
  set t₂ : R := ((s₂⁻¹ : Rˣ) : R) with ht₂
  have i₁ : t₁ * (s₁ : R) = 1 := Units.inv_mul s₁
  have i₂ : t₂ * (s₂ : R) = 1 := Units.inv_mul s₂
  have hrec : ∀ j : ℤ, y (-(j + 1)) + (t₁ * t₂) • y (-(j - 1)) = (t₁ + t₂) • y (-j) := by
    intro j
    have h' := h (-j)
    have e1 : -j + 1 = -(j - 1) := by ring
    have e2 : -j - 1 = -(j + 1) := by ring
    rw [e1, e2] at h'
    have h'' := congrArg (fun x => (t₁ * t₂) • x) h'
    simp only [smul_add, smul_smul] at h''
    have c1 : t₁ * t₂ * ((s₁ : R) * s₂) = 1 := by
      linear_combination (t₂ * (s₂ : R)) * i₁ + i₂
    have c2 : t₁ * t₂ * ((s₁ : R) + s₂) = t₁ + t₂ := by
      linear_combination t₂ * i₁ + t₁ * i₂
    rw [c1, c2, one_smul] at h''
    rw [← h'']
    abel
  have hreg' : ∀ x : N, (t₂ - t₁) • x = 0 → x = 0 := by
    intro x hx
    refine hreg x ?_
    have hx' := congrArg (fun z => (-((s₁ : R) * s₂)) • z) hx
    simp only [smul_smul, smul_zero] at hx'
    have c : -((s₁ : R) * s₂) * (t₂ - t₁) = (s₂ : R) - s₁ := by
      linear_combination (-(s₁ : R)) * i₂ + (s₂ : R) * i₁
    rwa [c] at hx'
  have hpow : t₁ ^ n = t₂ ^ n := by
    rw [ht₁, ht₂, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow, inv_pow, hn]
  have key := eq_pow_smul (fun j => y (-j)) t₁ t₂ hrec hreg' hpow
  simpa using key

/-- **The recurrence of the twist.**  Let `a b = 1` and let `y` satisfy
`a ^ n y (k + 1) + b ^ n y (k - 1) = -(a² + b²) y k` for all integers `k`.  The roots of the
characteristic polynomial are `-b ^ (n + 2)` and `-b ^ n a²`; when `a ^ (4 n) = 1` they have the
same `n`-th power, so that `y n = (-1) ^ n b ^ (n² + 2 n) y 0` as soon as `a⁴ - 1` acts
injectively. -/
theorem twist_eq (a b : R) (hab : a * b = 1) (y : ℤ → N) (n : ℕ)
    (h : ∀ k : ℤ, a ^ n • y (k + 1) + b ^ n • y (k - 1) = (-(a ^ 2 + b ^ 2)) • y k)
    (hn : a ^ (4 * n) = 1) (hreg : ∀ x : N, (a ^ 4 - 1) • x = 0 → x = 0) :
    y n = ((-1) ^ n * b ^ (n ^ 2 + 2 * n)) • y 0 := by
  have habn : a ^ n * b ^ n = 1 := by rw [← mul_pow, hab, one_pow]
  have hab2 : a ^ 2 * b ^ 2 = 1 := by rw [← mul_pow, hab, one_pow]
  have hrec : ∀ k : ℤ, y (k + 1) + ((-b ^ (n + 2)) * (-(b ^ n * a ^ 2))) • y (k - 1) =
      ((-b ^ (n + 2)) + (-(b ^ n * a ^ 2))) • y k := by
    intro k
    have h' := congrArg (fun x => b ^ n • x) (h k)
    simp only [smul_add, smul_smul] at h'
    have c1 : b ^ n * a ^ n = 1 := by rw [mul_comm]; exact habn
    have c2 : (-b ^ (n + 2)) * (-(b ^ n * a ^ 2)) = b ^ n * b ^ n := by
      rw [pow_add]
      linear_combination (b ^ n * b ^ n) * hab2
    have c3 : (-b ^ (n + 2)) + (-(b ^ n * a ^ 2)) = b ^ n * (-(a ^ 2 + b ^ 2)) := by
      rw [pow_add]
      ring
    rw [c1, one_smul] at h'
    rw [c2, c3]
    exact h'
  have hreg' : ∀ x : N, ((-(b ^ n * a ^ 2)) - (-b ^ (n + 2))) • x = 0 → x = 0 := by
    intro x hx
    refine hreg x ?_
    have hx' := congrArg (fun z => (-(a ^ n * a ^ 2)) • z) hx
    simp only [smul_smul, smul_zero] at hx'
    have c : -(a ^ n * a ^ 2) * ((-(b ^ n * a ^ 2)) - (-b ^ (n + 2))) = a ^ 4 - 1 := by
      rw [pow_add]
      linear_combination (a ^ 4 - a ^ 2 * b ^ 2) * habn - hab2
    rwa [c] at hx'
  have hpow : (-b ^ (n + 2)) ^ n = (-(b ^ n * a ^ 2)) ^ n := by
    have hb4 : b ^ (2 * n) = a ^ (2 * n) := by
      have e1 : a ^ (2 * n) * b ^ (2 * n) = 1 := by rw [← mul_pow, hab, one_pow]
      have e2 : a ^ (4 * n) = a ^ (2 * n) * a ^ (2 * n) := by rw [← pow_add]; congr 1; ring
      calc b ^ (2 * n) = a ^ (4 * n) * b ^ (2 * n) := by rw [hn, one_mul]
        _ = a ^ (2 * n) * (a ^ (2 * n) * b ^ (2 * n)) := by rw [e2]; ring
        _ = a ^ (2 * n) := by rw [e1, mul_one]
    have e3 : (-b ^ (n + 2)) ^ n = (-1) ^ n * (b ^ (n * n) * b ^ (2 * n)) := by
      rw [neg_pow, ← pow_mul, ← pow_add]
      congr 2
      ring
    have e4 : (-(b ^ n * a ^ 2)) ^ n = (-1) ^ n * (b ^ (n * n) * a ^ (2 * n)) := by
      rw [neg_pow, mul_pow, ← pow_mul, ← pow_mul]
    rw [e3, e4, hb4]
  have key := eq_pow_smul y (-b ^ (n + 2)) (-(b ^ n * a ^ 2)) hrec hreg' hpow
  rw [key]
  congr 1
  rw [neg_pow, ← pow_mul]
  congr 2
  ring

end Canon.ThreeTerm
