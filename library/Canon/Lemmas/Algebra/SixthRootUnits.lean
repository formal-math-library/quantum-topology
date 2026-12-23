/-
The units of the ring of a primitive sixth root of unity.
-/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Ring.Subring.Units
import Mathlib.Tactic.LinearCombination

/-!
# Units of `ℤ[ζ]` for a primitive sixth root of unity `ζ`

A root `ζ` of `z² - z + 1` has norm one, the squared norms of the elements `a + b ζ` of `ℤ[ζ]`
are integers, so the units of `ℤ[ζ]` have norm one; among them is `ζ - 1`.

## Main results

* `Complex.norm_eq_one_of_unit_closure_sixthRoot`: the units have norm one.
* `Complex.isUnit_sub_one_closure_sixthRoot`: `ζ - 1` is a unit.
* `Complex.zpow_mem_closure_sixthRoot`: the integral powers of `ζ` are in the ring.
-/

namespace Complex

variable {ζ : ℂ}

/-- The squared norms of the elements of `ℤ[ζ]` are integers. -/
theorem exists_int_normSq_eq_of_mem_closure_sixthRoot (hζ : ζ ^ 2 = ζ - 1) {z : ℂ}
    (hz : z ∈ Subring.closure {ζ}) : ∃ n : ℤ, normSq z = n := by
  have hre : ζ.re ^ 2 - ζ.im ^ 2 = ζ.re - 1 := by
    simpa [pow_two] using congrArg re hζ
  have him : 2 * ζ.re * ζ.im = ζ.im := by
    have h := congrArg im hζ
    simp [pow_two] at h
    linarith
  have him0 : ζ.im ≠ 0 := fun h0 => by
    rw [h0] at hre
    nlinarith [sq_nonneg (ζ.re - 1 / 2)]
  have hr : ζ.re = 1 / 2 := by
    have h : (2 * ζ.re - 1) * ζ.im = 0 := by linarith
    have := (mul_eq_zero.1 h).resolve_right him0
    linarith
  have hi : ζ.im ^ 2 = 3 / 4 := by rw [hr] at hre; linarith
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℤ, z = a + b * ζ := by
    induction hz using Subring.closure_induction with
    | mem x hx => exact ⟨0, 1, by rw [Set.mem_singleton_iff.1 hx]; simp⟩
    | zero => exact ⟨0, 0, by simp⟩
    | one => exact ⟨1, 0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, b, rfl⟩ := hx
      obtain ⟨c, d, rfl⟩ := hy
      exact ⟨a + c, b + d, by push_cast; ring⟩
    | neg x _ hx =>
      obtain ⟨a, b, rfl⟩ := hx
      exact ⟨-a, -b, by push_cast; ring⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, b, rfl⟩ := hx
      obtain ⟨c, d, rfl⟩ := hy
      exact ⟨a * c - b * d, a * d + b * c + b * d, by
        push_cast
        linear_combination (b : ℂ) * (d : ℂ) * hζ⟩
  refine ⟨a ^ 2 + a * b + b ^ 2, ?_⟩
  simp only [normSq_apply, add_re, add_im, mul_re, mul_im, intCast_re, intCast_im, hr]
  push_cast
  linear_combination (b : ℝ) ^ 2 * hi

/-- The units of `ℤ[ζ]` have norm one. -/
theorem norm_eq_one_of_unit_closure_sixthRoot (hζ : ζ ^ 2 = ζ - 1)
    (u : (Subring.closure {ζ})ˣ) : ‖((u : Subring.closure {ζ}) : ℂ)‖ = 1 := by
  obtain ⟨m, hm⟩ := exists_int_normSq_eq_of_mem_closure_sixthRoot hζ
    (u : Subring.closure {ζ}).2
  obtain ⟨n, hn⟩ := exists_int_normSq_eq_of_mem_closure_sixthRoot hζ
    (↑u⁻¹ : Subring.closure {ζ}).2
  have h1 : ((u : Subring.closure {ζ}) : ℂ) * ((↑u⁻¹ : Subring.closure {ζ}) : ℂ) = 1 :=
    congrArg Subtype.val u.mul_inv
  have h2 : (m : ℝ) * n = 1 := by rw [← hm, ← hn, ← normSq_mul, h1, map_one]
  have hm0 : 0 ≤ m := Int.cast_nonneg_iff.1 (hm ▸ normSq_nonneg _)
  have hm1 : m = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (Int.cast_injective (α := ℝ)
      (show ((m * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) by push_cast; exact h2)) with h | h
    · exact h
    · omega
  rw [norm_def, hm, hm1, Int.cast_one, Real.sqrt_one]

/-- In `ℤ[ζ]` the element `ζ - 1` is a unit, of inverse `-ζ`. -/
theorem isUnit_sub_one_closure_sixthRoot (hζ : ζ ^ 2 = ζ - 1) (h : ζ ∈ Subring.closure {ζ}) :
    IsUnit ((⟨ζ, h⟩ : Subring.closure {ζ}) - 1) :=
  IsUnit.of_mul_eq_one (-⟨ζ, h⟩) (Subtype.ext (by
    show (ζ - 1) * -ζ = 1
    linear_combination -hζ))

/-- The integral powers of `ζ` lie in `ℤ[ζ]`. -/
theorem zpow_mem_closure_sixthRoot (hζ : ζ ^ 2 = ζ - 1) (k : ℤ) :
    ζ ^ k ∈ Subring.closure {ζ} := by
  have h : ζ ∈ Subring.closure {ζ} := Subring.subset_closure (Set.mem_singleton ζ)
  have hinv : ζ⁻¹ = 1 - ζ := inv_eq_of_mul_eq_one_right (by linear_combination -hζ)
  cases k with
  | ofNat n => simpa using pow_mem h n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, hinv]
    exact pow_mem (sub_mem (one_mem _) h) _

end Complex
