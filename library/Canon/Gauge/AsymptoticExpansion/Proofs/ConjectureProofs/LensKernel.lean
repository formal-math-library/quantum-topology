/-
The kernel of the lens space with continuants 25 and 2.
-/
import Canon.Gauge.AsymptoticExpansion.Proofs.ConjectureProofs.LevelPower
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The kernel of the pair `(25, 2)` has no term at the phase `1`

At `r = k + 2` the kernel `levelKernel 25 2 r 1` is a sum over `x` modulo `25` of
`ξ_x ^ k φ_x (1 / r)` with `ξ_x = exp (-4 π i x² / 25)`.  The terms with `5 ∣ x`, exactly those
with `ξ_x = 1`, cancel for every `k`.

## Main results

* `ConjectureProofs.AsymptoticExpansion.levelKernel_lens`
-/

noncomputable section

open Finset Canon WRT
open scoped Real

namespace ConjectureProofs.AsymptoticExpansion

/-- The phase of the class `x` of the lens space. -/
def lensPhase (x : ℕ) : ℂ := expPiI (-(4 * (x : ℚ) ^ 2) / 25)

/-- The amplitude at the class `x`, as a function of the inverse of the level. -/
def lensAmplitude (x : ℕ) (z : ℂ) : ℂ :=
  expPiI (-(8 * (x : ℚ) ^ 2 + 2 * x) / 25) -
    expPiI (-(8 * (x : ℚ) ^ 2 + 6 * x) / 25) * Complex.exp (-(2 * π * Complex.I / 25) * z)

theorem norm_lensPhase (x : ℕ) : ‖lensPhase x‖ = 1 := by
  rw [lensPhase, expPiI_apply, Complex.norm_exp]
  simp [sq]

theorem analyticAt_lensAmplitude (x : ℕ) : AnalyticAt ℂ (lensAmplitude x) 0 := by
  unfold lensAmplitude
  fun_prop

theorem lensPhase_eq_one_iff {x : ℕ} (hx : x < 25) : lensPhase x = 1 ↔ 5 ∣ x := by
  rw [lensPhase, expPiI_apply, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have h : (((-(4 * (x : ℤ) ^ 2)) : ℤ) : ℂ) = ((50 * n : ℤ) : ℂ) := by
      refine mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_
      push_cast at hn ⊢
      linear_combination 50 * hn
    have h' : -(4 * (x : ℤ) ^ 2) = 50 * n := Int.cast_injective h
    interval_cases x <;> omega
  · rintro ⟨m, rfl⟩
    exact ⟨-2 * (m : ℤ) ^ 2, by push_cast; ring⟩

theorem levelKernel_lens_term (k x : ℕ) :
    expPiI (-((((2 : ℤ)) : ℚ) * ((((1 : ℤ) + 2 * (k + 2 : ℕ) * x : ℤ)) : ℚ) ^ 2) /
        (2 * (25 : ℕ) * (k + 2 : ℕ))) *
      (expPiI (((((1 : ℤ) + 2 * (k + 2 : ℕ) * x : ℤ)) : ℚ) / ((25 : ℕ) * (k + 2 : ℕ))) -
        expPiI (-((((1 : ℤ) + 2 * (k + 2 : ℕ) * x : ℤ)) : ℚ) / ((25 : ℕ) * (k + 2 : ℕ)))) =
      lensPhase x ^ k * lensAmplitude x (invLevel k) := by
  have he : Complex.exp (-(2 * π * Complex.I / 25) * invLevel k) =
      expPiI (-2 / (25 * (k + 2 : ℕ))) := by
    rw [invLevel, expPiI_apply]
    congr 1
    push_cast
    field_simp
  rw [lensAmplitude, he, lensPhase, ← AddChar.map_nsmul_eq_pow]
  simp only [nsmul_eq_mul]
  rw [← AddChar.map_add_eq_mul, mul_sub, mul_sub, ← AddChar.map_add_eq_mul,
    ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  have hr : ((k : ℚ) + 2) ≠ 0 := by positivity
  congr 2 <;> (push_cast; field_simp; ring)

/-- The classes off the phase `1`. -/
def lensClasses : Finset ℕ := (range 25).filter fun x => ¬ 5 ∣ x

theorem sum_fifth_roots (a : ℤ) (ha : ¬ (5 : ℤ) ∣ a) :
    ∑ m ∈ range 5, expPiI (2 * (a : ℚ) * m / 5) = 0 := by
  have hpow : ∀ m : ℕ, expPiI (2 * (a : ℚ) * m / 5) = expPiI (2 * (a : ℚ) / 5) ^ m := fun m => by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    ring_nf
  simp only [hpow]
  have h5 : expPiI (2 * (a : ℚ) / 5) ^ 5 = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, expPiI_apply, Complex.exp_eq_one_iff]
    exact ⟨a, by push_cast; ring⟩
  have h1 : expPiI (2 * (a : ℚ) / 5) ≠ 1 := by
    rw [Ne, expPiI_apply, Complex.exp_eq_one_iff]
    rintro ⟨n, hn⟩
    have h : (a : ℂ) = ((5 * n : ℤ) : ℂ) := by
      refine mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_
      push_cast at hn ⊢
      linear_combination 5 * hn
    exact ha ⟨n, Int.cast_injective h⟩
  rw [geom_sum_eq h1, h5, sub_self, zero_div]

/-- **The kernel of `(25, 2)`**: only the phases different from `1` remain. -/
theorem levelKernel_lens (k : ℕ) :
    levelKernel 25 2 (k + 2) 1 =
      ∑ x ∈ lensClasses, lensPhase x ^ k * lensAmplitude x (invLevel k) := by
  have h : levelKernel 25 2 (k + 2) 1 =
      ∑ x ∈ range 25, lensPhase x ^ k * lensAmplitude x (invLevel k) :=
    sum_congr rfl fun x _ => levelKernel_lens_term k x
  rw [h, ← sum_filter_add_sum_filter_not (range 25) (fun x => 5 ∣ x), lensClasses]
  convert zero_add _
  have himg : (range 25).filter (fun x => 5 ∣ x) = (range 5).image fun m => 5 * m := by decide
  have hone : ∀ m ∈ range 5, lensPhase (5 * m) ^ k * lensAmplitude (5 * m) (invLevel k) =
      expPiI (2 * ((-1 : ℤ) : ℚ) * m / 5) -
        expPiI (2 * ((-3 : ℤ) : ℚ) * m / 5) *
          Complex.exp (-(2 * π * Complex.I / 25) * invLevel k) := fun m hm => by
    rw [(lensPhase_eq_one_iff (by have := mem_range.1 hm; omega)).2 ⟨m, rfl⟩, one_pow, one_mul,
      lensAmplitude]
    have e : ∀ b : ℤ, expPiI (-(8 * ((5 * m : ℕ) : ℚ) ^ 2 + (2 * b : ℚ) * (5 * m : ℕ)) / 25) =
        expPiI (2 * ((-b : ℤ) : ℚ) * m / 5) := fun b =>
      expPiI_eq_of_sub (-4 * (m : ℤ) ^ 2) (by push_cast; ring)
    rw [← e 1, ← e 3]
    norm_num
  rw [himg, sum_image (fun a _ b _ hab => by simpa using hab), sum_congr rfl hone,
    sum_sub_distrib, ← sum_mul, sum_fifth_roots _ (by norm_num), sum_fifth_roots _ (by norm_num),
    zero_mul, sub_zero]

end ConjectureProofs.AsymptoticExpansion

end
