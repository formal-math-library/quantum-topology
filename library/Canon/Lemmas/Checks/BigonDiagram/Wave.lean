/-
A periodic zigzag function.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# The wave

The wave is the periodic piecewise linear function with the slopes `1` and `-1` and the zeros
`n / 2`. On a torus the image of its graph crosses that of the horizontal axis in two points.

## Main definitions

* `Checks.BigonDiagram.wave`: the wave.
* `Checks.BigonDiagram.sign`: the signs of the slopes at the zeros.
-/

noncomputable section

namespace Checks.BigonDiagram

/-- An integer between minus one and one is zero. -/
theorem int_eq_zero {l : ℤ} (h₁ : (-1 : ℝ) < l) (h₂ : (l : ℝ) < 1) : l = 0 := by
  have h₃ : -1 < l := by exact_mod_cast h₁
  have h₄ : l < 1 := by exact_mod_cast h₂
  omega

/-- The periodic piecewise linear function with the slopes `1` and `-1` and the zeros `n / 2`. -/
def wave (x : ℝ) : ℝ := 1 / 4 - ‖((x - 1 / 4 : ℝ) : UnitAddCircle)‖

/-- The wave is continuous. -/
theorem continuous_wave : Continuous wave := by
  unfold wave
  fun_prop

/-- The wave has period one. -/
theorem wave_add_intCast (x : ℝ) (n : ℤ) : wave (x + n) = wave x := by
  have h : ((n : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff 1).2 ⟨n, by simp⟩
  rw [wave, wave, add_sub_right_comm, AddCircle.coe_add, h, add_zero]

/-- The values of the wave in the window of a period. -/
theorem wave_eq {x : ℝ} (h : |x - 1 / 4| ≤ 1 / 2) : wave x = 1 / 4 - |x - 1 / 4| := by
  rw [wave, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by simpa using h)]

/-- The values of the wave around a zero. -/
theorem wave_of_abs_le {x : ℝ} (h : |x| ≤ 1 / 4) : wave x = x := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  rw [wave_eq (abs_le.2 ⟨by linarith, by linarith⟩), abs_of_nonpos (by linarith)]
  ring

/-- The values of the wave between two zeros. -/
theorem wave_of_mem {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1 / 2) : wave x = min x (1 / 2 - x) := by
  rw [wave_eq (abs_le.2 ⟨by linarith, by linarith⟩)]
  rcases le_total x (1 / 4) with h | h
  · rw [abs_of_nonpos (by linarith), min_eq_left (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith), min_eq_right (by linarith)]
    ring

/-- The wave changes its sign after half a period. -/
theorem wave_add_half (x : ℝ) : wave (x + 1 / 2) = -wave x := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, |x - n - 1 / 4| ≤ 1 / 2 :=
    ⟨round (x - 1 / 4), by rw [sub_right_comm]; exact abs_sub_round _⟩
  have h0 := wave_add_intCast (x - n) n
  rw [sub_add_cancel] at h0
  obtain ⟨h₁, h₂⟩ := abs_le.1 hn
  rcases le_total (x - n) (1 / 4) with h | h
  · have h1 := wave_add_intCast (x - n + 1 / 2) n
    rw [show x - n + 1 / 2 + n = x + 1 / 2 by ring] at h1
    rw [h0, h1, wave_eq hn, wave_eq (abs_le.2 ⟨by linarith, by linarith⟩),
      abs_of_nonpos (by linarith : x - n - 1 / 4 ≤ 0), abs_of_nonneg (by linarith)]
    ring
  · have h1 := wave_add_intCast (x - n - 1 / 2) (n + 1)
    rw [show x - n - 1 / 2 + (n + 1 : ℤ) = x + 1 / 2 by push_cast; ring] at h1
    rw [h0, h1, wave_eq hn, wave_eq (abs_le.2 ⟨by linarith, by linarith⟩),
      abs_of_nonneg (by linarith : 0 ≤ x - n - 1 / 4), abs_of_nonpos (by linarith)]
    ring

/-- The wave is bounded by a quarter. -/
theorem abs_wave_le (x : ℝ) : |wave x| ≤ 1 / 4 := by
  rw [wave, UnitAddCircle.norm_eq, abs_le]
  constructor <;> linarith [abs_sub_round (x - 1 / 4), abs_nonneg (x - 1 / 4 - round (x - 1 / 4))]

/-- The wave is positive only after an even zero. -/
theorem exists_of_wave_pos {x : ℝ} (h : 0 < wave x) : ∃ n : ℤ, 0 < x - n ∧ x - n < 1 / 2 := by
  refine ⟨round (x - 1 / 4), ?_⟩
  rw [wave, UnitAddCircle.norm_eq, sub_pos, abs_lt] at h
  constructor <;> linarith [h.1, h.2]

/-- The sign of the slope of the wave at a crossing. -/
def sign (p : Fin 2) : ℝ := if p = 0 then 1 else -1

/-- The values of the wave on the two sides of a crossing. -/
theorem wave_side {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (p : Fin 2) {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1 / 2) :
    wave (p / 2 + ε * x) = sign p * ε * min x (1 / 2 - x) := by
  have h : wave (ε * x) = ε * min x (1 / 2 - x) := by
    rcases hε with rfl | rfl
    · rw [one_mul, one_mul, wave_of_mem h₀ h₁]
    · have h := wave_add_half (-1 * x)
      rw [wave_of_mem (by linarith) (by linarith), min_comm,
        show 1 / 2 - (-1 * x + 1 / 2) = x by ring, show -1 * x + 1 / 2 = 1 / 2 - x by ring] at h
      linarith
  fin_cases p
  · simpa [sign] using h
  · have h' := wave_add_half (ε * x)
    rw [h] at h'
    simpa [sign, add_comm] using h'

/-- The zeros of the wave are the half integers. -/
theorem exists_of_wave_eq_zero {x : ℝ} (h : wave x = 0) : ∃ (p : Fin 2) (n : ℤ), x = p / 2 + n := by
  rw [wave, UnitAddCircle.norm_eq, sub_eq_zero, eq_comm, abs_eq (by norm_num)] at h
  rcases h with h | h
  · exact ⟨1, round (x - 1 / 4), by simp; linarith⟩
  · exact ⟨0, round (x - 1 / 4), by simp; linarith⟩

/-- The sign is a unit. -/
theorem sign_eq (p : Fin 2) : sign p = 1 ∨ sign p = -1 := by
  rw [sign]
  split_ifs <;> simp

/-- The values of the wave near a crossing. -/
theorem wave_crossing (p : Fin 2) {x : ℝ} (hx : |x| ≤ 1 / 4) : wave (p / 2 + x) = sign p * x := by
  fin_cases p
  · simpa [sign] using wave_of_abs_le hx
  · have h := wave_add_half x
    rw [wave_of_abs_le hx] at h
    simpa [sign, add_comm] using h

end Checks.BigonDiagram

end
