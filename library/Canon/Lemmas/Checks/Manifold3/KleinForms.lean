/-
Klein's invariants of the binary icosahedral group.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Klein's icosahedral forms

The binary icosahedral group contains the quaternions `±1, ±i, ±j, ±k`, so its invariants are
written in those of the binary tetrahedral group: the forms `t`, `W` and `X` of degrees `6`, `8` and
`12`, with `W³ = X² + 108 t⁴`.  They are `f`, `H` and `T` of degrees `12`, `20` and `30`, with
`H³ = f⁵ + 60√5 T²`.

## Main definitions

* `Checks.Klein.form12`, `Checks.Klein.form20`, `Checks.Klein.form30`: the three forms.

## Main results

* `Checks.Klein.form20_pow_three`: the relation between them.
* `Checks.Klein.eq_zero_of_forms_eq_zero`: the forms have no common zero but the origin.
-/

noncomputable section

namespace Checks.Klein

/-- The form `uv(u⁴ - v⁴)` of degree `6`. -/
def oct6 (u v : ℂ) : ℂ := u * v * (u ^ 4 - v ^ 4)

/-- The form `u⁸ + 14u⁴v⁴ + v⁸` of degree `8`. -/
def oct8 (u v : ℂ) : ℂ := u ^ 8 + 14 * u ^ 4 * v ^ 4 + v ^ 8

/-- The form `u¹² - 33u⁸v⁴ - 33u⁴v⁸ + v¹²` of degree `12`. -/
def oct12 (u v : ℂ) : ℂ := u ^ 12 - 33 * u ^ 8 * v ^ 4 - 33 * u ^ 4 * v ^ 8 + v ^ 12

/-- The root of five, as a complex number. -/
def root5 : ℂ := (√5 : ℝ)

/-- The square of the root of five. -/
theorem root5_sq : root5 ^ 2 = 5 := by
  rw [root5, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The relation between the forms of the octahedron. -/
theorem oct8_pow_three (u v : ℂ) : oct8 u v ^ 3 = oct12 u v ^ 2 + 108 * oct6 u v ^ 4 := by
  simp only [oct6, oct8, oct12]
  ring

/-- Klein's form `f` of degree `12`. -/
def form12 (u v : ℂ) : ℂ := oct12 u v - 22 / 5 * root5 * oct6 u v ^ 2

/-- Klein's form `H` of degree `20`. -/
def form20 (u v : ℂ) : ℂ := oct8 u v * (oct12 u v + 38 / 3 * root5 * oct6 u v ^ 2)

/-- Klein's form `T` of degree `30`. -/
def form30 (u v : ℂ) : ℂ :=
  oct6 u v * (oct12 u v ^ 2 + 116 / 45 * root5 * oct12 u v * oct6 u v ^ 2 +
    3444 / 25 * oct6 u v ^ 4)

/-- **The relation between Klein's forms.** -/
theorem form20_pow_three (u v : ℂ) :
    form20 u v ^ 3 = form12 u v ^ 5 + 60 * root5 * form30 u v ^ 2 := by
  have h := oct8_pow_three u v
  have hr := root5_sq
  simp only [form12, form20, form30]
  generalize oct6 u v = t at *
  generalize oct8 u v = W at *
  generalize oct12 u v = X at *
  generalize root5 = r at *
  linear_combination (X + 38 / 3 * r * t ^ 2) ^ 3 * h +
    (-108 / 5 * X ^ 3 * t ^ 4 + 62136 / 25 * X ^ 2 * t ^ 6 * r - 234256 / 125 * X * t ^ 8 * r ^ 2 +
      5153632 / 3125 * t ^ 10 * r ^ 3 + 142333632 / 625 * t ^ 10 * r) * hr

/-- The forms of degrees `6` and `12` have no common zero but the origin. -/
theorem eq_zero_of_oct_eq_zero {u v : ℂ} (h6 : oct6 u v = 0) (h12 : oct12 u v = 0) :
    u = 0 ∧ v = 0 := by
  simp only [oct6, oct12, mul_eq_zero] at h6 h12
  rcases h6 with (rfl | rfl) | h
  · exact ⟨rfl, by simpa using h12⟩
  · exact ⟨by simpa using h12, rfl⟩
  · have h1 : u ^ 4 = v ^ 4 := sub_eq_zero.1 h
    have h2 : -64 * u ^ 12 = 0 := by
      linear_combination h12 - (65 * u ^ 8 + 32 * u ^ 4 * v ^ 4 - v ^ 8) * h1
    have h3 : u = 0 := by simpa using h2
    refine ⟨h3, ?_⟩
    have : v ^ 4 = 0 := by rw [← h1, h3]; norm_num
    simpa using this

/-- **The forms of degrees `12` and `20` have no common zero but the origin.** -/
theorem eq_zero_of_forms_eq_zero {u v : ℂ} (h12 : form12 u v = 0) (h20 : form20 u v = 0) :
    u = 0 ∧ v = 0 := by
  have hr := root5_sq
  have hr0 : root5 ≠ 0 := fun h0 => by simp [h0] at hr
  have h1 : oct12 u v = 22 / 5 * root5 * oct6 u v ^ 2 := sub_eq_zero.1 h12
  have h6 : oct6 u v = 0 := by
    rcases mul_eq_zero.1 h20 with h | h
    · have h2 := oct8_pow_three u v
      rw [h, h1] at h2
      have h3 : oct6 u v ^ 4 * (484 / 5 + 108) = 0 := by
        linear_combination -h2 - 484 / 25 * oct6 u v ^ 4 * hr
      have h4 : (484 / 5 + 108 : ℂ) ≠ 0 := by norm_num
      simpa [h4] using h3
    · rw [h1] at h
      have h3 : root5 * oct6 u v ^ 2 * (22 / 5 + 38 / 3) = 0 := by linear_combination h
      have h4 : (22 / 5 + 38 / 3 : ℂ) ≠ 0 := by norm_num
      simpa [h4, hr0] using h3
  exact eq_zero_of_oct_eq_zero h6 (by rw [h1, h6]; simp)

end Checks.Klein
