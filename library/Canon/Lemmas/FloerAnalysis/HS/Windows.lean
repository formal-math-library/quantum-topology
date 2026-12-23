/-
Windows of angles about the crossings of a circle, and the passages through their ends.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Basic

/-!
# Windows of angles

The boundary of a polygon runs along a circle from one angle to another; the domain jumps across
the circle by the passages.  Between the two ends of a window of angles the jump changes by the
ends of the path that lie in the window, which is how a crossing sees the corners of a domain.

## Main results

* `FloerAnalysis.HS.crossCount_sub_crossCount`: the change of the passages across a window.
* `FloerAnalysis.HS.windowCount_eq_one`, `FloerAnalysis.HS.windowCount_eq_zero`: its values.
-/

open Set
open scoped Real

namespace FloerAnalysis.HS

/-- The number of angles `x + 2πℤ` in the window from `θ₁` to `θ₂`. -/
noncomputable def windowCount (θ₁ θ₂ x : ℝ) : ℤ :=
  ⌊(x - θ₁) / (2 * π)⌋ - ⌊(x - θ₂) / (2 * π)⌋

/-- Across a window the passages change by the ends in it. -/
theorem crossCount_sub_crossCount (θ₁ θ₂ s t : ℝ) :
    crossCount θ₂ s t - crossCount θ₁ s t = windowCount θ₁ θ₂ s - windowCount θ₁ θ₂ t := by
  simp only [crossCount, windowCount]
  ring

/-- The count does not see full turns. -/
theorem windowCount_add_int_mul (θ₁ θ₂ x : ℝ) (m : ℤ) :
    windowCount θ₁ θ₂ (x + m * (2 * π)) = windowCount θ₁ θ₂ x := by
  have h : (2 * π : ℝ) ≠ 0 := by positivity
  have e : ∀ θ : ℝ, (x + m * (2 * π) - θ) / (2 * π) = (x - θ) / (2 * π) + m := fun θ => by
    field_simp
    ring
  simp only [windowCount, e, Int.floor_add_intCast]
  ring

/-- Angles that agree on the circle have one count. -/
theorem windowCount_eq_of_exp_eq {θ₁ θ₂ x y : ℝ} (h : Circle.exp x = Circle.exp y) :
    windowCount θ₁ θ₂ x = windowCount θ₁ θ₂ y := by
  obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 h
  rw [windowCount_add_int_mul]

/-- An angle in a window shorter than a turn counts once. -/
theorem windowCount_eq_one {θ₁ θ₂ x : ℝ} (h : θ₂ < θ₁ + 2 * π) (hx : x ∈ Ico θ₁ θ₂) :
    windowCount θ₁ θ₂ x = 1 := by
  have hp : 0 < 2 * π := by positivity
  have h₁ : ⌊(x - θ₁) / (2 * π)⌋ = 0 := Int.floor_eq_iff.2 ⟨by
    simpa using div_nonneg (sub_nonneg.2 hx.1) hp.le, by
    rw [div_lt_iff₀ hp]; push_cast; linarith [hx.2]⟩
  have h₂ : ⌊(x - θ₂) / (2 * π)⌋ = -1 := Int.floor_eq_iff.2 ⟨by
    rw [le_div_iff₀ hp]; push_cast; linarith [hx.1], by
    rw [div_lt_iff₀ hp]; push_cast; linarith [hx.2]⟩
  rw [windowCount, h₁, h₂]
  rfl

/-- An angle of the rest of the turn counts nothing. -/
theorem windowCount_eq_zero {θ₁ θ₂ x : ℝ} (h : θ₁ ≤ θ₂) (hx : x ∈ Ico θ₂ (θ₁ + 2 * π)) :
    windowCount θ₁ θ₂ x = 0 := by
  have hp : 0 < 2 * π := by positivity
  have h₁ : ⌊(x - θ₁) / (2 * π)⌋ = 0 := Int.floor_eq_iff.2 ⟨by
    simpa using div_nonneg (by linarith [hx.1] : (0 : ℝ) ≤ x - θ₁) hp.le, by
    rw [div_lt_iff₀ hp]; push_cast; linarith [hx.2]⟩
  have h₂ : ⌊(x - θ₂) / (2 * π)⌋ = 0 := Int.floor_eq_iff.2 ⟨by
    simpa using div_nonneg (sub_nonneg.2 hx.1) hp.le, by
    rw [div_lt_iff₀ hp]; push_cast; linarith [hx.2]⟩
  rw [windowCount, h₁, h₂, sub_self]

end FloerAnalysis.HS
