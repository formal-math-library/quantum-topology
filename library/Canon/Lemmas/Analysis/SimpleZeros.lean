/-
Simple zeros of the members of a pencil of real functions.
-/
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Simple zeros for almost every slope

For two differentiable real functions `a`, `b` without common zero, the zeros of `a + θ b` are
simple for almost every real `θ`: the exceptional `θ` are the critical values of `-a / b`, which
form a null set by Sard's lemma in dimension one.

## Main result

* `MeasureTheory.volume_setOf_exists_double_zero`: the set of the slopes `θ` for which
  `a + θ b` has a zero which is not simple has measure zero.
-/

open Set

namespace MeasureTheory

/-- **Simple zeros for almost every slope.**  Let `a` and `b` be differentiable functions on a set
`U` of the line without common zero.  Then for almost every `θ` the zeros in `U` of
`a + θ b` are simple: the set of the `θ` for which `a + θ b` and its derivative vanish at a
common point of `U` has measure zero. -/
theorem volume_setOf_exists_double_zero {U : Set ℝ} {a b : ℝ → ℝ}
    (ha : ∀ s ∈ U, DifferentiableAt ℝ a s) (hb : ∀ s ∈ U, DifferentiableAt ℝ b s)
    (hab : ∀ s ∈ U, a s ≠ 0 ∨ b s ≠ 0) :
    volume {θ : ℝ | ∃ s ∈ U, a s + θ * b s = 0 ∧ deriv a s + θ * deriv b s = 0} = 0 := by
  set h : ℝ → ℝ := fun s => -a s / b s with hh
  set C : Set ℝ := {s | s ∈ U ∧ b s ≠ 0 ∧ deriv h s = 0} with hC
  have hsub : {θ : ℝ | ∃ s ∈ U, a s + θ * b s = 0 ∧ deriv a s + θ * deriv b s = 0} ⊆ h '' C := by
    rintro θ ⟨s, hs, h0, h1⟩
    have hbs : b s ≠ 0 := by
      intro hb0
      rcases hab s hs with h2 | h2
      · rw [hb0, mul_zero, add_zero] at h0
        exact h2 h0
      · exact h2 hb0
    have hθ : h s = θ := by
      rw [hh]
      field_simp
      linarith
    have hd : HasDerivAt h ((-deriv a s * b s - -a s * deriv b s) / b s ^ 2) s :=
      HasDerivAt.div (HasDerivAt.neg (ha s hs).hasDerivAt) (hb s hs).hasDerivAt hbs
    refine ⟨s, ⟨hs, hbs, ?_⟩, hθ⟩
    rw [hd.deriv]
    have h3 : a s = -(θ * b s) := by linarith
    have h4 : deriv a s = -(θ * deriv b s) := by linarith
    rw [h3, h4]
    field_simp
    ring
  refine measure_mono_null hsub ?_
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ => 0)
    (fun s hs => ?_) (fun s _ => ?_)
  · have hd : HasDerivAt h (deriv h s) s := by
      have : DifferentiableAt ℝ h s :=
        ((ha s hs.1).neg).div (hb s hs.1) hs.2.1
      exact this.hasDerivAt
    rw [hs.2.2] at hd
    have := hd.hasFDerivAt.hasFDerivWithinAt (s := C)
    simpa using this
  · simp

end MeasureTheory
