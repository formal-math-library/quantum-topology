import Canon.Lemmas.ComplementaryLemmas.ClosedSubmanifold.PullBack
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Stretching a slab

For a real number `r`, the map `t ↦ t / √(1 + (r t)²)` is an open embedding of the line with image
the points `y` with `(r y)² < 1`.  Applied to one coordinate, it gives a smooth family of open
embeddings of `ℝ^B`, which is the identity for `r = 0`.
-/

open scoped ContDiff

namespace ComplementaryLemmas.ClosedSubmanifold

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- The smooth family of open embeddings of `ℝ^B` that replace the coordinate `t` with index `b`
by `t / √(1 + (r t)²)`, with `r ∈ ℝ`. -/
noncomputable def stretch (b : B) : OpenEmbeddingFamily ℝ B where
  toFun z := Function.update z.2 b (z.2 b / √(1 + (z.1 * z.2 b) ^ 2))
  inv z := Function.update z.2 b (z.2 b / √(1 - (z.1 * z.2 b) ^ 2))
  range := {z | (z.1 * z.2 b) ^ 2 < 1}
  contDiff := by
    refine contDiff_pi.2 fun a => ?_
    by_cases h : a = b
    · subst h
      simp only [Function.update_self]
      have h₁ : ContDiff ℝ ∞ fun z : ℝ × (B → ℝ) => z.2 a :=
        (contDiff_apply ℝ ℝ a).comp contDiff_snd
      refine h₁.div ((contDiff_const.add ((contDiff_fst.mul h₁).pow 2)).sqrt fun z => ?_)
        fun z => ?_ <;> positivity
    · simp only [Function.update_of_ne h]
      exact (contDiff_apply ℝ ℝ a).comp contDiff_snd
  isOpen_range := isOpen_lt (by fun_prop) continuous_const
  mem_range z := by
    have h : 0 < 1 + (z.1 * z.2 b) ^ 2 := by positivity
    show (z.1 * Function.update z.2 b (z.2 b / √(1 + (z.1 * z.2 b) ^ 2)) b) ^ 2 < 1
    rw [Function.update_self, mul_div_assoc', div_pow, Real.sq_sqrt h.le, div_lt_one h]
    linarith
  contDiffOn_inv := by
    refine contDiffOn_pi.2 fun a => ?_
    by_cases h : a = b
    · subst h
      simp only [Function.update_self]
      have h₁ : ContDiff ℝ ∞ fun z : ℝ × (B → ℝ) => z.2 a :=
        (contDiff_apply ℝ ℝ a).comp contDiff_snd
      have h₂ : ∀ z : ℝ × (B → ℝ), (z.1 * z.2 a) ^ 2 < 1 → 1 - (z.1 * z.2 a) ^ 2 ≠ 0 :=
        fun z hz => by linarith
      exact h₁.contDiffOn.div
        ((contDiff_const.sub ((contDiff_fst.mul h₁).pow 2)).contDiffOn.sqrt h₂)
        fun z hz => (Real.sqrt_pos.2 (sub_pos.2 hz)).ne'
    · simp only [Function.update_of_ne h]
      exact ((contDiff_apply ℝ ℝ a).comp contDiff_snd).contDiffOn
  left_inv z := by
    have h : 0 < 1 + (z.1 * z.2 b) ^ 2 := by positivity
    have h' : 1 - (z.1 * (z.2 b / √(1 + (z.1 * z.2 b) ^ 2))) ^ 2 = (1 + (z.1 * z.2 b) ^ 2)⁻¹ := by
      rw [mul_div_assoc', div_pow, Real.sq_sqrt h.le]
      field_simp
      ring
    simp only [Function.update_self, Function.update_idem, h', Real.sqrt_inv]
    rw [div_inv_eq_mul, div_mul_cancel₀ _ (Real.sqrt_pos.2 h).ne', Function.update_eq_self]
  right_inv z hz := by
    have h : 0 < 1 - (z.1 * z.2 b) ^ 2 := sub_pos.2 hz
    have h' : 1 + (z.1 * (z.2 b / √(1 - (z.1 * z.2 b) ^ 2))) ^ 2 = (1 - (z.1 * z.2 b) ^ 2)⁻¹ := by
      rw [mul_div_assoc', div_pow, Real.sq_sqrt h.le]
      refine eq_inv_of_mul_eq_one_left ?_
      rw [add_mul, div_mul_cancel₀ _ h.ne']
      ring
    simp only [Function.update_self, Function.update_idem, h', Real.sqrt_inv]
    rw [div_inv_eq_mul, div_mul_cancel₀ _ (Real.sqrt_pos.2 h).ne', Function.update_eq_self]

end ComplementaryLemmas.ClosedSubmanifold
