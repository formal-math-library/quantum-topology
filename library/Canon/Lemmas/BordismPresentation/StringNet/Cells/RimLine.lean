import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Twist
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Complex.ReImTopology
import Canon.BordismPresentation.StringNet.Decomposition

/-!
# The rim is straight with the square on its left

Every interval of times has a part on which the rim is the real axis carried by an affine map of
positive determinant that carries a strip above this part into the square.
-/

namespace BordismPresentation.StringNets

open Set BordismPresentation.StringNet

/-- The affine map that multiplies by `d` and adds `q`. -/
noncomputable def similarity (d q : ℂ) : ℂ →ᵃ[ℝ] ℂ :=
  (LinearMap.mulLeft ℝ d).toAffineMap + AffineMap.const ℝ ℂ q

@[simp]
theorem similarity_apply (d q z : ℂ) : similarity d q z = d * z + q := rfl

/-- A similarity with nonzero factor preserves the orientation. -/
theorem det_similarity_linear_pos {d : ℂ} (hd : d ≠ 0) (q : ℂ) :
    0 < LinearMap.det (similarity d q).linear := by
  have h : (similarity d q).linear = LinearMap.mulLeft ℝ d := by simp [similarity]
  rw [h, det_eq_cross, cross_eq_im]
  have := Complex.normSq_pos.2 hd
  rw [Complex.normSq_apply] at this
  simpa [Complex.mul_im, Complex.mul_re] using this

/-- Every interval of times has a part on which the rim is straight, the square on its left. -/
theorem exists_rim_eq_affine {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ a' b', a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ ∃ R : ℂ →ᵃ[ℝ] ℂ, 0 < LinearMap.det R.linear ∧
      (∀ x ∈ Icc a' b', R (x : ℝ) = rim x) ∧
      (∀ z ∈ Icc a' b' ×ℂ Icc 0 (1 / 8), R z ∈ unitSquare) ∧
      ∀ z ∈ Ioo a' b' ×ℂ Ioo 0 (1 / 8), R z ∈ openUnitSquare := by
  by_cases h1 : a < 1 / 4
  · refine ⟨a, min b (1 / 4), le_rfl, lt_min hab h1, min_le_left _ _, similarity 4 0,
      det_similarity_linear_pos (by norm_num) _, fun x hx => ?_, ?_, ?_⟩
    · rw [rim, if_pos (hx.2.trans (min_le_right _ _))]
      apply Complex.ext <;> simp
    all_goals
      rintro z ⟨⟨h2, h3⟩, h4, h5⟩
      have := min_le_right b (1 / 4)
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith
  by_cases h2 : a < 1 / 2
  · refine ⟨a, min b (1 / 2), le_rfl, lt_min hab h2, min_le_left _ _,
      similarity (4 * Complex.I) (1 - Complex.I),
      det_similarity_linear_pos (mul_ne_zero (by norm_num) Complex.I_ne_zero) _, fun x hx => ?_,
      ?_, ?_⟩
    · have := hx.2.trans (min_le_right _ _)
      have := hx.1
      by_cases h : x ≤ 1 / 4
      · rw [rim, if_pos h]
        obtain rfl : x = 1 / 4 := by linarith
        apply Complex.ext <;> simp
      · rw [rim, if_neg h, if_pos (by linarith)]
        apply Complex.ext <;> simp; ring
    all_goals
      rintro z ⟨⟨h3, h4⟩, h5, h6⟩
      have := min_le_right b (1 / 2)
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith
  by_cases h3 : a < 3 / 4
  · refine ⟨a, min b (3 / 4), le_rfl, lt_min hab h3, min_le_left _ _,
      similarity (-4) (3 + Complex.I),
      det_similarity_linear_pos (by norm_num) _, fun x hx => ?_, ?_, ?_⟩
    · have := hx.2.trans (min_le_right _ _)
      have := hx.1
      by_cases h : x ≤ 1 / 2
      · obtain rfl : x = 1 / 2 := by linarith
        norm_num [rim, Complex.ext_iff]
      · rw [rim, if_neg (by linarith), if_neg h, if_pos (by linarith)]
        apply Complex.ext <;> simp; ring
    all_goals
      rintro z ⟨⟨h4, h5⟩, h6, h7⟩
      have := min_le_right b (3 / 4)
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith
  · refine ⟨a, b, le_rfl, hab, le_rfl, similarity (-(4 * Complex.I)) (4 * Complex.I),
      det_similarity_linear_pos (neg_ne_zero.2 (mul_ne_zero (by norm_num) Complex.I_ne_zero)) _,
      fun x hx => ?_, ?_, ?_⟩
    · have := hx.1
      by_cases h : x ≤ 3 / 4
      · obtain rfl : x = 3 / 4 := by linarith
        norm_num [rim, Complex.ext_iff]
      · rw [rim, if_neg (by linarith), if_neg (by linarith), if_neg h]
        apply Complex.ext <;> simp; ring
    all_goals
      rintro z ⟨⟨h4, h5⟩, h6, h7⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith

end BordismPresentation.StringNets
