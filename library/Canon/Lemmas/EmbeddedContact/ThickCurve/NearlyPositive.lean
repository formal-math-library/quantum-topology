/-
Two-forms at a point which are nearly positive.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Norm

/-!
# Nearly positive two-forms

A two-form on `ℂ × ℂ` is positive and of type `(1, 1)` up to an error. Then its mixed part and its
norm are bounded by its values on the two factors.

## Main definition

* `EmbeddedContact.IsNearlyPositive`: these two-forms.

## Main results

* `EmbeddedContact.IsNearlyPositive.abs_mixed_le`: the mixed part.
* `EmbeddedContact.IsNearlyPositive.norm_le`: the norm.
-/

open Complex

noncomputable section

namespace EmbeddedContact

/-- A two-form at a point is positive and of type `(1, 1)` up to an error. -/
structure IsNearlyPositive (T : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (e : ℝ) : Prop where
  abs_sub_le (x y : ℂ × ℂ) : |T ![I • x, I • y] - T ![x, y]| ≤ e * ‖x‖ * ‖y‖
  neg_le (x : ℂ × ℂ) : -(e * ‖x‖ ^ 2) ≤ T ![x, I • x]

namespace IsNearlyPositive

variable {T : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {e : ℝ}

/-- The error is not negative. -/
theorem nonneg (h : IsNearlyPositive T e) : 0 ≤ e := by
  have := (abs_nonneg _).trans (h.abs_sub_le (1, 0) (1, 0))
  simpa using this

/-- The horizontal part. -/
theorem horizontal_nonneg (h : IsNearlyPositive T e) : 0 ≤ T ![(1, 0), (I, 0)] + e := by
  have := h.neg_le (1, 0)
  simp at this
  linarith

/-- The vertical part. -/
theorem vertical_nonneg (h : IsNearlyPositive T e) : 0 ≤ T ![(0, 1), (0, I)] + e := by
  have := h.neg_le (0, 1)
  simp at this
  linarith

/-- **The mixed part** is bounded by the horizontal and the vertical part. -/
theorem abs_mixed_le (h : IsNearlyPositive T e) {a : ℂ} (ha : a = 1 ∨ a = I) {l : ℝ} (hl : 0 < l) :
    |T ![(a, 0), (0, 1)]| ≤
      l * (T ![(1, 0), (I, 0)] + e) + l⁻¹ * (T ![(0, 1), (0, I)] + e) + e := by
  have hx : T ![(a, 0), I • (a, 0)] = T ![(1, 0), (I, 0)] := by
    rcases ha with rfl | rfl
    · simp
    · simp only [← twoForm_apply]
      rw [twoForm_swap _ (I, 0) (1, 0), ← map_neg]
      simp
  have hy : T ![I • (0, 1), I • I • (0, 1)] = T ![(0, 1), (0, I)] := by
    simp only [← twoForm_apply]
    rw [twoForm_swap _ (0, I) (0, 1), ← map_neg]
    simp
  have ha1 : ‖a‖ = 1 := by rcases ha with rfl | rfl <;> simp
  have hs := abs_le.1 (h.abs_sub_le (a, 0) (0, 1))
  -- positivity on the sum and the difference of two vectors
  have key (b : ℝ) (hb : b ^ 2 = 1) : 2 * b * (l * T ![(a, 0), (0, 1)]) ≤
      l ^ 2 * (T ![(1, 0), (I, 0)] + e) + (T ![(0, 1), (0, I)] + e) + l * e := by
    have h1 := h.neg_le (l • (a, 0) + b • I • (0, 1))
    have h2 : ‖l • ((a, 0) : ℂ × ℂ) + b • I • ((0, 1) : ℂ × ℂ)‖ ^ 2 ≤ l ^ 2 + 1 := by
      have h3 : |b| = 1 := by rwa [← sq_eq_sq₀ (abs_nonneg b) zero_le_one, sq_abs, one_pow]
      have h4 : ‖l • ((a, 0) : ℂ × ℂ) + b • I • ((0, 1) : ℂ × ℂ)‖ = max l 1 := by
        simp [Prod.norm_def, ha1, h3, abs_of_pos hl]
      rw [h4]
      rcases max_choice l 1 with h5 | h5 <;> rw [h5] <;> nlinarith
    have h3 : T ![l • (a, 0) + b • I • (0, 1), I • (l • (a, 0) + b • I • (0, 1))] =
        l ^ 2 * T ![(1, 0), (I, 0)] + T ![(0, 1), (0, I)] -
          l * b * (T ![(a, 0), (0, 1)] + T ![I • (a, 0), I • (0, 1)]) := by
      rw [← hx, ← hy]
      simp only [← twoForm_apply, smul_add, smul_comm I l, smul_comm I b, map_add, map_smul,
        LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [twoForm_swap T (I • (a, 0)) (I • (0, 1)),
        show twoForm T (a, 0) (I • I • (0, 1)) = -twoForm T (a, 0) (0, 1) by
          rw [smul_smul, I_mul_I, neg_smul, one_smul, map_neg]]
      linear_combination twoForm T (I • (0, 1)) (I • I • (0, 1)) * hb
    rw [h3] at h1
    have h4 := mul_le_mul_of_nonneg_left h2 h.nonneg
    have h5 : e * ‖((a, 0) : ℂ × ℂ)‖ * ‖((0, 1) : ℂ × ℂ)‖ = e := by simp [Prod.norm_def, ha1]
    rw [h5] at hs
    have h6 := mul_le_mul_of_nonneg_left hs.1 hl.le
    have h7 := mul_le_mul_of_nonneg_left hs.2 hl.le
    rcases sq_eq_one_iff.1 hb with rfl | rfl
    · linarith
    · linarith
  have h1 := key 1 (by norm_num)
  have h2 := key (-1) (by norm_num)
  have h3 : l * |T ![(a, 0), (0, 1)]| ≤ l * (l * (T ![(1, 0), (I, 0)] + e) +
      l⁻¹ * (T ![(0, 1), (0, I)] + e) + e) := by
    have h4 : l * (l * (T ![(1, 0), (I, 0)] + e) + l⁻¹ * (T ![(0, 1), (0, I)] + e) + e) =
        l ^ 2 * (T ![(1, 0), (I, 0)] + e) + (T ![(0, 1), (0, I)] + e) + l * e := by
      field_simp
    have h5 := mul_nonneg (sq_nonneg l) h.horizontal_nonneg
    have h6 := h.vertical_nonneg
    have h7 := mul_nonneg hl.le h.nonneg
    rw [h4, ← abs_of_pos hl, ← abs_mul, abs_of_pos hl]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  exact le_of_mul_le_mul_left h3 hl

/-- **The norm** is bounded by the horizontal and the vertical part. -/
theorem norm_le (h : IsNearlyPositive T e) :
    ‖T‖ ≤ 10 * (T ![(1, 0), (I, 0)] + T ![(0, 1), (0, I)]) + 60 * e := by
  obtain ⟨h1, h2⟩ := abs_le_trace (T := twoForm T) (fun x y => twoForm_swap T x y)
    (J := I • ContinuousLinearMap.id ℝ (ℂ × ℂ)) (k := e) (fun x => by simp [smul_smul])
    (fun x => by simp; positivity) h.nonneg (fun x => h.neg_le x) fun x y => h.abs_sub_le x y
  simp only [twoForm_apply] at h1 h2
  have h3 := h.nonneg
  refine ContinuousAlternatingMap.opNorm_le_bound _ (by linarith) fun m => ?_
  have hm : m = ![m 0, m 1] := by
    ext i : 1
    fin_cases i <;> rfl
  rw [Fin.prod_univ_two]
  conv_lhs => rw [hm]
  exact h2 _ _

end IsNearlyPositive

end EmbeddedContact
