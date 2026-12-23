/-
An angle which stays small at all times.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.Rotation
import Canon.Lemmas.Analysis.LipschitzFlow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# An angle which stays small

A path is rotated by an angle which starts at zero and is driven towards the zero of an inner
product, from time zero in both directions.  The angle stays small if the inner product is small.

## Main results

* `SemilinearFlow.abs_le_of_hasDerivAt_angle`: the angle is small.
* `SemilinearFlow.IsCircleAction.exists_angle`: the angle exists.
-/

open Set
open scoped NNReal RealInnerProductSpace

namespace SemilinearFlow

/-- The bound from above, at positive times. -/
private theorem le_of_hasDerivAt_angle {φ a b q w : ℝ → ℝ} {β ε : ℝ} (hε : 0 ≤ ε)
    (hεβ : 2 * ε < β)
    (hφ : ∀ t, HasDerivAt φ (q t - (Real.cos (φ t) * a t + Real.sin (φ t) * b t)) t)
    (h0 : φ 0 = 0) (hw : ∀ t, 0 ≤ t → 0 ≤ w t) (hb : ∀ t, 0 ≤ t → β * w t ≤ b t)
    (ha : ∀ t, 0 ≤ t → |a t| ≤ β / 4 * w t) (haq : ∀ t, 0 ≤ t → |a t - q t| ≤ ε * w t) {t : ℝ}
    (ht : 0 ≤ t) : φ t ≤ 2 * ε / β := by
  have hβ : 0 < β := by linarith
  have h1 : 2 * ε / β < 1 := (div_lt_one hβ).2 hεβ
  have h2 (s : ℝ) (hs : 0 ≤ s) (hφ1 : 2 * ε / β ≤ φ s) (hφ0 : 0 < φ s) (hφ2 : φ s ≤ 1) :
      q s - (Real.cos (φ s) * a s + Real.sin (φ s) * b s) ≤ 0 := by
    have e1 := Real.sin_gt_sub_cube hφ0
    have e2 := Real.one_sub_sq_div_two_le_cos (x := φ s)
    have e3 := Real.cos_le_one (φ s)
    have e4 := (abs_le.1 (haq s hs)).1
    have e5 := (abs_le.1 (ha s hs)).2
    have e6 : (1 - Real.cos (φ s)) * a s ≤ φ s ^ 2 / 2 * (β / 4 * w s) :=
      (mul_le_mul_of_nonneg_left e5 (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith)
        ((abs_nonneg _).trans (ha s hs)))
    have e7 : (φ s - φ s ^ 3 / 6) * (β * w s) ≤ Real.sin (φ s) * b s :=
      mul_le_mul e1.le (hb s hs) (mul_nonneg hβ.le (hw s hs)) (by nlinarith [pow_pos hφ0 3])
    have e8 : ε * w s ≤ φ s * (β * w s) / 2 := by
      have := (div_le_iff₀ hβ).1 hφ1
      nlinarith [mul_le_mul_of_nonneg_right this (hw s hs)]
    have e9 : φ s ^ 2 / 2 * (β / 4 * w s) ≤ φ s * (β * w s) / 8 := by
      have := mul_le_mul_of_nonneg_left hφ2 hφ0.le
      nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg hβ.le (hw s hs))]
    have e10 : φ s ^ 3 / 6 * (β * w s) ≤ φ s * (β * w s) / 6 := by
      have : φ s ^ 3 ≤ φ s := by
        simpa using pow_le_pow_of_le_one hφ0.le hφ2 (show 1 ≤ 3 by norm_num)
      nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg hβ.le (hw s hs))]
    nlinarith [mul_nonneg hφ0.le (mul_nonneg hβ.le (hw s hs))]
  obtain rfl | ht := ht.eq_or_lt
  · rw [h0]
    positivity
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set δ' := min (δ / t) ((1 - 2 * ε / β) / t)
  have hδ' : 0 < δ' := lt_min (by positivity) (div_pos (by linarith) ht)
  have h3 : φ t ≤ 2 * ε / β + δ' * t := by
    refine image_le_of_deriv_right_lt_deriv_boundary (B' := fun _ => δ')
      (fun s _ => (hφ s).continuousAt.continuousWithinAt)
      (fun s _ => (hφ s).hasDerivWithinAt) (B := fun s => 2 * ε / β + δ' * s) ?_ (fun s => ?_)
      (fun s hs hs1 => ?_) ⟨ht.le, le_rfl⟩
    · rw [h0]
      positivity
    · simpa using ((hasDerivAt_id s).const_mul δ').const_add (2 * ε / β)
    · obtain rfl | hs0 := hs.1.eq_or_lt
      · obtain rfl | hε0 := hε.eq_or_lt
        · have e1 := ha 0 le_rfl
          have e2 := haq 0 le_rfl
          rw [zero_mul] at e2
          rw [h0, Real.cos_zero, Real.sin_zero, zero_mul, add_zero, one_mul, ← neg_sub,
            abs_nonpos_iff.1 e2, neg_zero]
          exact hδ'
        · rw [h0] at hs1
          have : 0 < 2 * ε / β := by positivity
          linarith
      · refine (h2 s hs.1 (by rw [hs1]; nlinarith) (by rw [hs1]; positivity) ?_).trans_lt hδ'
        rw [hs1]
        have e1 : δ' * s ≤ (1 - 2 * ε / β) / t * t :=
          mul_le_mul (min_le_right _ _) hs.2.le hs0.le (div_nonneg (by linarith) ht.le)
        rw [div_mul_cancel₀ _ ht.ne'] at e1
        linarith
  refine h3.trans (add_le_add_right ?_ _)
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le).trans_eq (div_mul_cancel₀ _ ht.ne')

/-- The bound at positive times. -/
private theorem abs_le_of_nonneg {φ a b q w : ℝ → ℝ} {β ε : ℝ} (hε : 0 ≤ ε) (hεβ : 2 * ε < β)
    (hφ : ∀ t, HasDerivAt φ (q t - (Real.cos (φ t) * a t + Real.sin (φ t) * b t)) t)
    (h0 : φ 0 = 0) (hw : ∀ t, 0 ≤ t → 0 ≤ w t) (hb : ∀ t, 0 ≤ t → β * w t ≤ b t)
    (ha : ∀ t, 0 ≤ t → |a t| ≤ β / 4 * w t) (haq : ∀ t, 0 ≤ t → |a t - q t| ≤ ε * w t) {t : ℝ}
    (ht : 0 ≤ t) : |φ t| ≤ 2 * ε / β := by
  refine abs_le'.2 ⟨le_of_hasDerivAt_angle hε hεβ hφ h0 hw hb ha haq ht, ?_⟩
  refine le_of_hasDerivAt_angle (φ := fun t => -φ t) (a := fun t => -a t) (q := fun t => -q t) hε
    hεβ (fun t => (hφ t).fun_neg.congr_deriv ?_) (by simp [h0]) hw hb (by simpa using ha)
    (fun t ht => ?_) ht
  · rw [Real.cos_neg, Real.sin_neg]
    ring
  · rw [neg_sub_neg, abs_sub_comm]
    exact haq t ht

/-- **The angle is small** at all times. -/
theorem abs_le_of_hasDerivAt_angle {φ a b q w : ℝ → ℝ} {β ε : ℝ} (hε : 0 ≤ ε) (hεβ : 2 * ε < β)
    (hφ : ∀ t, HasDerivAt φ (q t - (Real.cos (φ t) * a t + Real.sin (φ t) * b t)) t)
    (h0 : φ 0 = 0) (hw : ∀ t, 0 ≤ w t) (hb : ∀ t, 0 ≤ t → β * w t ≤ b t)
    (hb' : ∀ t ≤ 0, b t ≤ -(β * w t)) (ha : ∀ t, |a t| ≤ β / 4 * w t)
    (haq : ∀ t, |a t - q t| ≤ ε * w t) (t : ℝ) : |φ t| ≤ 2 * ε / β := by
  obtain ht | ht := le_total 0 t
  · exact abs_le_of_nonneg hε hεβ hφ h0 (fun t _ => hw t) hb (fun t _ => ha t) (fun t _ => haq t) ht
  · have h1 := abs_le_of_nonneg (φ := fun t => φ (-t)) (a := fun t => -a (-t))
      (b := fun t => -b (-t)) (q := fun t => -q (-t)) (w := fun t => w (-t)) hε hεβ
      (fun t => ((hφ (-t)).scomp t (hasDerivAt_neg t)).congr_deriv (by
        simp only [smul_eq_mul]
        ring)) (by simpa using h0) (fun t _ => hw (-t))
      (fun t ht => le_neg_of_le_neg (hb' _ (neg_nonpos.2 ht))) (fun t _ => by simpa using ha (-t))
      (fun t _ => by
        rw [neg_sub_neg, abs_sub_comm]
        exact haq (-t)) (neg_nonneg.2 ht)
    simpa using h1

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ} {J : H →L[ℝ] H}

/-- **The angle exists.** -/
theorem IsCircleAction.exists_angle (hJ : IsCircleAction b lam J) {e y : ℝ → H} {q : ℝ → ℝ}
    (he : Continuous e) (hy : Continuous y) (hq : Continuous q) {M : ℝ} (heM : ∀ t, ‖e t‖ ≤ M)
    (hyM : ∀ t, ‖y t‖ ≤ M) (hqM : ∀ t, |q t| ≤ M) : ∃ φ : ℝ → ℝ, φ 0 = 0 ∧
      ∀ t, HasDerivAt φ (q t - ⟪e t, rotate J (φ t) (y t)⟫) t := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hqM 0)
  have hd (t φ : ℝ) : HasDerivAt (fun φ => q t - ⟪e t, rotate J φ (y t)⟫)
      (-⟪e t, J (rotate J φ (y t))⟫) φ :=
    ((innerSL ℝ (e t)).hasFDerivAt.comp_hasDerivAt φ (hJ.hasDerivAt_rotate (y t) φ)).const_sub _
  have h1 (t φ : ℝ) : ‖⟪e t, J (rotate J φ (y t))⟫‖ ≤ M * (‖J‖ * M) := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul (heM t) ((J.le_opNorm _).trans ?_)
      (norm_nonneg _) hM)
    rw [hJ.norm_rotate]
    exact mul_le_mul_of_nonneg_left (hyM t) (norm_nonneg J)
  refine LipschitzFlow.exists_isSol (v := fun t φ => q t - ⟪e t, rotate J φ (y t)⟫)
    (K := ⟨M * (‖J‖ * M), by positivity⟩) (C := ⟨M + M * M, by positivity⟩)
    (fun t => lipschitzWith_of_nnnorm_deriv_le (fun φ => (hd t φ).differentiableAt) fun φ => ?_)
    (fun φ => hq.sub (he.inner (by fun_prop))) (fun t φ => ?_) 0 0
  · rw [(hd t φ).deriv, nnnorm_neg]
    exact h1 t φ
  · refine (norm_sub_le _ _).trans (add_le_add (hqM t) ((norm_inner_le_norm _ _).trans
      (mul_le_mul (heM t) ?_ (norm_nonneg _) hM)))
    rw [hJ.norm_rotate]
    exact hyM t

end SemilinearFlow
