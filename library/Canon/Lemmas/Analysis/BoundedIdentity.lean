/-
Bounded smooth increasing functions that are the identity on an interval.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation

/-!
# A bounded smooth function that is the identity on an interval

## Main result

* `MonotoneInterpolation.exists_contDiff_deriv_pos_eq_id`: there is such a function with positive
  derivative.
-/

open Set
open scoped ContDiff

namespace MonotoneInterpolation

/-- There is a smooth function with positive derivative that is the identity on `[-1, 1]` and has
values between `-3/2` and `3/2`. -/
theorem exists_contDiff_deriv_pos_eq_id :
    ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ (∀ t, 0 < deriv k t) ∧ (∀ t, |t| ≤ 1 → k t = t) ∧
      ∀ t, |k t| < 3 / 2 := by
  -- the hyperbola
  have hc (t : ℝ) (ht : t ≠ 0) (c : ℝ) : ContDiffAt ℝ ∞ (fun t : ℝ => c - (4 * t)⁻¹) t :=
    contDiffAt_const.sub ((contDiffAt_const.mul contDiffAt_id).inv (by simpa))
  have hd (t : ℝ) (ht : t ≠ 0) (c : ℝ) : 0 < deriv (fun t : ℝ => c - (4 * t)⁻¹) t := by
    have h := ((((hasDerivAt_id t).const_mul 4).inv (by simpa)).const_sub c).deriv
    refine (by positivity : 0 < 4 / (4 * t) ^ 2).trans_eq (h.trans ?_).symm
    simp [neg_div]
  obtain ⟨f, hf, hf', hf1, hf2⟩ := exists_contDiff_deriv_pos_of_le (a := 1) (b := 5 / 4)
    (f₀ := id) (f₁ := fun t => 3 / 2 - (4 * t)⁻¹) (U₀ := univ) (U₁ := Ioi 0) (by norm_num)
    isOpen_univ isOpen_Ioi (subset_univ _) (Ici_subset_Ioi.2 one_pos) contDiffOn_id
    (fun t ht => (hc t (ne_of_gt ht) _).contDiffWithinAt) (by simp)
    (fun t ht => hd t (ne_of_gt ht) _) fun t ht => by
      have : (4 * t)⁻¹ ≤ 1 / 4 := by
        rw [inv_le_comm₀ (by linarith [ht.1]) (by norm_num)]
        linarith [ht.1]
      simp only [id]
      linarith [ht.2]
  have hm := strictMono_of_deriv_pos hf'
  have hlt (t : ℝ) : f t < 3 / 2 := by
    have h (t : ℝ) (ht : 5 / 4 ≤ t) : f t < 3 / 2 := by
      rw [hf2 t ht]
      have : 0 < (4 * t)⁻¹ := by positivity
      linarith
    exact (hm.monotone (le_max_left t (5 / 4))).trans_lt (h _ (le_max_right _ _))
  obtain ⟨k, hk, hk', hk1, hk2⟩ := exists_contDiff_deriv_pos_of_le (a := -5 / 4) (b := -1)
    (f₀ := fun t => -3 / 2 - (4 * t)⁻¹) (f₁ := f) (U₀ := Iio 0) (U₁ := univ) (by norm_num)
    isOpen_Iio isOpen_univ (Iic_subset_Iio.2 (by norm_num)) (subset_univ _)
    (fun t ht => (hc t (ne_of_lt ht) _).contDiffWithinAt) hf.contDiffOn
    (fun t ht => hd t (ne_of_lt ht) _) (fun t _ => hf' t) fun t ht => by
      have : (4 * -t)⁻¹ ≤ 1 / 4 := by
        rw [inv_le_comm₀ (by linarith [ht.2]) (by norm_num)]
        linarith [ht.2]
      rw [mul_neg, inv_neg] at this
      rw [hf1 t (by linarith [ht.2])]
      simp only [id]
      linarith [ht.1]
  refine ⟨k, hk, hk', fun t ht => ?_, fun t => abs_lt.2 ⟨?_, ?_⟩⟩
  · rw [hk2 t (abs_le.1 ht).1, hf1 t (abs_le.1 ht).2, id]
  · have h (t : ℝ) (ht : t ≤ -5 / 4) : -(3 / 2) < k t := by
      rw [hk1 t ht]
      have : 0 < (4 * -t)⁻¹ := inv_pos.2 (by linarith)
      rw [mul_neg, inv_neg] at this
      linarith
    exact (h _ (min_le_right t _)).trans_le
      ((strictMono_of_deriv_pos hk').monotone (min_le_left t _))
  · refine ((strictMono_of_deriv_pos hk').monotone (le_max_left t (-1))).trans_lt ?_
    rw [hk2 _ (le_max_right _ _)]
    exact hlt _

end MonotoneInterpolation
