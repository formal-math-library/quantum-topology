import Canon.Lemmas.EichlerIntegral.HalfWeight

/-!
# The half-weight factor as a boundary value and as a principal power

In the open lower half plane the factor is the principal power `(c z + d) ^ (-1/2)`; on the real
axis it is its boundary value, which differs by a sign from the principal power exactly when
`0 < c` and `c x + d < 0`.

## Main results

* `EichlerIntegral.tendsto_cpow_halfWeight`
* `EichlerIntegral.halfWeight_ofReal`
-/

noncomputable section

open Complex Filter Topology
open scoped MatrixGroups

namespace EichlerIntegral

/-- A positive real factor comes out of the inverse square root. -/
theorem cpow_neg_half_ofReal_mul {r : ℝ} (hr : 0 < r) {c : ℂ} (hc : c ≠ 0) :
    ((r : ℂ) * c) ^ (-(1 / 2 : ℂ)) = (r : ℂ) ^ (-(1 / 2 : ℂ)) * c ^ (-(1 / 2 : ℂ)) := by
  rw [cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hr.ne') hc),
    cpow_def_of_ne_zero (ofReal_ne_zero.2 hr.ne'), cpow_def_of_ne_zero hc,
    log_ofReal_mul hr hc, ofReal_log hr.le, ← Complex.exp_add]
  ring_nf

/-- Multiplication by a unit `e` that does not move the argument across the cut. -/
theorem exp_mul_cpow_neg_half {e w : ℂ} (hw : w ≠ 0) {θ : ℝ} (he : e = cexp (θ * I))
    (h : w.arg + θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    cexp ((θ / 2 : ℝ) * I) * (e * w) ^ (-(1 / 2 : ℂ)) = w ^ (-(1 / 2 : ℂ)) := by
  have hlog : log (e * w) = log w + θ * I := by
    have hew : e * w = cexp (log w + θ * I) := by
      rw [Complex.exp_add, exp_log hw, he, mul_comm]
    rw [hew, log_exp] <;> simp only [add_im, log_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im,
      I_re, mul_zero, add_zero]
    · exact h.1
    · exact h.2
  rw [cpow_def_of_ne_zero (mul_ne_zero (he ▸ Complex.exp_ne_zero _) hw), hlog,
    cpow_def_of_ne_zero hw, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- In the open lower half plane the factor is the principal power. -/
theorem halfWeight_of_im_neg (γ : SL(2, ℤ)) {z : ℂ} (hz : z.im < 0) :
    halfWeight γ z = moebDen γ z ^ (-(1 / 2 : ℂ)) := by
  have hπ := Real.pi_pos
  rcases lt_trichotomy (γ 1 0) 0 with hc | hc | hc
  · have him : 0 < (moebDen γ z).im := by
      rw [im_moebDen]
      exact mul_pos_of_neg_of_neg (Int.cast_lt_zero.2 hc) hz
    have hw : moebDen γ z ≠ 0 := fun h => by simp [h] at him
    have h1 := exp_mul_cpow_neg_half hw (e := -I) (θ := -(Real.pi / 2)) (by
      push_cast; rw [neg_mul, Complex.exp_neg, exp_pi_div_two_mul_I, inv_I])
      ⟨by linarith [arg_nonneg_iff.2 him.le], by linarith [arg_le_pi (moebDen γ z)]⟩
    rw [halfWeight, if_neg hc.not_gt, if_pos hc, ← neg_mul, ← h1]
    congr 2 <;> push_cast <;> ring
  · rw [halfWeight, hc, if_neg (lt_irrefl _), if_neg (lt_irrefl _)]
  · have him : (moebDen γ z).im < 0 := by
      rw [im_moebDen]
      exact mul_neg_of_pos_of_neg (Int.cast_pos.2 hc) hz
    have hw : moebDen γ z ≠ 0 := fun h => by simp [h] at him
    have h1 := exp_mul_cpow_neg_half hw (e := I) (θ := Real.pi / 2) (by
      push_cast; rw [exp_pi_div_two_mul_I])
      ⟨by linarith [neg_pi_lt_arg (moebDen γ z)], by linarith [arg_neg_iff.2 him]⟩
    rw [halfWeight, if_pos hc, ← h1]
    congr 2
    push_cast
    ring

/-- The factor on the real axis is the limit of the principal power from below. -/
theorem tendsto_cpow_halfWeight (γ : SL(2, ℤ)) {x : ℝ} (h : moebDen γ x ≠ 0) :
    Tendsto (fun y : ℝ => moebDen γ ((x : ℂ) + y * I) ^ (-(1 / 2 : ℂ))) (𝓝[<] 0)
      (𝓝 (halfWeight γ x)) := by
  have h' : moebDen γ (x : ℂ) ≠ 0 := by rw [← moebDen_ofReal]; exact ofReal_ne_zero.2 h
  have hlim : Tendsto (fun y : ℝ => (x : ℂ) + y * I) (𝓝[<] 0) (𝓝 (x : ℂ)) :=
    ((by fun_prop : Continuous fun y : ℝ => (x : ℂ) + y * I).tendsto' 0 _ (by simp)).mono_left
      nhdsWithin_le_nhds
  refine ((analyticAt_halfWeight γ (by simp) h').continuousAt.tendsto.comp hlim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0)
  exact halfWeight_of_im_neg γ (by simpa using hy)

/-- The factor on the real axis as a principal power. -/
theorem halfWeight_ofReal (γ : SL(2, ℤ)) {x : ℝ} (h : moebDen γ x ≠ 0) :
    halfWeight γ x = (if 0 < γ 1 0 ∧ moebDen γ x < 0 then -1 else 1) *
      moebDen γ (x : ℂ) ^ (-(1 / 2 : ℂ)) := by
  have hπ := Real.pi_pos
  rw [← moebDen_ofReal]
  rcases lt_trichotomy (γ 1 0) 0 with hc | hc | hc
  · rw [if_neg fun h => hc.not_gt h.1, one_mul, halfWeight, if_neg hc.not_gt, if_pos hc,
      ← moebDen_ofReal, ← neg_mul]
    have harg : 0 ≤ ((moebDen γ x : ℝ) : ℂ).arg := arg_nonneg_iff.2 (by simp)
    have h1 := exp_mul_cpow_neg_half (ofReal_ne_zero.2 h) (e := -I) (θ := -(Real.pi / 2)) (by
      push_cast; rw [neg_mul, Complex.exp_neg, exp_pi_div_two_mul_I, inv_I])
      ⟨by linarith, by linarith [arg_le_pi ((moebDen γ x : ℝ) : ℂ)]⟩
    rw [← h1]
    congr 2 <;> push_cast <;> ring
  · rw [halfWeight, hc, if_neg (lt_irrefl _), if_neg (lt_irrefl _),
      if_neg fun h => lt_irrefl _ h.1, one_mul, ← moebDen_ofReal]
  · have hθ : cexp (Real.pi / 4 * I) = cexp ((Real.pi / 2 / 2 : ℝ) * I) := by
      push_cast; ring_nf
    have hI : I = cexp ((Real.pi / 2 : ℝ) * I) := by push_cast; rw [exp_pi_div_two_mul_I]
    rw [halfWeight, if_pos hc, ← moebDen_ofReal]
    rcases lt_or_gt_of_ne h with hneg | hpos
    · rw [if_pos ⟨hc, hneg⟩]
      have hn : 0 < -moebDen γ x := neg_pos.2 hneg
      rw [show ((moebDen γ x : ℝ) : ℂ) = ((-moebDen γ x : ℝ) : ℂ) * -1 by push_cast; ring,
        mul_comm I, mul_assoc, cpow_neg_half_ofReal_mul hn (mul_ne_zero (by norm_num) I_ne_zero),
        cpow_neg_half_ofReal_mul hn (by norm_num : (-1 : ℂ) ≠ 0), neg_one_mul I,
        cpow_def_of_ne_zero (neg_ne_zero.2 I_ne_zero), log_neg_I,
        cpow_def_of_ne_zero (by norm_num : (-1 : ℂ) ≠ 0), log_neg_one, mul_left_comm,
        mul_left_comm (-1 : ℂ), ← Complex.exp_add]
      congr 1
      rw [neg_one_mul, ← neg_eq_iff_eq_neg, ← neg_one_mul, ← exp_pi_mul_I, ← Complex.exp_add,
        exp_eq_exp_iff_exists_int]
      exact ⟨1, by push_cast; ring⟩
    · rw [if_neg fun h => hpos.not_gt h.2, one_mul, hθ]
      refine exp_mul_cpow_neg_half (ofReal_ne_zero.2 h) hI ?_
      rw [arg_ofReal_of_nonneg hpos.le]
      exact ⟨by linarith, by linarith⟩

end EichlerIntegral
