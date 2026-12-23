/-
The chart at the puncture of a bordered diagram of genus two.
-/
import Canon.BorderedFloer.PointedMatchedCircle
import Canon.Lemmas.BorderedFloer.GenusTwo.Curves

/-!
# The chart at the puncture of a diagram of genus two

Near the branch point zero a square root of the coordinate is a chart, in which the arcs are rays.

## Main definitions

* `BorderedFloer.GenusTwo.oppositeCircle`: the pointed matched circle with opposite points matched.
* `BorderedFloer.GenusTwo.endMap`: the inverse of the chart.
* `BorderedFloer.GenusTwo.endAngle`: the angles of the ends of the arcs.

## Main results

* `BorderedFloer.GenusTwo.endMap_mem_range_arc_iff`: the arcs are rays.
-/

open Set Filter FloerAnalysis.Diag.Hyperelliptic Complex HeegaardFloer Metric
open scoped Topology Manifold Real

noncomputable section

namespace BorderedFloer.GenusTwo

/-- The pointed matched circle in which opposite points are matched. -/
def oppositeCircle : PointedMatchedCircle 2 where
  matching := ![0, 1, 2, 3, 0, 1, 2, 3]
  card_fiber := by decide
  connected p q := by
    have h : ∀ p q, ∃ j : Fin 8,
        (surgeryNext ![(0 : Fin 4), 1, 2, 3, 0, 1, 2, 3])^[(j : ℕ)] p = q := by
      decide +kernel
    obtain ⟨j, hj⟩ := h p q
    exact ⟨j, hj⟩

theorem matching_castAdd (i : Fin 4) : oppositeCircle.matching (Fin.castAdd 4 i) = i := by
  fin_cases i <;> rfl

theorem norm_pole_lt (j : Fin 5) : ‖pole j‖ < 26 := by
  have h : mark j ≤ 25 := (strictMono_mark.monotone (Fin.le_last j)).trans_eq mark_eq.2.2.2.2
  rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, normSq_apply, pole_re, pole_im]
  nlinarith [mark_nonneg j]

theorem lt_norm_tip (j : Fin 5) : 1 / 26 < ‖tip j‖ := by
  rw [tip, norm_inv, one_div]
  exact inv_strictAnti₀ (norm_pos_iff.2 (pole_ne_zero j)) (norm_pole_lt j)

/-- The inverse of the chart at the puncture. -/
def endMap (z : ℂ) : Surf :=
  pt ((z / 10) ^ 2) (-(8 / 13 * (z / 10 * ∏ j, csqrt (1 - pole j * (z / 10) ^ 2))))

theorem endMap_sq (z : ℂ) :
    (-(8 / 13 * (z / 10 * ∏ j, csqrt (1 - pole j * (z / 10) ^ 2)))) ^ 2 = poly ((z / 10) ^ 2) := by
  rw [neg_sq, mul_pow, mul_pow, prod_csqrt_sq, poly]

theorem norm_div_sq_lt {z : ℂ} (hz : z ∈ ball 0 1) : ‖(z / 10) ^ 2‖ < 1 / 100 := by
  rw [mem_ball_zero_iff] at hz
  rw [norm_pow, norm_div, Complex.norm_ofNat, div_pow]
  nlinarith [norm_nonneg z]

/-- Near zero the factors of the polynomial are near one. -/
theorem one_sub_mem_slitPlane_of_lt {v : ℂ} (hv : ‖v‖ < 1 / 100) (j : Fin 5) :
    1 - pole j * v ∈ slitPlane := by
  rw [sub_eq_add_neg]
  refine mem_slitPlane_of_norm_lt_one ?_
  rw [norm_neg, norm_mul]
  nlinarith [norm_pole_lt j, norm_nonneg (pole j), norm_nonneg v]

theorem mdifferentiableOn_endMap : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) endMap (ball 0 1) := by
  refine mdifferentiableOn_pt isOpen_ball (by fun_prop) (fun z hz => ?_) fun z _ => endMap_sq z
  refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.neg
    ((DifferentiableAt.mul (by fun_prop) (DifferentiableAt.fun_finsetProd fun j _ => ?_)).const_mul
      _))
  exact DifferentiableAt.comp z (differentiableAt_csqrt
    (one_sub_mem_slitPlane_of_lt (norm_div_sq_lt hz) j)) (by fun_prop)

theorem injOn_endMap : InjOn endMap (ball 0 1) := by
  intro z hz w hw e
  obtain ⟨e1, e2⟩ := (pt_eq_pt_iff (endMap_sq z) (endMap_sq w)).1 e
  rw [e1] at e2
  have hP : ∏ j, csqrt (1 - pole j * (w / 10) ^ 2) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ =>
    csqrt_eq_zero_iff.not.2 (slitPlane_ne_zero (one_sub_mem_slitPlane_of_lt (norm_div_sq_lt hw) j))
  have := mul_right_cancel₀ hP (mul_left_cancel₀ (by norm_num) (neg_injective e2))
  linear_combination 10 * this

/-- The argument of a point of the upper half plane. -/
theorem arg_eq_sub_arctan {w : ℂ} (h : 0 < w.im) : w.arg = π / 2 - Real.arctan (w.re / w.im) := by
  have h1 := Real.neg_pi_div_two_lt_arctan (w.re / w.im)
  have h2 := Real.arctan_lt_pi_div_two (w.re / w.im)
  have h0 : 0 < √(1 + (w.re / w.im) ^ 2) := Real.sqrt_pos.2 (by positivity)
  have e := arg_mul_cos_add_sin_mul_I (mul_pos h h0)
    (θ := π / 2 - Real.arctan (w.re / w.im)) ⟨by linarith [Real.pi_pos], by linarith⟩
  rw [← e, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
    Real.sin_arctan, Real.cos_arctan]
  congr 1
  refine Complex.ext ?_ ?_
  · rw [re_ofReal_mul, add_re, ofReal_re, re_ofReal_mul, I_re]
    field_simp
    ring
  · rw [im_ofReal_mul, add_im, ofReal_im, im_ofReal_mul, I_im]
    field_simp
    ring

theorem arg_tip (j : Fin 5) : (tip j).arg = π / 2 - Real.arctan (mark j) := by
  obtain ⟨h1, h2⟩ := tip_re_im j
  have h0 : (0 : ℝ) < 1 + mark j ^ 2 := by positivity
  rw [arg_eq_sub_arctan (h2 ▸ div_pos one_pos h0), h1, h2, div_div_div_cancel_right₀ h0.ne',
    div_one]

theorem strictAnti_arg_tip : StrictAnti fun j => (tip j).arg := fun a b h => by
  show (tip b).arg < (tip a).arg
  rw [arg_tip, arg_tip]
  exact sub_lt_sub_left (Real.arctan_strictMono (strictMono_mark h)) _

theorem arg_tip_mem (j : Fin 5) : (tip j).arg ∈ Ioc 0 (π / 2) := by
  rw [arg_tip]
  exact ⟨sub_pos.2 (Real.arctan_lt_pi_div_two _), sub_le_self _
    ((Real.arctan_nonneg).2 (mark_nonneg j))⟩

/-- The angles of the ends of the arcs. -/
def endAngle (q : Fin (4 * 2)) : ℝ :=
  (tip (oppositeCircle.matching q).castSucc).arg / 2 - if (q : ℕ) < 4 then π else 2 * π

theorem endAngle_castAdd (i : Fin 4) :
    endAngle (Fin.castAdd 4 i) = (tip i.castSucc).arg / 2 - π := by
  have hlt : ((Fin.castAdd 4 i : Fin (4 + 4)) : ℕ) < 4 := i.isLt
  rw [endAngle, matching_castAdd, if_pos hlt]

theorem strictAnti_endAngle : StrictAnti endAngle := by
  refine Fin.strictAnti_iff_succ_lt.2 fun q => ?_
  have hlt : ∀ {i j : Fin 5}, i < j → (tip j).arg / 2 < (tip i).arg / 2 := fun h =>
    div_lt_div_of_pos_right (strictAnti_arg_tip h) two_pos
  have h0 := arg_tip_mem 0
  have h3 := arg_tip_mem 3
  have hπ := Real.pi_pos
  fin_cases q
  · exact sub_lt_sub_right (hlt (show (0 : Fin 5) < 1 by decide)) _
  · exact sub_lt_sub_right (hlt (show (1 : Fin 5) < 2 by decide)) _
  · exact sub_lt_sub_right (hlt (show (2 : Fin 5) < 3 by decide)) _
  · show (tip 0).arg / 2 - 2 * π < (tip 3).arg / 2 - π
    linarith [h0.2, h3.1]
  · exact sub_lt_sub_right (hlt (show (0 : Fin 5) < 1 by decide)) _
  · exact sub_lt_sub_right (hlt (show (1 : Fin 5) < 2 by decide)) _
  · exact sub_lt_sub_right (hlt (show (2 : Fin 5) < 3 by decide)) _

theorem endAngle_mem (q : Fin (4 * 2)) : endAngle q ∈ Ioo (-(2 * π)) 0 := by
  have h := arg_tip_mem (oppositeCircle.matching q).castSucc
  have hπ := Real.pi_pos
  rw [endAngle]
  split_ifs <;> constructor <;> linarith [h.1, h.2]

theorem exp_endAngle (q : Fin (4 * 2)) : exp (endAngle q * I) = (if (q : ℕ) < 4 then -1 else 1) *
    exp (((tip (oppositeCircle.matching q).castSucc).arg / 2 : ℝ) * I) := by
  rw [endAngle, ofReal_sub, sub_mul, exp_sub]
  split_ifs
  · rw [exp_pi_mul_I, div_neg, div_one, neg_one_mul]
  · rw [ofReal_mul, ofReal_ofNat, exp_two_pi_mul_I, div_one, one_mul]

/-- **The arcs are rays** in the chart. -/
theorem endMap_mem_range_arc_iff (i : Fin 4) {z : ℂ} (hz : z ∈ ball 0 1) :
    endMap z ∈ range (arc i) ↔
      z = 0 ∨ ∃ q, oppositeCircle.matching q = i ∧ z = ‖z‖ * exp (endAngle q * I) := by
  have hsq : exp (((tip i.castSucc).arg / 2 : ℝ) * I) ^ 2 = exp ((tip i.castSucc).arg * I) := by
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  refine (mem_arc_iff (endMap_sq z)).trans ⟨?_, ?_⟩
  · rintro ⟨x, hx, e⟩
    have e1 : (‖z‖ : ℂ) ^ 2 = 100 * x * ‖tip i.castSucc‖ := by
      have := congrArg norm e
      rw [norm_pow, norm_div, Complex.norm_ofNat, norm_mul, norm_real, Real.norm_of_nonneg hx.1]
        at this
      have h' : ‖z‖ ^ 2 = 100 * x * ‖tip i.castSucc‖ := by linarith
      exact_mod_cast h'
    have e2 : z ^ 2 = (‖z‖ * exp (((tip i.castSucc).arg / 2 : ℝ) * I)) ^ 2 := by
      rw [mul_pow, hsq, e1]
      linear_combination 100 * e + 100 * x * (norm_mul_exp_arg_mul_I (tip i.castSucc)).symm
    refine Or.inr ?_
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e2 with e3 | e3
    · have hq : oppositeCircle.matching (Fin.natAdd 4 i) = i := by fin_cases i <;> rfl
      refine ⟨Fin.natAdd 4 i, hq, ?_⟩
      rwa [exp_endAngle, hq, if_neg (by simp), one_mul]
    · refine ⟨Fin.castAdd 4 i, matching_castAdd i, ?_⟩
      have hlt : ((Fin.castAdd 4 i : Fin (4 + 4)) : ℕ) < 4 := i.isLt
      rwa [exp_endAngle, matching_castAdd, if_pos hlt, neg_one_mul, mul_neg]
  · rintro (rfl | ⟨q, rfl, e⟩)
    · exact ⟨0, by simp, by simp⟩
    · have ht := lt_norm_tip (oppositeCircle.matching q).castSucc
      have ht0 : (‖tip (oppositeCircle.matching q).castSucc‖ : ℂ) ≠ 0 :=
        ofReal_ne_zero.2 (by linarith)
      have h1 : z ^ 2 = ‖z‖ ^ 2 * exp ((tip (oppositeCircle.matching q).castSucc).arg * I) := by
        conv_lhs => rw [e, exp_endAngle, mul_pow, mul_pow, hsq]
        split_ifs <;> ring
      rw [mem_ball_zero_iff] at hz
      refine ⟨‖z‖ ^ 2 / (100 * ‖tip (oppositeCircle.matching q).castSucc‖), ⟨by positivity, ?_⟩, ?_⟩
      · rw [div_le_one (by positivity)]
        nlinarith [norm_nonneg z]
      · rw [div_pow, h1, ofReal_div, div_mul_eq_mul_div, eq_div_iff (by simpa using ht0)]
        push_cast
        linear_combination ‖z‖ ^ 2 *
          norm_mul_exp_arg_mul_I (tip (oppositeCircle.matching q).castSucc)

/-- The circles stay away from the puncture. -/
theorem endMap_notMem_range_beta (j : Fin 2) {z : ℂ} (hz : z ∈ ball 0 1) :
    endMap z ∉ range (beta j) := fun h => by
  have h1 := chordLine_of_mem_beta (endMap_sq z) h
  have h2 := norm_div_sq_lt hz
  have h3 := (le_abs_self _).trans (abs_re_le_norm ((z / 10) ^ 2))
  have h4 := (le_abs_self _).trans (abs_im_le_norm ((z / 10) ^ 2))
  obtain ⟨m0, m1, -, m3, m4⟩ := mark_eq
  fin_cases j
  · replace h1 : chordLine 0 4 ((z / 10) ^ 2) = 0 := h1
    rw [chordLine, m0, m4] at h1
    linarith
  · replace h1 : chordLine 1 3 ((z / 10) ^ 2) = 0 := h1
    rw [chordLine, m1, m3] at h1
    linarith

end BorderedFloer.GenusTwo

end
