/-
A narrow closed curve with two kinks and a middle lobe: explicit plane diagrams in which a kink
and a bigon share a crossing.
-/
import Canon.Diagram.PlaneMoves
import Canon.Lemmas.Diagram.WitnessKink

/-!
# The narrow curve with three lobes

The diagrams `Diagram.Witness.lobeDiagram a b r₁ r₂` are the kinked circles of
`Canon.Lemmas.Diagram.WitnessKink` made narrower by the factor `29/112`: the ellipse
`t ↦ (29/112 · cos t, sin t)` with a kink at the top (`a = true`), at the bottom (`b = true`) or
both.  With both kinks the curve has three lobes in a column; the top and the bottom lobe are the
loops of the kinks, and the middle lobe is a bigon between the two crossings `(0, 1/2)` and
`(0, -1/2)`.  So a first Reidemeister move removes a kink and a second Reidemeister move removes
the middle lobe, and the two moves share a crossing.

* The closed disc with centre `(0, 15/4)` and radius `421/112` contains of each of these curves
  exactly the arc `[0, π]`, on which the top kink lies
  (`Diagram.Witness.addsKink_lobeDiagram`).
* The closed disc with centre `(0, 0)` and radius `421/700` contains of the curve with two kinks
  exactly the arcs `[-lobeArc, lobeArc]` and `[π - lobeArc, π + lobeArc]`, which bound the middle
  lobe; `Diagram.Witness.flatDiagram` is the curve with these two arcs pulled apart, a curve
  without double points (`Diagram.Witness.addsBigon_flatDiagram_right`,
  `Diagram.Witness.addsBigon_flatDiagram_left`).
-/

open scoped ContDiff Topology

noncomputable section

namespace Diagram

namespace Witness

/-! ### Arcs of the circle -/

/-- A point of the circle lies on the closed upper half exactly if its sine is not negative. -/
theorem exists_mem_Icc_zero_pi_iff (u : ℝ) :
    (∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc 0 Real.pi) ↔ 0 ≤ Real.sin u := by
  have h := exists_int_add_mem_Icc_iff (α := Real.pi / 2) (u := u - Real.pi / 2)
    (by positivity) (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_two, Real.cos_sub_pi_div_two] at h
  rw [← h]
  exact exists_congr fun k =>
    ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩

/-- A point of the circle lies on the open upper half exactly if its sine is positive. -/
theorem exists_mem_Ioo_zero_pi_iff (u : ℝ) :
    (∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo 0 Real.pi) ↔ 0 < Real.sin u := by
  have h := exists_int_add_mem_Ioo_iff (α := Real.pi / 2) (u := u - Real.pi / 2)
    (by positivity) (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_two, Real.cos_sub_pi_div_two] at h
  rw [← h]
  exact exists_congr fun k =>
    ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩

/-- Half the length of the two arcs which bound the middle lobe: the arcs are
`[-lobeArc, lobeArc]` and `[π - lobeArc, π + lobeArc]`, the parameters whose sine is at most
`3/5` in absolute value. -/
def lobeArc : ℝ := Real.arccos (4 / 5)

/-- The cosine of the half-length of the arcs. -/
theorem cos_lobeArc : Real.cos lobeArc = 4 / 5 :=
  Real.cos_arccos (by norm_num) (by norm_num)

/-- The half-length of the arcs is positive. -/
theorem lobeArc_pos : 0 < lobeArc :=
  Real.arccos_pos.2 (by norm_num)

/-- The half-length of the arcs is less than a quarter of the circle. -/
theorem lobeArc_lt : lobeArc < Real.pi / 2 :=
  Real.arccos_lt_pi_div_two.2 (by norm_num)

/-- The arcs reach beyond the parameters of the crossings. -/
theorem pi_div_six_lt_lobeArc : Real.pi / 6 < lobeArc := by
  have h3 : (4 / 5 : ℝ) < Real.sqrt 3 / 2 := by
    have h : (8 / 5 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  have h := Real.arccos_lt_arccos (x := 4 / 5) (y := Real.cos (Real.pi / 6)) (by norm_num)
    (by rw [Real.cos_pi_div_six]; exact h3) (Real.cos_le_one _)
  rwa [Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at h

/-- A point of the circle lies on the closed arc on the right exactly if its cosine is at least
`4/5`. -/
theorem exists_mem_Icc_lobeArc_iff (u : ℝ) :
    (∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc (-lobeArc) lobeArc) ↔ 4 / 5 ≤ Real.cos u := by
  rw [exists_int_add_mem_Icc_iff lobeArc_pos.le (by linarith [lobeArc_lt, Real.pi_pos]),
    cos_lobeArc]

/-- A point of the circle lies on the open arc on the right exactly if its cosine is more than
`4/5`. -/
theorem exists_mem_Ioo_lobeArc_iff (u : ℝ) :
    (∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (-lobeArc) lobeArc) ↔ 4 / 5 < Real.cos u := by
  rw [exists_int_add_mem_Ioo_iff lobeArc_pos.le (by linarith [lobeArc_lt, Real.pi_pos]),
    cos_lobeArc]

/-- A point of the circle lies on the closed arc on the left exactly if its cosine is at most
`-4/5`. -/
theorem exists_mem_Icc_pi_lobeArc_iff (u : ℝ) :
    (∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc (Real.pi - lobeArc) (Real.pi + lobeArc)) ↔
      Real.cos u ≤ -4 / 5 := by
  have h := exists_int_add_mem_Icc_iff (α := lobeArc) (u := u - Real.pi) lobeArc_pos.le
    (by linarith [lobeArc_lt, Real.pi_pos])
  rw [cos_lobeArc, Real.cos_sub_pi] at h
  have e : (∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc (Real.pi - lobeArc) (Real.pi + lobeArc)) ↔
      ∃ k : ℤ, u - Real.pi + k * (2 * Real.pi) ∈ Set.Icc (-lobeArc) lobeArc :=
    exists_congr fun k =>
      ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
  rw [e, h]
  constructor <;> intro h' <;> linarith

/-- A point of the circle lies on the open arc on the left exactly if its cosine is less than
`-4/5`. -/
theorem exists_mem_Ioo_pi_lobeArc_iff (u : ℝ) :
    (∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (Real.pi - lobeArc) (Real.pi + lobeArc)) ↔
      Real.cos u < -4 / 5 := by
  have h := exists_int_add_mem_Ioo_iff (α := lobeArc) (u := u - Real.pi) lobeArc_pos.le
    (by linarith [lobeArc_lt, Real.pi_pos])
  rw [cos_lobeArc, Real.cos_sub_pi] at h
  have e : (∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (Real.pi - lobeArc) (Real.pi + lobeArc)) ↔
      ∃ k : ℤ, u - Real.pi + k * (2 * Real.pi) ∈ Set.Ioo (-lobeArc) lobeArc :=
    exists_congr fun k =>
      ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
  rw [e, h]
  constructor <;> intro h' <;> linarith

/-- The sine of a parameter is at most `3/5` in absolute value exactly if its cosine is at least
`4/5` or at most `-4/5`. -/
theorem abs_sin_le_iff (t : ℝ) :
    |Real.sin t| ≤ 3 / 5 ↔ 4 / 5 ≤ Real.cos t ∨ Real.cos t ≤ -4 / 5 := by
  have hsq := Real.sin_sq_add_cos_sq t
  rw [abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hcon
    push Not at hcon
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (by linarith : (0 : ℝ) ≤ Real.sin t + 3 / 5),
      mul_pos (sub_pos.2 hcon.1) (by linarith [hcon.2] : (0 : ℝ) < Real.cos t + 4 / 5)]
  · rintro (h | h) <;> constructor <;> nlinarith

/-- The sine of a parameter is less than `3/5` in absolute value exactly if its cosine is more
than `4/5` or less than `-4/5`. -/
theorem abs_sin_lt_iff (t : ℝ) :
    |Real.sin t| < 3 / 5 ↔ 4 / 5 < Real.cos t ∨ Real.cos t < -4 / 5 := by
  have hsq := Real.sin_sq_add_cos_sq t
  rw [abs_lt]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos (sub_pos.2 h2) (by linarith : (0 : ℝ) < Real.sin t + 3 / 5),
      mul_nonneg (sub_nonneg.2 hcon.1) (by linarith [hcon.2] : (0 : ℝ) ≤ Real.cos t + 4 / 5)]
  · rintro (h | h) <;> constructor <;> nlinarith

/-! ### The two discs -/

/-- The centre of the disc in which the top kink is removed; its radius is `421/112`. -/
def lobeTopCentre : EuclideanSpace ℝ (Fin 2) := !₂[0, 15 / 4]

section Disc

variable {φ : ℝ → ℝ}

/-- A profile curve whose profile is `29/112` on `|w| ≤ 3/10` and at most `29/112` in absolute
value on `[-1, 1]` meets the closed disc with centre `lobeTopCentre` and radius `421/112` exactly
in the points with `sin t ≥ 0`. -/
theorem profCurve_mem_closedBall_top_iff (hφ1 : ∀ w, |w| ≤ 3 / 10 → φ w = 29 / 112)
    (hφ2 : ∀ w ∈ Set.Icc (-1 : ℝ) 1, |φ w| ≤ 29 / 112) (t : ℝ) :
    profCurve φ t ∈ Metric.closedBall lobeTopCentre (421 / 112) ↔ 0 ≤ Real.sin t := by
  rw [profCurve_apply, lobeTopCentre, mk_mem_closedBall_iff (by norm_num)]
  have hsq := Real.sin_sq_add_cos_sq t
  have hs1 := Real.sin_le_one t
  have hs2 := Real.neg_one_le_sin t
  rcases le_or_gt |Real.sin t| (3 / 10) with h | h
  · rw [hφ1 _ h]
    constructor
    · intro h'
      nlinarith [sq_nonneg (Real.sin t)]
    · intro h'
      nlinarith [mul_nonneg h' (sub_nonneg.2 hs1)]
  · have hb := abs_le.1 (hφ2 _ ⟨hs2, hs1⟩)
    have hφsq : φ (Real.sin t) ^ 2 ≤ (29 / 112) ^ 2 := by nlinarith
    have hx2 : (Real.cos t * φ (Real.sin t)) ^ 2 ≤ (29 / 112) ^ 2 * Real.cos t ^ 2 := by
      rw [mul_pow]
      nlinarith [mul_le_mul_of_nonneg_left hφsq (sq_nonneg (Real.cos t))]
    rcases lt_abs.1 h with h3 | h3
    · constructor
      · intro _
        linarith
      · intro _
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.sin t) (sub_nonneg.2 hs1)]
    · constructor
      · intro h'
        nlinarith [sq_nonneg (Real.cos t * φ (Real.sin t)),
          mul_pos (by linarith : (0 : ℝ) < -Real.sin t - 3 / 10)
            (by linarith : (0 : ℝ) < -Real.sin t + 3 / 10 + 15 / 2)]
      · intro h'
        linarith

/-- A profile curve whose profile is `29/112` on `|w| ≤ 3/10` and at most `29/112` in absolute
value on `[-1, 1]` meets the open disc with centre `lobeTopCentre` and radius `421/112` exactly
in the points with `sin t > 0`. -/
theorem profCurve_mem_ball_top_iff (hφ1 : ∀ w, |w| ≤ 3 / 10 → φ w = 29 / 112)
    (hφ2 : ∀ w ∈ Set.Icc (-1 : ℝ) 1, |φ w| ≤ 29 / 112) (t : ℝ) :
    profCurve φ t ∈ Metric.ball lobeTopCentre (421 / 112) ↔ 0 < Real.sin t := by
  rw [profCurve_apply, lobeTopCentre, mk_mem_ball_iff (by norm_num)]
  have hsq := Real.sin_sq_add_cos_sq t
  have hs1 := Real.sin_le_one t
  have hs2 := Real.neg_one_le_sin t
  rcases le_or_gt |Real.sin t| (3 / 10) with h | h
  · rw [hφ1 _ h]
    constructor
    · intro h'
      nlinarith [sq_nonneg (Real.sin t)]
    · intro h'
      nlinarith [mul_nonneg h'.le (sub_nonneg.2 hs1)]
  · have hb := abs_le.1 (hφ2 _ ⟨hs2, hs1⟩)
    have hφsq : φ (Real.sin t) ^ 2 ≤ (29 / 112) ^ 2 := by nlinarith
    have hx2 : (Real.cos t * φ (Real.sin t)) ^ 2 ≤ (29 / 112) ^ 2 * Real.cos t ^ 2 := by
      rw [mul_pow]
      nlinarith [mul_le_mul_of_nonneg_left hφsq (sq_nonneg (Real.cos t))]
    rcases lt_abs.1 h with h3 | h3
    · constructor
      · intro _
        linarith
      · intro _
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.sin t) (sub_nonneg.2 hs1)]
    · constructor
      · intro h'
        nlinarith [sq_nonneg (Real.cos t * φ (Real.sin t)),
          mul_pos (by linarith : (0 : ℝ) < -Real.sin t - 3 / 10)
            (by linarith : (0 : ℝ) < -Real.sin t + 3 / 10 + 15 / 2)]
      · intro h'
        linarith

/-- The squared distance from the origin of a point of a narrow profile curve, compared with the
squared radius `(421/700)²`: the difference is `|sin t| - 3/5` times a positive number.  The
profile is at most `29/112` in absolute value on `|w| ≤ 2/5`, at most `29/560` on
`2/5 ≤ |w| ≤ 23/40`, and it is `29/112 · (1 - 2 |w|)` on `23/40 ≤ |w|`. -/
theorem exists_profCurve_sq_sub_eq (hφ1 : ∀ w, |w| ≤ 2 / 5 → |φ w| ≤ 29 / 112)
    (hφ2 : ∀ w, 2 / 5 ≤ |w| → |w| ≤ 23 / 40 → |φ w| ≤ 29 / 560)
    (hφ3 : ∀ w, 23 / 40 ≤ |w| → φ w = 29 / 112 * (1 - 2 * |w|)) (t : ℝ) :
    ∃ Q : ℝ, 0 < Q ∧
      (Real.cos t * φ (Real.sin t)) ^ 2 + Real.sin t ^ 2 - (421 / 700) ^ 2 =
        (|Real.sin t| - 3 / 5) * Q := by
  have hsq := Real.sin_sq_add_cos_sq t
  have hy0 := abs_nonneg (Real.sin t)
  have hy1 := Real.abs_sin_le_one t
  have hys := sq_abs (Real.sin t)
  have hc : Real.cos t ^ 2 = 1 - |Real.sin t| ^ 2 := by linarith
  have hc1 : Real.cos t ^ 2 ≤ 1 := by nlinarith
  -- a small profile and a small sine give a point inside the disc
  have small : ∀ B Y : ℝ, 0 ≤ B → |φ (Real.sin t)| ≤ B → |Real.sin t| ≤ Y → Y < 3 / 5 →
      B ^ 2 + Y ^ 2 < (421 / 700) ^ 2 →
      ∃ Q : ℝ, 0 < Q ∧
        (Real.cos t * φ (Real.sin t)) ^ 2 + Real.sin t ^ 2 - (421 / 700) ^ 2 =
          (|Real.sin t| - 3 / 5) * Q := by
    intro B Y hB hφ hY hY' hBY
    have hb := abs_le.1 hφ
    have hφsq : φ (Real.sin t) ^ 2 ≤ B ^ 2 := by nlinarith
    have hneg : (Real.cos t * φ (Real.sin t)) ^ 2 + Real.sin t ^ 2 - (421 / 700) ^ 2 < 0 := by
      rw [mul_pow]
      nlinarith [mul_le_mul_of_nonneg_left hφsq (sq_nonneg (Real.cos t)),
        mul_le_mul_of_nonneg_right hc1 (sq_nonneg B),
        mul_nonneg hy0 (sub_nonneg.2 hY), mul_nonneg (sub_nonneg.2 hY) (hy0.trans hY)]
    have hden : |Real.sin t| - 3 / 5 < 0 := by linarith
    exact ⟨_, div_pos_of_neg_of_neg hneg hden, (mul_div_cancel₀ _ hden.ne).symm⟩
  rcases le_or_gt |Real.sin t| (2 / 5) with h | h
  · exact small (29 / 112) (2 / 5) (by norm_num) (hφ1 _ h) h (by norm_num) (by norm_num)
  · rcases le_or_gt |Real.sin t| (23 / 40) with h' | h'
    · exact small (29 / 560) (23 / 40) (by norm_num) (hφ2 _ h.le h') h' (by norm_num)
        (by norm_num)
    · refine ⟨-(841 / 3136) * |Real.sin t| ^ 3 + 841 / 7840 * |Real.sin t| ^ 2 +
        396859 / 313600 * |Real.sin t| + 110011 / 224000, ?_, ?_⟩
      · nlinarith [mul_nonneg hy0 (sub_nonneg.2 hy1), mul_nonneg hy0 hy0,
          mul_nonneg (mul_nonneg hy0 hy0) (sub_nonneg.2 hy1)]
      · rw [hφ3 _ h'.le, mul_pow, hc, ← hys]
        ring

/-- A narrow profile curve as in `exists_profCurve_sq_sub_eq` meets the closed disc with centre
`(0, 0)` and radius `421/700` exactly in the points with `|sin t| ≤ 3/5`. -/
theorem profCurve_mem_closedBall_mid_iff (hφ1 : ∀ w, |w| ≤ 2 / 5 → |φ w| ≤ 29 / 112)
    (hφ2 : ∀ w, 2 / 5 ≤ |w| → |w| ≤ 23 / 40 → |φ w| ≤ 29 / 560)
    (hφ3 : ∀ w, 23 / 40 ≤ |w| → φ w = 29 / 112 * (1 - 2 * |w|)) (t : ℝ) :
    profCurve φ t ∈ Metric.closedBall (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) (421 / 700) ↔
      |Real.sin t| ≤ 3 / 5 := by
  obtain ⟨Q, hQ, hkey⟩ := exists_profCurve_sq_sub_eq hφ1 hφ2 hφ3 t
  rw [profCurve_apply, mk_mem_closedBall_iff (by norm_num)]
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos (sub_pos.2 hcon) hQ]
  · intro h
    nlinarith [mul_nonneg (sub_nonneg.2 h) hQ.le]

/-- A narrow profile curve as in `exists_profCurve_sq_sub_eq` meets the open disc with centre
`(0, 0)` and radius `421/700` exactly in the points with `|sin t| < 3/5`. -/
theorem profCurve_mem_ball_mid_iff (hφ1 : ∀ w, |w| ≤ 2 / 5 → |φ w| ≤ 29 / 112)
    (hφ2 : ∀ w, 2 / 5 ≤ |w| → |w| ≤ 23 / 40 → |φ w| ≤ 29 / 560)
    (hφ3 : ∀ w, 23 / 40 ≤ |w| → φ w = 29 / 112 * (1 - 2 * |w|)) (t : ℝ) :
    profCurve φ t ∈ Metric.ball (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) (421 / 700) ↔
      |Real.sin t| < 3 / 5 := by
  obtain ⟨Q, hQ, hkey⟩ := exists_profCurve_sq_sub_eq hφ1 hφ2 hφ3 t
  rw [profCurve_apply, mk_mem_ball_iff (by norm_num)]
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    nlinarith [mul_nonneg (sub_nonneg.2 hcon) hQ.le]
  · intro h
    nlinarith [mul_pos (sub_pos.2 h) hQ]

end Disc

/-! ### The narrow kinked circles -/

/-- The profile of the narrow circle with a kink at the top if `a` is true and a kink at the
bottom if `b` is true. -/
def lobeProfile (a b : Bool) (w : ℝ) : ℝ := 29 / 112 * kinkProfile a b w

/-- The narrow kink profiles are smooth. -/
theorem contDiff_lobeProfile (a b : Bool) : ContDiff ℝ ∞ (lobeProfile a b) :=
  contDiff_const.mul (contDiff_kinkProfile a b)

/-- A narrow kink profile vanishes at `1/2` if there is a kink at the top, at `-1/2` if there is
a kink at the bottom, and nowhere else. -/
theorem lobeProfile_eq_zero_iff (a b : Bool) {w : ℝ} :
    lobeProfile a b w = 0 ↔ a = true ∧ w = 1 / 2 ∨ b = true ∧ w = -1 / 2 := by
  rw [lobeProfile, mul_eq_zero, kinkProfile_eq_zero_iff]
  norm_num

/-- The derivative of a narrow kink profile. -/
theorem deriv_lobeProfile (a b : Bool) (w : ℝ) :
    deriv (lobeProfile a b) w = 29 / 112 * deriv (kinkProfile a b) w :=
  deriv_const_mul _ ((contDiff_kinkProfile a b).differentiable (by simp)).differentiableAt

/-- At each zero of a narrow kink profile its derivative and the height function do not
vanish. -/
theorem lobeProfile_regular (a b r₁ r₂ : Bool) (w : ℝ) (h : lobeProfile a b w = 0) :
    deriv (lobeProfile a b) w ≠ 0 ∧ kinkHeight r₁ r₂ w ≠ 0 := by
  have h' : kinkProfile a b w = 0 := by
    rcases mul_eq_zero.1 h with h | h
    · norm_num at h
    · exact h
  obtain ⟨h1, h2⟩ := kinkProfile_regular a b r₁ r₂ w h'
  exact ⟨by rw [deriv_lobeProfile]; exact mul_ne_zero (by norm_num) h1, h2⟩

/-- A narrow kink profile is `29/112` on `|w| ≤ 3/10`. -/
theorem lobeProfile_of_abs_le (a b : Bool) {w : ℝ} (h : |w| ≤ 3 / 10) :
    lobeProfile a b w = 29 / 112 := by
  rw [lobeProfile, kinkProfile_of_abs_le a b h, mul_one]

/-- A narrow kink profile is at most `29/112` in absolute value on `[-1, 1]`. -/
theorem abs_lobeProfile_le (a b : Bool) {w : ℝ} (h : w ∈ Set.Icc (-1 : ℝ) 1) :
    |lobeProfile a b w| ≤ 29 / 112 := by
  rw [lobeProfile, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 29 / 112)]
  exact mul_le_of_le_one_right (by norm_num) (abs_kinkProfile_le_one a b h)

/-- Below `3/10` the kink at the top does not change the profile. -/
theorem lobeProfile_true_eq_false (b : Bool) {w : ℝ} (h : w ≤ 3 / 10) :
    lobeProfile true b w = lobeProfile false b w := by
  simp [lobeProfile, kinkProfile, kinkFactor_of_le h]

/-- The profile with two kinks is `29/112 · (1 - 2 |w|)` on `2/5 ≤ |w|`. -/
theorem lobeProfile_true_true_of_ge {w : ℝ} (h : 2 / 5 ≤ |w|) :
    lobeProfile true true w = 29 / 112 * (1 - 2 * |w|) := by
  rcases le_abs.1 h with h1 | h1
  · have e1 : kinkFactor w = 1 - 2 * w := kinkFactor_of_ge h1
    have e2 : kinkFactor (-w) = 1 := kinkFactor_of_le (by linarith)
    simp [lobeProfile, kinkProfile, e1, e2, abs_of_nonneg (by linarith : (0 : ℝ) ≤ w)]
  · have e1 : kinkFactor w = 1 := kinkFactor_of_le (by linarith)
    have e2 : kinkFactor (-w) = 1 - 2 * -w := kinkFactor_of_ge h1
    simp [lobeProfile, kinkProfile, e1, e2, abs_of_nonpos (by linarith : w ≤ (0 : ℝ))]

/-- The narrow circle with a kink at the top if `a` is true and a kink at the bottom if `b` is
true: the curve `t ↦ (cos t · lobeProfile a b (sin t), sin t)`.  Its crossings are the point
`(0, 1/2)`, passed at the parameters `π/6` and `5π/6`, if `a` is true, and the point `(0, -1/2)`,
passed at `-5π/6` and `-π/6`, if `b` is true.  At the top crossing the branch on the right passes
over exactly if `r₁` is true; at the bottom crossing the branch on the right passes over exactly
if `r₂` is true. -/
def lobeDiagram (a b r₁ r₂ : Bool) : PlaneDiagram 1 :=
  profDiagram (lobeProfile a b) (kinkHeight r₁ r₂) (contDiff_lobeProfile a b)
    (by rw [Ne, lobeProfile_eq_zero_iff]; norm_num)
    (by rw [Ne, lobeProfile_eq_zero_iff]; norm_num)
    (lobeProfile_regular a b r₁ r₂)

section

variable (a b r₁ r₂ : Bool) (i j : Fin 1)

/-- The curve of a narrow kinked circle. -/
theorem lobeDiagram_apply (t : ℝ) :
    lobeDiagram a b r₁ r₂ i t = !₂[Real.cos t * lobeProfile a b (Real.sin t), Real.sin t] := rfl

/-- The overcrossings of a narrow kinked circle: the branch through `t` is chosen exactly if it
passes the top kink (`sin t = 1/2`) on the side named by `r₁`, or the bottom kink
(`sin t = -1/2`) on the side named by `r₂`. -/
theorem lobeDiagram_isOver_iff (t : ℝ) :
    (lobeDiagram a b r₁ r₂).IsOver i t ↔
      a = true ∧ Real.sin t = 1 / 2 ∧ 0 < Real.cos t * boolSign r₁ ∨
        b = true ∧ Real.sin t = -1 / 2 ∧ 0 < Real.cos t * boolSign r₂ := by
  have e : (lobeDiagram a b r₁ r₂).IsOver i t ↔ lobeProfile a b (Real.sin t) = 0 ∧
      0 < Real.cos t * kinkHeight r₁ r₂ (Real.sin t) := profDiagram_isOver_iff _ _ _ _ _ _ i t
  rw [e, lobeProfile_eq_zero_iff]
  constructor
  · rintro ⟨⟨ha, h⟩ | ⟨hb, h⟩, hpos⟩
    · rw [h, kinkHeight_half] at hpos
      exact Or.inl ⟨ha, h, hpos⟩
    · rw [h, kinkHeight_neg_half] at hpos
      exact Or.inr ⟨hb, h, hpos⟩
  · rintro (⟨ha, h, hpos⟩ | ⟨hb, h, hpos⟩)
    · refine ⟨Or.inl ⟨ha, h⟩, ?_⟩
      rw [h, kinkHeight_half]
      exact hpos
    · refine ⟨Or.inr ⟨hb, h⟩, ?_⟩
      rw [h, kinkHeight_neg_half]
      exact hpos

/-- Two parameters `s < t` of an arc shorter than the whole circle have the same image under a
narrow kinked circle exactly if they have the same sine `1/2` (with a kink at the top) or `-1/2`
(with a kink at the bottom) and opposite cosines. -/
theorem lobeDiagram_eq_iff_of_mem {lo hi s t : ℝ} (hlen : hi - lo < 2 * Real.pi)
    (hs : s ∈ Set.Icc lo hi) (ht : t ∈ Set.Icc lo hi) (hst : s < t) :
    lobeDiagram a b r₁ r₂ i s = lobeDiagram a b r₁ r₂ j t ↔
      Real.sin s = Real.sin t ∧ Real.cos s = -Real.cos t ∧
        (a = true ∧ Real.sin s = 1 / 2 ∨ b = true ∧ Real.sin s = -1 / 2) := by
  have key := profCurve_eq_iff_of_mem (φ := lobeProfile a b) hlen hs ht hst
  have e : lobeDiagram a b r₁ r₂ i s = lobeDiagram a b r₁ r₂ j t ↔
      profCurve (lobeProfile a b) s = profCurve (lobeProfile a b) t := Iff.rfl
  rw [e, key, lobeProfile_eq_zero_iff]

/-- Two points of a narrow kinked circle coincide exactly if the parameters have the same sine
and either the same cosine, or opposite cosines while the sine is that of a kink. -/
theorem lobeDiagram_eq_iff (s t : ℝ) :
    lobeDiagram a b r₁ r₂ i s = lobeDiagram a b r₁ r₂ j t ↔
      Real.sin s = Real.sin t ∧ (Real.cos s = Real.cos t ∨ Real.cos s = -Real.cos t ∧
        (a = true ∧ Real.sin s = 1 / 2 ∨ b = true ∧ Real.sin s = -1 / 2)) := by
  have e : lobeDiagram a b r₁ r₂ i s = lobeDiagram a b r₁ r₂ j t ↔
      profCurve (lobeProfile a b) s = profCurve (lobeProfile a b) t := Iff.rfl
  rw [e, profCurve_eq_iff, lobeProfile_eq_zero_iff]

/-- Each narrow kinked circle meets the closed disc with centre `lobeTopCentre` and radius
`421/112` exactly in the closed arc `[0, π]`, and the open disc exactly in the open arc. -/
theorem lobeDiagram_meetsDisc_top :
    (lobeDiagram a b r₁ r₂).MeetsDisc lobeTopCentre (421 / 112)
      (PlaneDiagram.OnArc 0 0 Real.pi) (PlaneDiagram.InArc 0 0 Real.pi) := by
  refine ⟨fun j u => ?_, fun j u => ?_⟩
  · have h := profCurve_mem_closedBall_top_iff (φ := lobeProfile a b)
      (fun w => lobeProfile_of_abs_le a b) (fun w => abs_lobeProfile_le a b) u
    rw [← exists_mem_Icc_zero_pi_iff] at h
    exact h.trans ⟨fun h => ⟨Subsingleton.elim _ _, h⟩, fun h => h.2⟩
  · have h := profCurve_mem_ball_top_iff (φ := lobeProfile a b)
      (fun w => lobeProfile_of_abs_le a b) (fun w => abs_lobeProfile_le a b) u
    rw [← exists_mem_Ioo_zero_pi_iff] at h
    exact h.trans ⟨fun h => ⟨Subsingleton.elim _ _, h⟩, fun h => h.2⟩

end

/-- **Removing the top kink.**  The narrow circle with a kink at the top is the narrow circle
without it with a kink added inside the closed disc with centre `lobeTopCentre` and radius
`421/112`, on the arc `[0, π]`; the new crossing is passed at the parameters `π/6 < 5π/6`.  A
kink at the bottom, if there is one, lies outside the disc. -/
theorem addsKink_lobeDiagram (b r₁ r₂ : Bool) :
    PlaneDiagram.AddsKink (lobeDiagram false b r₁ r₂) (lobeDiagram true b r₁ r₂) lobeTopCentre
      (421 / 112) 0 0 Real.pi (Real.pi / 6) (5 * Real.pi / 6) := by
  have hp := Real.pi_pos
  have hlen : Real.pi - 0 < 2 * Real.pi := by linarith
  refine ⟨⟨fun j u hu => ?_, lobeDiagram_meetsDisc_top false b r₁ r₂,
    lobeDiagram_meetsDisc_top true b r₁ r₂⟩, ?_, ?_⟩
  · have hu' : Real.sin u ≤ 0 := by
      by_contra hcon
      exact hu ⟨Subsingleton.elim _ _, (exists_mem_Ioo_zero_pi_iff u).2 (not_le.1 hcon)⟩
    have hφ := lobeProfile_true_eq_false b (w := Real.sin u) (by linarith)
    refine ⟨?_, ?_⟩
    · rw [lobeDiagram_apply, lobeDiagram_apply, hφ]
    · rw [lobeDiagram_isOver_iff, lobeDiagram_isOver_iff]
      constructor
      · rintro (⟨-, h, -⟩ | h)
        · linarith
        · exact Or.inr h
      · rintro (⟨h, -⟩ | h)
        · exact absurd h Bool.false_ne_true
        · exact Or.inr h
  · ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hs, ht, hst, heq⟩
    obtain ⟨-, -, ⟨h, -⟩ | ⟨-, h⟩⟩ :=
      (lobeDiagram_eq_iff_of_mem false b r₁ r₂ 0 0 hlen hs ht hst).1 heq
    · exact Bool.false_ne_true h
    · linarith [Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2]
  · have m1 : Real.pi / 6 ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by positivity, by linarith⟩
    have m2 : 5 * Real.pi / 6 ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by positivity, by linarith⟩
    have hlt : Real.pi / 6 < 5 * Real.pi / 6 := by linarith
    ext p
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨hs, ht, hst, heq⟩
      obtain ⟨h1, h2, ⟨-, h3⟩ | ⟨-, h3⟩⟩ :=
        (lobeDiagram_eq_iff_of_mem true b r₁ r₂ 0 0 hlen hs ht hst).1 heq
      · obtain ⟨e1, e2⟩ := pair_eq_of_sin_eq hlen hs ht m1 m2 hlt hst
          (by rw [Real.sin_pi_div_six, sin_five_pi_div_six])
          (by rw [Real.cos_pi_div_six, cos_five_pi_div_six, neg_neg]) h1 h2
          (by rw [h3, Real.sin_pi_div_six])
        exact Prod.ext e1 e2
      · linarith [Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2]
    · rintro rfl
      exact ⟨m1, m2, hlt, (lobeDiagram_eq_iff_of_mem true b r₁ r₂ 0 0 hlen m1 m2 hlt).2
        ⟨by rw [Real.sin_pi_div_six, sin_five_pi_div_six],
          by rw [Real.cos_pi_div_six, cos_five_pi_div_six, neg_neg],
          Or.inl ⟨rfl, Real.sin_pi_div_six⟩⟩⟩

/-! ### The curve without the middle lobe -/

/-- The profile of the narrow curve with two kinks after its middle lobe is removed: it is
negative everywhere, it is the constant `-29/2240` on `|w| ≤ 21/40`, and it is the profile
`29/112 · (1 - 2 |w|)` of the curve with two kinks on `23/40 ≤ |w|`. -/
def flatProfile (w : ℝ) : ℝ :=
  29 / 112 * (-1 / 20 - (2 * w - 21 / 20) * cut (2 * w - 3 / 4) -
    (-2 * w - 21 / 20) * cut (-2 * w - 3 / 4))

/-- The flat profile is smooth. -/
theorem contDiff_flatProfile : ContDiff ℝ ∞ flatProfile := by
  have h1 : ContDiff ℝ ∞ fun w : ℝ => 2 * w - 3 / 4 :=
    (contDiff_const.mul contDiff_id).sub contDiff_const
  have h2 : ContDiff ℝ ∞ fun w : ℝ => -2 * w - 3 / 4 :=
    (contDiff_const.mul contDiff_id).sub contDiff_const
  have h3 : ContDiff ℝ ∞ fun w : ℝ => 2 * w - 21 / 20 :=
    (contDiff_const.mul contDiff_id).sub contDiff_const
  have h4 : ContDiff ℝ ∞ fun w : ℝ => -2 * w - 21 / 20 :=
    (contDiff_const.mul contDiff_id).sub contDiff_const
  exact contDiff_const.mul
    ((contDiff_const.sub (h3.mul (contDiff_cut.comp h1))).sub (h4.mul (contDiff_cut.comp h2)))

/-- The flat profile is `-29/2240` on `|w| ≤ 21/40`. -/
theorem flatProfile_of_abs_le {w : ℝ} (h : |w| ≤ 21 / 40) : flatProfile w = -29 / 2240 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [flatProfile, cut_of_le (by linarith), cut_of_le (by linarith)]
  ring

/-- The flat profile is `29/112 · (1 - 2 |w|)` on `23/40 ≤ |w|`. -/
theorem flatProfile_of_ge {w : ℝ} (h : 23 / 40 ≤ |w|) :
    flatProfile w = 29 / 112 * (1 - 2 * |w|) := by
  rcases le_abs.1 h with h1 | h1
  · rw [flatProfile, cut_of_ge (by linarith), cut_of_le (by linarith),
      abs_of_nonneg (by linarith)]
    ring
  · rw [flatProfile, cut_of_le (by linarith), cut_of_ge (by linarith),
      abs_of_nonpos (by linarith)]
    ring

/-- The flat profile is at most `-29/2240` everywhere. -/
theorem flatProfile_le (w : ℝ) : flatProfile w ≤ -29 / 2240 := by
  have hc1 := cut_nonneg (2 * w - 3 / 4)
  have hc2 := cut_nonneg (-2 * w - 3 / 4)
  rcases le_or_gt w (21 / 40) with h | h
  · rcases le_or_gt (-21 / 40) w with h' | h'
    · rw [flatProfile_of_abs_le (abs_le.2 ⟨by linarith, h⟩)]
    · rw [flatProfile, cut_of_le (show 2 * w - 3 / 4 ≤ 3 / 10 by linarith)]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -2 * w - 21 / 20) hc2]
  · rw [flatProfile, cut_of_le (show -2 * w - 3 / 4 ≤ 3 / 10 by linarith)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * w - 21 / 20) hc1]

/-- The flat profile vanishes nowhere. -/
theorem flatProfile_ne_zero (w : ℝ) : flatProfile w ≠ 0 := by
  have h := flatProfile_le w
  intro h0
  rw [h0] at h
  norm_num at h

/-- The flat profile is at most `29/560` in absolute value on `|w| ≤ 23/40`. -/
theorem abs_flatProfile_le {w : ℝ} (h : |w| ≤ 23 / 40) : |flatProfile w| ≤ 29 / 560 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hle := flatProfile_le w
  rw [abs_le]
  refine ⟨?_, by linarith⟩
  have hc1 := cut_le_one (2 * w - 3 / 4)
  have hc2 := cut_le_one (-2 * w - 3 / 4)
  have hc1' := cut_nonneg (2 * w - 3 / 4)
  have hc2' := cut_nonneg (-2 * w - 3 / 4)
  rcases le_or_gt w (21 / 40) with h3 | h3
  · rcases le_or_gt (-21 / 40) w with h4 | h4
    · rw [flatProfile_of_abs_le (abs_le.2 ⟨by linarith, h3⟩)]
      norm_num
    · rw [flatProfile, cut_of_le (show 2 * w - 3 / 4 ≤ 3 / 10 by linarith)]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -2 * w - 21 / 20) (sub_nonneg.2 hc2)]
  · rw [flatProfile, cut_of_le (show -2 * w - 3 / 4 ≤ 3 / 10 by linarith)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * w - 21 / 20) (sub_nonneg.2 hc1)]

/-- The narrow curve with two kinks after its middle lobe is removed: the curve
`t ↦ (cos t · flatProfile (sin t), sin t)`, a closed curve without double points which runs up
on the left of the axis and down on its right. -/
def flatDiagram : PlaneDiagram 1 :=
  profDiagram flatProfile (fun _ => 1) contDiff_flatProfile (flatProfile_ne_zero 1)
    (flatProfile_ne_zero (-1)) (fun w h => absurd h (flatProfile_ne_zero w))

/-- The curve without the middle lobe has no double point: two parameters with the same image
are the same point of the circle. -/
theorem flatDiagram_sameParam {i j : Fin 1} {s t : ℝ} (h : flatDiagram i s = flatDiagram j t) :
    SameParam i j s t := by
  by_contra hne
  have h' : profCurve flatProfile s = profCurve flatProfile t := h
  exact flatProfile_ne_zero _ (profCurve_double h' hne).2.2.2

/-- The curve without the middle lobe has no overcrossing. -/
theorem not_isOver_flatDiagram (i : Fin 1) (t : ℝ) : ¬ flatDiagram.IsOver i t := fun h =>
  flatProfile_ne_zero _ ((profDiagram_isOver_iff _ _ _ _ _ _ i t).1 h).1

/-- The hypotheses of the disc lemmas for the profile with two kinks and for the flat profile. -/
theorem lobeProfile_mid :
    (∀ w, |w| ≤ 2 / 5 → |lobeProfile true true w| ≤ 29 / 112) ∧
      (∀ w, 2 / 5 ≤ |w| → |w| ≤ 23 / 40 → |lobeProfile true true w| ≤ 29 / 560) ∧
      ∀ w, 23 / 40 ≤ |w| → lobeProfile true true w = 29 / 112 * (1 - 2 * |w|) := by
  refine ⟨fun w h => ?_, fun w h h' => ?_, fun w h => ?_⟩
  · obtain ⟨h1, h2⟩ := abs_le.1 h
    exact abs_lobeProfile_le true true ⟨by linarith, by linarith⟩
  · rw [lobeProfile_true_true_of_ge h, abs_le]
    constructor <;> linarith
  · exact lobeProfile_true_true_of_ge (by linarith)

/-- The hypotheses of the disc lemmas for the flat profile. -/
theorem flatProfile_mid :
    (∀ w, |w| ≤ 2 / 5 → |flatProfile w| ≤ 29 / 112) ∧
      (∀ w, 2 / 5 ≤ |w| → |w| ≤ 23 / 40 → |flatProfile w| ≤ 29 / 560) ∧
      ∀ w, 23 / 40 ≤ |w| → flatProfile w = 29 / 112 * (1 - 2 * |w|) :=
  ⟨fun w h => (abs_flatProfile_le (by linarith)).trans (by norm_num),
    fun w _ h' => abs_flatProfile_le h', fun w h => flatProfile_of_ge h⟩

/-- A profile curve as in `exists_profCurve_sq_sub_eq` meets the closed disc with centre `(0, 0)`
and radius `421/700` exactly in the two closed arcs which bound the middle lobe, and the open
disc exactly in the two open arcs, in either order of the two arcs. -/
theorem profDiagram_meetsDisc_mid {φ η : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h1 : φ 1 ≠ 0)
    (h2 : φ (-1) ≠ 0) (hz : ∀ w, φ w = 0 → deriv φ w ≠ 0 ∧ η w ≠ 0)
    (hmid : (∀ w, |w| ≤ 2 / 5 → |φ w| ≤ 29 / 112) ∧
      (∀ w, 2 / 5 ≤ |w| → |w| ≤ 23 / 40 → |φ w| ≤ 29 / 560) ∧
      ∀ w, 23 / 40 ≤ |w| → φ w = 29 / 112 * (1 - 2 * |w|)) :
    (profDiagram φ η hφ h1 h2 hz).MeetsDisc !₂[0, 0] (421 / 700)
        (fun k u => PlaneDiagram.OnArc 0 (-lobeArc) lobeArc k u ∨
          PlaneDiagram.OnArc 0 (Real.pi - lobeArc) (Real.pi + lobeArc) k u)
        (fun k u => PlaneDiagram.InArc 0 (-lobeArc) lobeArc k u ∨
          PlaneDiagram.InArc 0 (Real.pi - lobeArc) (Real.pi + lobeArc) k u) ∧
      (profDiagram φ η hφ h1 h2 hz).MeetsDisc !₂[0, 0] (421 / 700)
        (fun k u => PlaneDiagram.OnArc 0 (Real.pi - lobeArc) (Real.pi + lobeArc) k u ∨
          PlaneDiagram.OnArc 0 (-lobeArc) lobeArc k u)
        (fun k u => PlaneDiagram.InArc 0 (Real.pi - lobeArc) (Real.pi + lobeArc) k u ∨
          PlaneDiagram.InArc 0 (-lobeArc) lobeArc k u) := by
  have hc : ∀ (k : Fin 1) (u : ℝ), profDiagram φ η hφ h1 h2 hz k u ∈
      Metric.closedBall (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) (421 / 700) ↔
      PlaneDiagram.OnArc 0 (-lobeArc) lobeArc k u ∨
        PlaneDiagram.OnArc 0 (Real.pi - lobeArc) (Real.pi + lobeArc) k u := by
    intro k u
    have h := profCurve_mem_closedBall_mid_iff hmid.1 hmid.2.1 hmid.2.2 u
    rw [abs_sin_le_iff, ← exists_mem_Icc_lobeArc_iff, ← exists_mem_Icc_pi_lobeArc_iff] at h
    exact h.trans (or_congr ⟨fun h => ⟨Subsingleton.elim _ _, h⟩, fun h => h.2⟩
      ⟨fun h => ⟨Subsingleton.elim _ _, h⟩, fun h => h.2⟩)
  have ho : ∀ (k : Fin 1) (u : ℝ), profDiagram φ η hφ h1 h2 hz k u ∈
      Metric.ball (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) (421 / 700) ↔
      PlaneDiagram.InArc 0 (-lobeArc) lobeArc k u ∨
        PlaneDiagram.InArc 0 (Real.pi - lobeArc) (Real.pi + lobeArc) k u := by
    intro k u
    have h := profCurve_mem_ball_mid_iff hmid.1 hmid.2.1 hmid.2.2 u
    rw [abs_sin_lt_iff, ← exists_mem_Ioo_lobeArc_iff, ← exists_mem_Ioo_pi_lobeArc_iff] at h
    exact h.trans (or_congr ⟨fun h => ⟨Subsingleton.elim _ _, h⟩, fun h => h.2⟩
      ⟨fun h => ⟨Subsingleton.elim _ _, h⟩, fun h => h.2⟩)
  exact ⟨⟨hc, ho⟩, fun k u => (hc k u).trans or_comm, fun k u => (ho k u).trans or_comm⟩

/-- Off the two open arcs the curve with two kinks and the curve without the middle lobe agree,
and neither has an overcrossing there. -/
theorem lobeDiagram_eq_flatDiagram (r₁ r₂ : Bool) (j : Fin 1) {u : ℝ}
    (hu : ¬ (PlaneDiagram.InArc 0 (-lobeArc) lobeArc j u ∨
      PlaneDiagram.InArc 0 (Real.pi - lobeArc) (Real.pi + lobeArc) j u)) :
    lobeDiagram true true r₁ r₂ j u = flatDiagram j u ∧
      ((lobeDiagram true true r₁ r₂).IsOver j u ↔ flatDiagram.IsOver j u) := by
  have hs : 3 / 5 ≤ |Real.sin u| := by
    by_contra hcon
    rw [not_le, abs_sin_lt_iff, ← exists_mem_Ioo_lobeArc_iff, ← exists_mem_Ioo_pi_lobeArc_iff]
      at hcon
    exact hu (hcon.imp (fun h => ⟨Subsingleton.elim _ _, h⟩) fun h => ⟨Subsingleton.elim _ _, h⟩)
  refine ⟨?_, ?_⟩
  · show profCurve (lobeProfile true true) u = profCurve flatProfile u
    rw [profCurve_apply, profCurve_apply, lobeProfile_true_true_of_ge (by linarith),
      flatProfile_of_ge (by linarith)]
  · refine ⟨fun h => ?_, fun h => absurd h (not_isOver_flatDiagram j u)⟩
    exfalso
    rcases (lobeDiagram_isOver_iff true true r₁ r₂ j u).1 h with ⟨-, h', -⟩ | ⟨-, h', -⟩ <;>
      · rw [h'] at hs
        norm_num [abs_of_pos, abs_of_neg] at hs

/-- The arcs which bound the middle lobe: the cosine is positive on the arc on the right and
negative on the arc on the left, and both arcs are shorter than the whole circle. -/
theorem cos_pos_of_mem_lobeArc {s : ℝ} (hs : s ∈ Set.Icc (-lobeArc) lobeArc) :
    0 < Real.cos s :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, lobeArc_lt], by linarith [hs.2, lobeArc_lt]⟩

/-- The cosine is negative on the arc on the left. -/
theorem cos_neg_of_mem_pi_lobeArc {t : ℝ}
    (ht : t ∈ Set.Icc (Real.pi - lobeArc) (Real.pi + lobeArc)) : Real.cos t < 0 :=
  Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [ht.1, lobeArc_lt])
    (by linarith [ht.2, lobeArc_lt])

/-- A parameter of the arc on the right is determined by its sine. -/
theorem eq_of_sin_eq_of_mem_lobeArc {s s' : ℝ} (hs : s ∈ Set.Icc (-lobeArc) lobeArc)
    (hs' : s' ∈ Set.Icc (-lobeArc) lobeArc) (h : Real.sin s = Real.sin s') : s = s' :=
  Real.injOn_sin ⟨by linarith [hs.1, lobeArc_lt], by linarith [hs.2, lobeArc_lt]⟩
    ⟨by linarith [hs'.1, lobeArc_lt], by linarith [hs'.2, lobeArc_lt]⟩ h

/-- A parameter of the arc on the left is determined by its sine. -/
theorem eq_of_sin_eq_of_mem_pi_lobeArc {t t' : ℝ}
    (ht : t ∈ Set.Icc (Real.pi - lobeArc) (Real.pi + lobeArc))
    (ht' : t' ∈ Set.Icc (Real.pi - lobeArc) (Real.pi + lobeArc))
    (h : Real.sin t = Real.sin t') : t = t' := by
  have h1 : Real.pi - t = Real.pi - t' :=
    eq_of_sin_eq_of_mem_lobeArc ⟨by linarith [ht.2], by linarith [ht.1]⟩
      ⟨by linarith [ht'.2], by linarith [ht'.1]⟩ (by rw [Real.sin_pi_sub, Real.sin_pi_sub, h])
  linarith

/-- The sine of `7π/6`. -/
theorem sin_seven_pi_div_six : Real.sin (7 * Real.pi / 6) = -1 / 2 := by
  rw [show 7 * Real.pi / 6 = Real.pi / 6 + Real.pi by ring, Real.sin_add_pi,
    Real.sin_pi_div_six]
  norm_num

/-- The cosine of `7π/6`. -/
theorem cos_seven_pi_div_six : Real.cos (7 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
  rw [show 7 * Real.pi / 6 = Real.pi / 6 + Real.pi by ring, Real.cos_add_pi,
    Real.cos_pi_div_six]

/-- The parameters of the two crossings lie on the arcs which bound the middle lobe. -/
theorem lobe_params_mem :
    -(Real.pi / 6) ∈ Set.Icc (-lobeArc) lobeArc ∧ Real.pi / 6 ∈ Set.Icc (-lobeArc) lobeArc ∧
      5 * Real.pi / 6 ∈ Set.Icc (Real.pi - lobeArc) (Real.pi + lobeArc) ∧
      7 * Real.pi / 6 ∈ Set.Icc (Real.pi - lobeArc) (Real.pi + lobeArc) := by
  have h := pi_div_six_lt_lobeArc
  have hp := Real.pi_pos
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- The arcs which bound the middle lobe of the curve with two kinks meet exactly at the two
crossings: a parameter `s` of the arc on the right and a parameter `t` of the arc on the left
have the same image exactly if `(s, t)` is `(-π/6, 7π/6)` or `(π/6, 5π/6)`. -/
theorem lobeDiagram_eq_iff_of_mem_lobeArc (r₁ r₂ : Bool) {s t : ℝ}
    (hs : s ∈ Set.Icc (-lobeArc) lobeArc)
    (ht : t ∈ Set.Icc (Real.pi - lobeArc) (Real.pi + lobeArc)) :
    lobeDiagram true true r₁ r₂ 0 s = lobeDiagram true true r₁ r₂ 0 t ↔
      s = -(Real.pi / 6) ∧ t = 7 * Real.pi / 6 ∨ s = Real.pi / 6 ∧ t = 5 * Real.pi / 6 := by
  obtain ⟨m1, m2, m3, m4⟩ := lobe_params_mem
  have hcs := cos_pos_of_mem_lobeArc hs
  have hct := cos_neg_of_mem_pi_lobeArc ht
  rw [lobeDiagram_eq_iff]
  constructor
  · rintro ⟨h1, h | ⟨-, ⟨-, h3⟩ | ⟨-, h3⟩⟩⟩
    · linarith
    · right
      exact ⟨eq_of_sin_eq_of_mem_lobeArc hs m2 (by rw [h3, Real.sin_pi_div_six]),
        eq_of_sin_eq_of_mem_pi_lobeArc ht m3 (by rw [← h1, h3, sin_five_pi_div_six])⟩
    · left
      exact ⟨eq_of_sin_eq_of_mem_lobeArc hs m1 (by rw [h3, sin_neg_pi_div_six]),
        eq_of_sin_eq_of_mem_pi_lobeArc ht m4 (by rw [← h1, h3, sin_seven_pi_div_six])⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨by rw [sin_neg_pi_div_six, sin_seven_pi_div_six], Or.inr ⟨?_, Or.inr ⟨rfl, ?_⟩⟩⟩
      · rw [Real.cos_neg, Real.cos_pi_div_six, cos_seven_pi_div_six, neg_neg]
      · exact sin_neg_pi_div_six
    · refine ⟨by rw [Real.sin_pi_div_six, sin_five_pi_div_six], Or.inr ⟨?_, Or.inl ⟨rfl, ?_⟩⟩⟩
      · rw [Real.cos_pi_div_six, cos_five_pi_div_six, neg_neg]
      · exact Real.sin_pi_div_six

/-- The arcs on the right and on the left are shorter than the whole circle. -/
theorem lobeArc_sub_lt :
    lobeArc - -lobeArc < 2 * Real.pi ∧
      Real.pi + lobeArc - (Real.pi - lobeArc) < 2 * Real.pi := by
  have h := lobeArc_lt
  have hp := Real.pi_pos
  constructor <;> linarith

/-- No arc which bounds the middle lobe has a double point, in the curve with two kinks and in
the curve without the middle lobe; and the two arcs of the curve without the middle lobe are
disjoint, in either order. -/
theorem lobe_arcs_simple (r₁ r₂ : Bool) :
    flatDiagram.arcSelfMeet 0 (-lobeArc) lobeArc = ∅ ∧
      flatDiagram.arcSelfMeet 0 (Real.pi - lobeArc) (Real.pi + lobeArc) = ∅ ∧
      flatDiagram.arcMeet 0 (-lobeArc) lobeArc 0 (Real.pi - lobeArc) (Real.pi + lobeArc) = ∅ ∧
      flatDiagram.arcMeet 0 (Real.pi - lobeArc) (Real.pi + lobeArc) 0 (-lobeArc) lobeArc = ∅ ∧
      (lobeDiagram true true r₁ r₂).arcSelfMeet 0 (-lobeArc) lobeArc = ∅ ∧
      (lobeDiagram true true r₁ r₂).arcSelfMeet 0 (Real.pi - lobeArc) (Real.pi + lobeArc) =
        ∅ := by
  obtain ⟨l1, l2⟩ := lobeArc_sub_lt
  have flat : ∀ s t : ℝ, flatDiagram 0 s = flatDiagram 0 t →
      Real.sin s = Real.sin t ∧ Real.cos s = Real.cos t := fun s t h =>
    sin_eq_and_cos_eq_of_sameParam (flatDiagram_sameParam h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hs, ht, hst, heq⟩
    obtain ⟨h1, h2⟩ := flat _ _ heq
    exact hst.ne (eq_of_sin_eq_of_cos_eq_of_mem l1 hs ht h1 h2)
  · ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hs, ht, hst, heq⟩
    obtain ⟨h1, h2⟩ := flat _ _ heq
    exact hst.ne (eq_of_sin_eq_of_cos_eq_of_mem l2 hs ht h1 h2)
  · ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hs, ht, heq⟩
    linarith [(flat _ _ heq).2, cos_pos_of_mem_lobeArc hs, cos_neg_of_mem_pi_lobeArc ht]
  · ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hs, ht, heq⟩
    linarith [(flat _ _ heq).2, cos_pos_of_mem_lobeArc ht, cos_neg_of_mem_pi_lobeArc hs]
  · ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hs, ht, hst, heq⟩
    obtain ⟨-, h2, -⟩ := (lobeDiagram_eq_iff_of_mem true true r₁ r₂ 0 0 l1 hs ht hst).1 heq
    linarith [cos_pos_of_mem_lobeArc hs, cos_pos_of_mem_lobeArc ht]
  · ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hs, ht, hst, heq⟩
    obtain ⟨-, h2, -⟩ := (lobeDiagram_eq_iff_of_mem true true r₁ r₂ 0 0 l2 hs ht hst).1 heq
    linarith [cos_neg_of_mem_pi_lobeArc hs, cos_neg_of_mem_pi_lobeArc ht]

/-- **Removing the middle lobe, the arc on the right above.**  When the branch on the right
passes over at both crossings, the narrow curve with two kinks is the curve without the middle
lobe with its arc `[-lobeArc, lobeArc]` pushed over its arc `[π - lobeArc, π + lobeArc]`, inside
the closed disc with centre `(0, 0)` and radius `421/700`; the two new crossings are passed at
the pairs of parameters `(-π/6, 7π/6)` and `(π/6, 5π/6)`. -/
theorem addsBigon_flatDiagram_right :
    PlaneDiagram.AddsBigon flatDiagram (lobeDiagram true true true true) !₂[0, 0] (421 / 700)
      0 0 (-lobeArc) lobeArc (Real.pi - lobeArc) (Real.pi + lobeArc)
      (-(Real.pi / 6), 7 * Real.pi / 6) (Real.pi / 6, 5 * Real.pi / 6) := by
  obtain ⟨m1, m2, m3, m4⟩ := lobe_params_mem
  obtain ⟨s1, s2, s3, -, s5, s6⟩ := lobe_arcs_simple true true
  have hp := Real.pi_pos
  have h3 := sqrt_three_pos
  refine ⟨⟨fun j u hu => lobeDiagram_eq_flatDiagram true true j hu,
    (profDiagram_meetsDisc_mid _ _ _ _ flatProfile_mid).1,
    (profDiagram_meetsDisc_mid _ _ _ _ lobeProfile_mid).1⟩, s1, s2, s3, s5, s6, ?_, ?_, ?_, ?_⟩
  · ext p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hs, ht, heq⟩
      rcases (lobeDiagram_eq_iff_of_mem_lobeArc true true hs ht).1 heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Or.inl (Prod.ext e1 e2)
      · exact Or.inr (Prod.ext e1 e2)
    · rintro (rfl | rfl)
      · exact ⟨m1, m4, (lobeDiagram_eq_iff_of_mem_lobeArc true true m1 m4).2 (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨m2, m3, (lobeDiagram_eq_iff_of_mem_lobeArc true true m2 m3).2 (Or.inr ⟨rfl, rfl⟩)⟩
  · show -(Real.pi / 6) < Real.pi / 6
    linarith
  · rw [lobeDiagram_isOver_iff, sin_neg_pi_div_six, Real.cos_neg, Real.cos_pi_div_six]
    exact Or.inr ⟨rfl, rfl, by simp only [boolSign, cond_true, mul_one]; positivity⟩
  · rw [lobeDiagram_isOver_iff, Real.sin_pi_div_six, Real.cos_pi_div_six]
    exact Or.inl ⟨rfl, rfl, by simp only [boolSign, cond_true, mul_one]; positivity⟩

/-- **Removing the middle lobe, the arc on the left above.**  When the branch on the left passes
over at both crossings, the narrow curve with two kinks is the curve without the middle lobe with
its arc `[π - lobeArc, π + lobeArc]` pushed over its arc `[-lobeArc, lobeArc]`, inside the closed
disc with centre `(0, 0)` and radius `421/700`; the two new crossings are passed at the pairs of
parameters `(5π/6, π/6)` and `(7π/6, -π/6)`. -/
theorem addsBigon_flatDiagram_left :
    PlaneDiagram.AddsBigon flatDiagram (lobeDiagram true true false false) !₂[0, 0] (421 / 700)
      0 0 (Real.pi - lobeArc) (Real.pi + lobeArc) (-lobeArc) lobeArc
      (5 * Real.pi / 6, Real.pi / 6) (7 * Real.pi / 6, -(Real.pi / 6)) := by
  obtain ⟨m1, m2, m3, m4⟩ := lobe_params_mem
  obtain ⟨s1, s2, -, s4, s5, s6⟩ := lobe_arcs_simple false false
  have hp := Real.pi_pos
  have h3 := sqrt_three_pos
  refine ⟨⟨fun j u hu => lobeDiagram_eq_flatDiagram false false j (fun h => hu h.symm),
    (profDiagram_meetsDisc_mid _ _ _ _ flatProfile_mid).2,
    (profDiagram_meetsDisc_mid _ _ _ _ lobeProfile_mid).2⟩, s2, s1, s4, s6, s5, ?_, ?_, ?_, ?_⟩
  · ext p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hs, ht, heq⟩
      rcases (lobeDiagram_eq_iff_of_mem_lobeArc false false ht hs).1 heq.symm with
        ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Or.inr (Prod.ext e2 e1)
      · exact Or.inl (Prod.ext e2 e1)
    · rintro (rfl | rfl)
      · exact ⟨m3, m2,
          ((lobeDiagram_eq_iff_of_mem_lobeArc false false m2 m3).2 (Or.inr ⟨rfl, rfl⟩)).symm⟩
      · exact ⟨m4, m1,
          ((lobeDiagram_eq_iff_of_mem_lobeArc false false m1 m4).2 (Or.inl ⟨rfl, rfl⟩)).symm⟩
  · show 5 * Real.pi / 6 < 7 * Real.pi / 6
    linarith
  · rw [lobeDiagram_isOver_iff, sin_five_pi_div_six, cos_five_pi_div_six]
    exact Or.inl ⟨rfl, rfl, by simp only [boolSign, cond_false]; nlinarith⟩
  · rw [lobeDiagram_isOver_iff, sin_seven_pi_div_six, cos_seven_pi_div_six]
    exact Or.inr ⟨rfl, rfl, by simp only [boolSign, cond_false]; nlinarith⟩

/-! ### Crossings and signs -/

section

variable (a b r₁ r₂ : Bool) (i : Fin 1)

/-- A narrow profile with a kink at the top vanishes at `1/2`. -/
theorem lobeProfile_half : lobeProfile true b (1 / 2) = 0 :=
  (lobeProfile_eq_zero_iff true b).2 (Or.inl ⟨rfl, rfl⟩)

/-- A narrow profile with a kink at the bottom vanishes at `-1/2`. -/
theorem lobeProfile_neg_half : lobeProfile a true (-1 / 2) = 0 :=
  (lobeProfile_eq_zero_iff a true).2 (Or.inr ⟨rfl, rfl⟩)

/-- The top kink of a narrow kinked circle is passed at the parameter `π/6`. -/
theorem lobeDiagram_pi_div_six : lobeDiagram true b r₁ r₂ i (Real.pi / 6) = !₂[0, 1 / 2] := by
  rw [lobeDiagram_apply, Real.sin_pi_div_six, lobeProfile_half, mul_zero]

/-- The crossings of a narrow kinked circle: `(0, 1/2)` if there is a kink at the top,
`(0, -1/2)` if there is a kink at the bottom. -/
theorem crossings_lobeDiagram :
    (lobeDiagram a b r₁ r₂).crossings =
      {p | a = true ∧ p = !₂[0, 1 / 2] ∨ b = true ∧ p = !₂[0, -1 / 2]} := by
  rw [lobeDiagram, crossings_profDiagram]
  ext p
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, h0, -, -, rfl⟩
    rcases (lobeProfile_eq_zero_iff a b).1 h0 with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
    · exact Or.inl ⟨ha, rfl⟩
    · exact Or.inr ⟨hb, rfl⟩
  · rintro (⟨ha, rfl⟩ | ⟨hb, rfl⟩)
    · exact ⟨1 / 2, (lobeProfile_eq_zero_iff a b).2 (Or.inl ⟨ha, rfl⟩), by norm_num, by norm_num,
        rfl⟩
    · exact ⟨-1 / 2, (lobeProfile_eq_zero_iff a b).2 (Or.inr ⟨hb, rfl⟩), by norm_num, by norm_num,
        rfl⟩

/-- The narrow circle with a kink at the bottom only has one crossing. -/
theorem crossings_lobeDiagram_false_true :
    (lobeDiagram false true r₁ r₂).crossings = {!₂[0, -1 / 2]} := by
  rw [crossings_lobeDiagram]
  ext p
  simp

/-- The narrow circle with two kinks has two crossings. -/
theorem crossings_lobeDiagram_true_true :
    (lobeDiagram true true r₁ r₂).crossings = {!₂[0, 1 / 2], !₂[0, -1 / 2]} := by
  rw [crossings_lobeDiagram]
  ext p
  simp

/-- The curve without the middle lobe has no crossing. -/
theorem crossings_flatDiagram : flatDiagram.crossings = ∅ := by
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨i, j, s, t, hs, ht, hne⟩
  exact hne (flatDiagram_sameParam (hs.trans ht.symm))

/-- The sign of the top kink of a narrow kinked circle: positive exactly if the branch on the
right passes over. -/
theorem localWrithe_lobeDiagram_top :
    (lobeDiagram true b r₁ r₂).localWrithe !₂[0, 1 / 2] = bif r₁ then 1 else -1 := by
  have h := localWrithe_profDiagram (lobeProfile true b) (kinkHeight r₁ r₂)
    (contDiff_lobeProfile true b) (by rw [Ne, lobeProfile_eq_zero_iff]; norm_num)
    (by rw [Ne, lobeProfile_eq_zero_iff]; norm_num) (lobeProfile_regular true b r₁ r₂)
    (w := 1 / 2) (lobeProfile_half b) (by norm_num) (by norm_num)
  rw [kinkHeight_half, deriv_lobeProfile, deriv_kinkProfile_half] at h
  rw [lobeDiagram, h]
  cases r₁ <;> norm_num [boolSign]

/-- The sign of the bottom kink of a narrow kinked circle: positive exactly if the branch on
the left passes over. -/
theorem localWrithe_lobeDiagram_bottom :
    (lobeDiagram a true r₁ r₂).localWrithe !₂[0, -1 / 2] = bif r₂ then -1 else 1 := by
  have h := localWrithe_profDiagram (lobeProfile a true) (kinkHeight r₁ r₂)
    (contDiff_lobeProfile a true) (by rw [Ne, lobeProfile_eq_zero_iff]; norm_num)
    (by rw [Ne, lobeProfile_eq_zero_iff]; norm_num) (lobeProfile_regular a true r₁ r₂)
    (w := -1 / 2) (lobeProfile_neg_half a) (by norm_num) (by norm_num)
  rw [kinkHeight_neg_half, deriv_lobeProfile, deriv_kinkProfile_neg_half] at h
  rw [lobeDiagram, h]
  cases r₂ <;> norm_num [boolSign]

/-- The writhe of the narrow circle with a kink at the bottom only. -/
theorem writhe_lobeDiagram_false_true :
    (lobeDiagram false true r₁ r₂).writhe = bif r₂ then -1 else 1 := by
  rw [PlaneDiagram.writhe, crossings_lobeDiagram_false_true, finsum_mem_singleton,
    localWrithe_lobeDiagram_bottom]

end

end Witness

end Diagram
