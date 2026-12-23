/-
The turn of the straight picture of the edge.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.StripPicture
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Column.Edge
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandlePicture.Heights

/-!
# The turn of the straight picture of the edge

In the straight picture of an edge the two lines are vertical, the vertex on the line of `M` is
upside down and the edge is a graph over the sideways coordinate.  The circles about that vertex
turn by `π` near it and by nothing far from it.  In between the angle rests at `π / 2`, so that a
radius becomes a curve which goes sideways in the middle and each of its two coordinates rises or
falls on explicit intervals.

## Main definitions

* `DefectTQFT.FRS.edgeTurnAngle`, `DefectTQFT.FRS.turnSide`, `DefectTQFT.FRS.turnRise`: the
  angle and the two coordinates of a turned radius.
* `DefectTQFT.FRS.edgeTurnHeight`: a height of the edge.

## Main results

* `DefectTQFT.FRS.isEdgeHeight_edgeTurnHeight`: the height satisfies the conditions.
-/

open Set Real Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

/-! ### The angle -/

/-- The angle by which the circle of the square radius `q` turns. -/
def edgeTurnAngle (q : ℝ) : ℝ :=
  π / 2 * (2 - smoothStep (2025 / 256) (169 / 16) q - smoothStep 49 (3969 / 64) q)

/-- The sideways coordinate of the turned point at the distance `v`. -/
def turnSide (v : ℝ) : ℝ :=
  v * sin (edgeTurnAngle (v ^ 2))

/-- The height of the turned point at the distance `v`. -/
def turnRise (v : ℝ) : ℝ :=
  v * cos (edgeTurnAngle (v ^ 2))

theorem contDiff_edgeTurnAngle : ContDiff ℝ ∞ edgeTurnAngle :=
  contDiff_const.mul ((contDiff_const.sub (contDiff_smoothStep _ _)).sub (contDiff_smoothStep _ _))

theorem contDiff_turnSide : ContDiff ℝ ∞ turnSide :=
  contDiff_id.mul (contDiff_sin.comp (contDiff_edgeTurnAngle.comp (contDiff_id.pow 2)))

theorem contDiff_turnRise : ContDiff ℝ ∞ turnRise :=
  contDiff_id.mul (contDiff_cos.comp (contDiff_edgeTurnAngle.comp (contDiff_id.pow 2)))

theorem antitone_edgeTurnAngle : Antitone edgeTurnAngle := fun q q' h => by
  have h₁ := monotone_smoothStep (a := (2025 / 256 : ℝ)) (b := 169 / 16) (by norm_num) h
  have h₂ := monotone_smoothStep (a := (49 : ℝ)) (b := 3969 / 64) (by norm_num) h
  unfold edgeTurnAngle
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem edgeTurnAngle_of_le {q : ℝ} (h : q ≤ 2025 / 256) : edgeTurnAngle q = π := by
  rw [edgeTurnAngle, smoothStep_of_le (by norm_num) h,
    smoothStep_of_le (by norm_num) (h.trans (by norm_num))]
  ring

theorem edgeTurnAngle_of_mem {q : ℝ} (h : q ∈ Icc (169 / 16 : ℝ) 49) :
    edgeTurnAngle q = π / 2 := by
  rw [edgeTurnAngle, smoothStep_of_ge (by norm_num) h.1, smoothStep_of_le (by norm_num) h.2]
  ring

theorem edgeTurnAngle_of_ge {q : ℝ} (h : 3969 / 64 ≤ q) : edgeTurnAngle q = 0 := by
  rw [edgeTurnAngle, smoothStep_of_ge (by norm_num) h,
    smoothStep_of_ge (by norm_num) (le_trans (by norm_num) h)]
  ring

theorem edgeTurnAngle_mem (q : ℝ) : edgeTurnAngle q ∈ Icc 0 π := by
  refine ⟨?_, ?_⟩
  · rw [← edgeTurnAngle_of_ge (le_max_right q (3969 / 64))]
    exact antitone_edgeTurnAngle (le_max_left _ _)
  · rw [← edgeTurnAngle_of_le (min_le_right q (2025 / 256))]
    exact antitone_edgeTurnAngle (min_le_left _ _)

theorem sin_edgeTurnAngle_nonneg (q : ℝ) : 0 ≤ sin (edgeTurnAngle q) :=
  sin_nonneg_of_mem_Icc (edgeTurnAngle_mem q)

theorem cos_edgeTurnAngle_nonpos {q : ℝ} (h : q ≤ 49) : cos (edgeTurnAngle q) ≤ 0 := by
  refine cos_nonpos_of_pi_div_two_le_of_le ?_ (by linarith [(edgeTurnAngle_mem q).2, pi_pos])
  rw [← edgeTurnAngle_of_mem (q := 49) ⟨by norm_num, le_rfl⟩]
  exact antitone_edgeTurnAngle h

theorem cos_edgeTurnAngle_neg {q : ℝ} (h : q < 169 / 16) : cos (edgeTurnAngle q) < 0 := by
  refine cos_neg_of_pi_div_two_lt_of_lt ?_ (by linarith [(edgeTurnAngle_mem q).2, pi_pos])
  have h₁ : smoothStep (2025 / 256) (169 / 16) q < 1 := by
    rcases le_or_gt q (2025 / 256) with hq | hq
    · rw [smoothStep_of_le (by norm_num) hq]
      norm_num
    · exact (smoothStep_mem_Ioo ⟨hq, h⟩).2
  rw [edgeTurnAngle, smoothStep_of_le (a := 49) (by norm_num) (h.le.trans (by norm_num))]
  nlinarith [pi_pos]

theorem cos_edgeTurnAngle_pos {q : ℝ} (h : 49 < q) : 0 < cos (edgeTurnAngle q) := by
  refine cos_pos_of_mem_Ioo ⟨by linarith [(edgeTurnAngle_mem q).1, pi_pos], ?_⟩
  have h₁ : 0 < smoothStep 49 (3969 / 64) q := by
    rcases lt_or_ge q (3969 / 64) with hq | hq
    · exact (smoothStep_mem_Ioo ⟨h, hq⟩).1
    · rw [smoothStep_of_ge (by norm_num) hq]
      norm_num
  rw [edgeTurnAngle, smoothStep_of_ge (b := 169 / 16) (by norm_num) (le_trans (by norm_num) h.le)]
  nlinarith [pi_pos]

theorem sin_edgeTurnAngle_pos {q : ℝ} (h : q ∈ Ioo (2025 / 256 : ℝ) (3969 / 64)) :
    0 < sin (edgeTurnAngle q) := by
  rcases le_or_gt q 49 with hq | hq
  · refine sin_pos_of_pos_of_lt_pi ?_ ?_
    · rw [edgeTurnAngle, smoothStep_of_le (a := 49) (by norm_num) hq]
      nlinarith [pi_pos, smoothStep_le_one (2025 / 256) (169 / 16) q]
    · have h₁ : 0 < smoothStep (2025 / 256) (169 / 16) q := by
        rcases lt_or_ge q (169 / 16) with hq' | hq'
        · exact (smoothStep_mem_Ioo ⟨h.1, hq'⟩).1
        · rw [smoothStep_of_ge (by norm_num) hq']
          norm_num
      rw [edgeTurnAngle, smoothStep_of_le (a := 49) (by norm_num) hq]
      nlinarith [pi_pos]
  · refine sin_pos_of_pos_of_lt_pi ?_ ?_
    · rw [edgeTurnAngle, smoothStep_of_ge (b := 169 / 16) (by norm_num)
        (le_trans (by norm_num) hq.le)]
      nlinarith [pi_pos, (smoothStep_mem_Ioo ⟨hq, h.2⟩).2]
    · rw [edgeTurnAngle, smoothStep_of_ge (b := 169 / 16) (by norm_num)
        (le_trans (by norm_num) hq.le)]
      nlinarith [pi_pos, smoothStep_nonneg 49 (3969 / 64) q]

/-! ### The coordinates of a turned radius -/

variable {v v' : ℝ}

theorem turnSide_sq_add_turnRise_sq (v : ℝ) : turnSide v ^ 2 + turnRise v ^ 2 = v ^ 2 := by
  simp only [turnSide, turnRise]
  linear_combination v ^ 2 * sin_sq_add_cos_sq (edgeTurnAngle (v ^ 2))

theorem turnSide_nonneg (hv : 0 ≤ v) : 0 ≤ turnSide v :=
  mul_nonneg hv (sin_edgeTurnAngle_nonneg _)

theorem turnSide_le (hv : 0 ≤ v) : turnSide v ≤ v :=
  mul_le_of_le_one_right hv (sin_le_one _)

theorem turnRise_le (hv : 0 ≤ v) : turnRise v ≤ v :=
  mul_le_of_le_one_right hv (cos_le_one _)

theorem neg_le_turnRise (hv : 0 ≤ v) : -v ≤ turnRise v := by
  simpa [turnRise] using mul_le_mul_of_nonneg_left (neg_one_le_cos (edgeTurnAngle (v ^ 2))) hv

theorem le_turnSide_add_abs (hv : 0 ≤ v) : v ≤ turnSide v + |turnRise v| := by
  nlinarith [turnSide_sq_add_turnRise_sq v, turnSide_nonneg hv, abs_nonneg (turnRise v),
    sq_abs (turnRise v), mul_nonneg (turnSide_nonneg hv) (abs_nonneg (turnRise v))]

theorem turn_inner (h : v ∈ Icc (0 : ℝ) (45 / 16)) : turnSide v = 0 ∧ turnRise v = -v := by
  have e : edgeTurnAngle (v ^ 2) = π := edgeTurnAngle_of_le (by nlinarith [h.1, h.2])
  simp [turnSide, turnRise, e]

theorem turn_middle (h : v ∈ Icc (13 / 4 : ℝ) 7) : turnSide v = v ∧ turnRise v = 0 := by
  have e : edgeTurnAngle (v ^ 2) = π / 2 :=
    edgeTurnAngle_of_mem ⟨by nlinarith [h.1], by nlinarith [h.1, h.2]⟩
  simp [turnSide, turnRise, e]

theorem turn_outer (h : 63 / 8 ≤ v) : turnSide v = 0 ∧ turnRise v = v := by
  have e : edgeTurnAngle (v ^ 2) = 0 := edgeTurnAngle_of_ge (by nlinarith)
  simp [turnSide, turnRise, e]

theorem turnRise_nonpos (h : v ∈ Icc (0 : ℝ) 7) : turnRise v ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos h.1 (cos_edgeTurnAngle_nonpos (by nlinarith [h.1, h.2]))

theorem turnRise_neg (h : v ∈ Ioo (0 : ℝ) (13 / 4)) : turnRise v < 0 :=
  mul_neg_of_pos_of_neg h.1 (cos_edgeTurnAngle_neg (by nlinarith [h.1, h.2]))

theorem turnRise_pos (h : 7 < v) : 0 < turnRise v :=
  mul_pos (by linarith) (cos_edgeTurnAngle_pos (by nlinarith))

theorem turnRise_ge (hv : 0 ≤ v) : -(13 / 4) ≤ turnRise v := by
  rcases le_or_gt v (13 / 4) with h | h
  · linarith [neg_le_turnRise hv]
  rcases le_or_gt v 7 with h' | h'
  · rw [(turn_middle ⟨h.le, h'⟩).2]
    norm_num
  · linarith [turnRise_pos h']

theorem turnSide_pos (h : v ∈ Ioo (45 / 16 : ℝ) (63 / 8)) : 0 < turnSide v :=
  mul_pos (by linarith [h.1])
    (sin_edgeTurnAngle_pos ⟨by nlinarith [h.1], by nlinarith [h.1, h.2]⟩)

theorem turnSide_lt (hv : 0 ≤ v) (h : v < v') (h' : v' ∈ Ioc (45 / 16 : ℝ) 7) :
    turnSide v < turnSide v' := by
  have hsin : sin (edgeTurnAngle (v ^ 2)) ≤ sin (edgeTurnAngle (v' ^ 2)) := by
    rw [← sin_pi_sub (edgeTurnAngle (v ^ 2)), ← sin_pi_sub (edgeTurnAngle (v' ^ 2))]
    refine sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [(edgeTurnAngle_mem (v ^ 2)).2, pi_pos]) ?_ ?_
    · have : edgeTurnAngle 49 ≤ edgeTurnAngle (v' ^ 2) :=
        antitone_edgeTurnAngle (by nlinarith [h'.1, h'.2])
      rw [edgeTurnAngle_of_mem ⟨by norm_num, le_rfl⟩] at this
      linarith
    · linarith [antitone_edgeTurnAngle (show v ^ 2 ≤ v' ^ 2 by nlinarith)]
  calc turnSide v ≤ v * sin (edgeTurnAngle (v' ^ 2)) := mul_le_mul_of_nonneg_left hsin hv
    _ < turnSide v' := mul_lt_mul_of_pos_right h
        (sin_edgeTurnAngle_pos ⟨by nlinarith [h'.1], by nlinarith [h'.1, h'.2]⟩)

theorem turnSide_mono (hv : 0 ≤ v) (h : v ≤ v') (h' : v' ≤ 7) : turnSide v ≤ turnSide v' := by
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  rcases le_or_gt v' (45 / 16) with hi | hi
  · rw [(turn_inner ⟨hv, h.trans hi⟩).1, (turn_inner ⟨hv.trans h, hi⟩).1]
  · exact (turnSide_lt hv hlt ⟨hi, h'⟩).le

theorem turnRise_lt (hv : 7 ≤ v) (h : v < v') : turnRise v < turnRise v' := by
  have hcos : cos (edgeTurnAngle (v ^ 2)) ≤ cos (edgeTurnAngle (v' ^ 2)) :=
    cos_le_cos_of_nonneg_of_le_pi (edgeTurnAngle_mem _).1 (edgeTurnAngle_mem _).2
      (antitone_edgeTurnAngle (by nlinarith))
  calc turnRise v ≤ v * cos (edgeTurnAngle (v' ^ 2)) :=
        mul_le_mul_of_nonneg_left hcos (by linarith)
    _ < turnRise v' := mul_lt_mul_of_pos_right h (cos_edgeTurnAngle_pos (by nlinarith))

/-- Below the middle of the lower step the height is well below the centre. -/
theorem turnRise_lt_neg_one (h : v ∈ Ioc (1 : ℝ) (3 : ℝ)) : turnRise v < -1 := by
  rcases le_or_gt v (45 / 16) with hi | hi
  · rw [(turn_inner ⟨by linarith [h.1], hi⟩).2]
    linarith [h.1]
  have hq : v ^ 2 ≤ (2025 / 256 + 169 / 16) / 2 := by nlinarith [h.2]
  have hstep : smoothStep (2025 / 256) (169 / 16) (v ^ 2) ≤ 1 / 2 :=
    (monotone_smoothStep (by norm_num) hq).trans (smoothStep_middle _ _ (by norm_num)).le
  have hθ : 3 * π / 4 ≤ edgeTurnAngle (v ^ 2) := by
    rw [edgeTurnAngle, smoothStep_of_le (a := 49) (by norm_num) (by nlinarith [h.1, h.2])]
    nlinarith [pi_pos]
  have hcos : cos (edgeTurnAngle (v ^ 2)) ≤ -(√2 / 2) := by
    rw [← cos_pi_div_four, ← cos_pi_sub]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) (edgeTurnAngle_mem _).2
      (by linarith)
  have h2 : 1 ≤ √2 := one_le_sqrt.2 one_le_two
  unfold turnRise
  nlinarith

/-- The two velocities along a turned radius. -/
theorem deriv_turn (v : ℝ) :
    deriv turnSide v = sin (edgeTurnAngle (v ^ 2)) +
        v * (cos (edgeTurnAngle (v ^ 2)) * (deriv edgeTurnAngle (v ^ 2) * (2 * v))) ∧
      deriv turnRise v = cos (edgeTurnAngle (v ^ 2)) +
        v * (-sin (edgeTurnAngle (v ^ 2)) * (deriv edgeTurnAngle (v ^ 2) * (2 * v))) := by
  have ha : HasDerivAt (fun v => edgeTurnAngle (v ^ 2))
      (deriv edgeTurnAngle (v ^ 2) * (2 * v)) v := by
    have h := (contDiff_edgeTurnAngle.differentiable (by simp) (v ^ 2)).hasDerivAt.comp v
      (hasDerivAt_pow 2 v)
    norm_num at h
    exact h
  refine ⟨?_, ?_⟩
  · have h := ((hasDerivAt_id' v).mul ha.sin).deriv
    rw [one_mul] at h
    exact h
  · have h := ((hasDerivAt_id' v).mul ha.cos).deriv
    rw [one_mul] at h
    exact h

theorem cos_le_deriv_turnRise (hv : 0 ≤ v) :
    cos (edgeTurnAngle (v ^ 2)) ≤ deriv turnRise v := by
  rw [(deriv_turn v).2]
  have hd : deriv edgeTurnAngle (v ^ 2) ≤ 0 := antitone_edgeTurnAngle.deriv_nonpos
  have hs := sin_edgeTurnAngle_nonneg (v ^ 2)
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hv hs) hv) (neg_nonneg.2 hd)]

theorem sin_le_deriv_turnSide (hv : v ∈ Icc (0 : ℝ) 7) :
    sin (edgeTurnAngle (v ^ 2)) ≤ deriv turnSide v := by
  rw [(deriv_turn v).1]
  have hd : deriv edgeTurnAngle (v ^ 2) ≤ 0 := antitone_edgeTurnAngle.deriv_nonpos
  have hc := cos_edgeTurnAngle_nonpos (q := v ^ 2) (by nlinarith [hv.1, hv.2])
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hv.1 (neg_nonneg.2 hc)) hv.1) (neg_nonneg.2 hd)]

/-- Where a turned radius does not move sideways it lies in the inner disc. -/
theorem le_of_deriv_turnSide_eq_zero (hv : v ∈ Ioc (0 : ℝ) 7) (h : deriv turnSide v = 0) :
    v ≤ 45 / 16 := by
  by_contra hi
  linarith [sin_le_deriv_turnSide ⟨hv.1.le, hv.2⟩, sin_edgeTurnAngle_pos (q := v ^ 2)
    ⟨by nlinarith [not_le.1 hi], by nlinarith [hv.1, hv.2]⟩]

theorem deriv_turnRise_inner (hv : v ∈ Icc (0 : ℝ) (45 / 16)) : deriv turnRise v = -1 := by
  rw [(deriv_turn v).2, edgeTurnAngle_of_le (by nlinarith [hv.1, hv.2]), sin_pi, cos_pi]
  ring

theorem deriv_turnRise_pos (hv : 7 < v) : 0 < deriv turnRise v :=
  (cos_edgeTurnAngle_pos (by nlinarith)).trans_le (cos_le_deriv_turnRise (by linarith))

theorem deriv_turnSide_nonneg (hv : v ∈ Icc (0 : ℝ) 7) : 0 ≤ deriv turnSide v :=
  (sin_edgeTurnAngle_nonneg _).trans (sin_le_deriv_turnSide hv)

theorem turnSide_le_outer (hv : 0 ≤ v) : turnSide v ≤ 63 / 8 := by
  rcases le_or_gt (63 / 8) v with h | h
  · rw [(turn_outer h).1]
    norm_num
  · linarith [turnSide_le hv]

theorem turnSide_sub_turnRise_le (hv : v ∈ Icc (0 : ℝ) 7) : turnSide v - turnRise v ≤ 7 := by
  rcases le_or_gt v (13 / 4) with h | h
  · linarith [turnSide_le hv.1, neg_le_turnRise hv.1]
  · obtain ⟨a, b⟩ := turn_middle ⟨h.le, hv.2⟩
    linarith [hv.2]

theorem le_turnSide_add_turnRise (hv : 7 < v) : v ≤ turnSide v + turnRise v := by
  simpa [abs_of_pos (turnRise_pos hv)] using le_turnSide_add_abs (v := v) (by linarith)

/-! ### The height of the edge -/

/-- The dip of the height of the edge under the vertex on `M`. -/
def edgeTurnDip (u : ℝ) : ℝ :=
  smoothStep 10 (21 / 2) u * (1 + (u - 11) / 16) * (1 - smoothStep (25 / 2) (201 / 16) u)

/-- The rise of the height of the edge to the pairing and to the vertex on `N`. -/
def edgeTurnLift (u : ℝ) : ℝ :=
  smoothStep 18 19 u * (1 - smoothStep 30 31 u) *
    ((1 - smoothStep 21 22 u) * (14 + 2 * (u - 39 / 2) * (41 / 2 - u)) +
      smoothStep 21 22 u * ((30 - u) / 2))

/-- The height of the edge over the sideways coordinate. -/
def edgeTurnHeight (u : ℝ) : ℝ :=
  20 - edgeTurnDip u + edgeTurnLift u

theorem contDiff_edgeTurnHeight : ContDiff ℝ ∞ edgeTurnHeight := by
  have h := fun a b : ℝ => contDiff_smoothStep a b
  unfold edgeTurnHeight edgeTurnDip edgeTurnLift
  fun_prop (disch := exact h _ _)

theorem edgeTurnDip_eq_zero {u : ℝ} (h : u ≤ 10 ∨ 201 / 16 ≤ u) : edgeTurnDip u = 0 := by
  rcases h with h | h
  · rw [edgeTurnDip, smoothStep_of_le (by norm_num) h]
    ring
  · rw [edgeTurnDip, smoothStep_of_ge (b := 201 / 16) (by norm_num) h]
    ring

theorem edgeTurnLift_eq_zero {u : ℝ} (h : u ≤ 18) : edgeTurnLift u = 0 := by
  rw [edgeTurnLift, smoothStep_of_le (by norm_num) h]
  ring

theorem edgeTurnDip_mem (u : ℝ) : edgeTurnDip u ∈ Icc (0 : ℝ) (11 / 10) := by
  rcases le_or_gt u 10 with h | h
  · rw [edgeTurnDip_eq_zero (.inl h)]
    norm_num
  rcases le_or_gt (201 / 16) u with h' | h'
  · rw [edgeTurnDip_eq_zero (.inr h')]
    norm_num
  have a := smoothStep_nonneg 10 (21 / 2) u
  have a' := smoothStep_le_one 10 (21 / 2) u
  have b := smoothStep_nonneg (25 / 2) (201 / 16) u
  have b' := smoothStep_le_one (25 / 2) (201 / 16) u
  have hf : 0 ≤ 1 + (u - 11) / 16 := by linarith
  unfold edgeTurnDip
  refine ⟨by positivity, ?_⟩
  nlinarith [mul_nonneg (mul_nonneg a hf) b, mul_nonneg (sub_nonneg.2 a') hf]

theorem one_lt_edgeTurnDip {u : ℝ} (h : u ∈ Ioc (11 : ℝ) (25 / 2)) : 1 < edgeTurnDip u := by
  rw [edgeTurnDip, smoothStep_of_ge (b := 21 / 2) (by norm_num) (by linarith [h.1]),
    smoothStep_of_le (a := 25 / 2) (by norm_num) h.2]
  linarith [h.1]

theorem edgeTurnLift_mem (u : ℝ) : edgeTurnLift u ∈ Ioo (-1 : ℝ) 15 := by
  rcases le_or_gt u 18 with h | h
  · rw [edgeTurnLift_eq_zero h]
    norm_num
  rcases le_or_gt 31 u with h' | h'
  · rw [edgeTurnLift, smoothStep_of_ge (b := 31) (by norm_num) h']
    norm_num
  have a := smoothStep_nonneg 18 19 u
  have a' := smoothStep_le_one 18 19 u
  have b := smoothStep_nonneg 30 31 u
  have b' := smoothStep_le_one 30 31 u
  have hc : (1 - smoothStep 21 22 u) * (14 + 2 * (u - 39 / 2) * (41 / 2 - u)) +
      smoothStep 21 22 u * ((30 - u) / 2) ∈ Icc (-(1 / 2) : ℝ) (29 / 2) := by
    have c := smoothStep_nonneg 21 22 u
    have c' := smoothStep_le_one 21 22 u
    rcases le_or_gt u 22 with hu | hu
    · have hp : 14 + 2 * (u - 39 / 2) * (41 / 2 - u) ∈ Icc (6 : ℝ) (29 / 2) :=
        ⟨by nlinarith, by nlinarith [sq_nonneg (u - 20)]⟩
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hp.1 (sub_nonneg.2 c'),
        mul_le_mul_of_nonneg_left hp.2 (sub_nonneg.2 c')]
    · rw [smoothStep_of_ge (by norm_num) hu.le]
      constructor <;> linarith
  have hm : smoothStep 18 19 u * (1 - smoothStep 30 31 u) ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg a (sub_nonneg.2 b'), mul_le_one₀ a' (sub_nonneg.2 b') (by linarith)⟩
  unfold edgeTurnLift
  constructor <;> nlinarith [hc.1, hc.2, hm.1, hm.2]

theorem edgeTurnLift_nonneg {u : ℝ} (h : u ≤ 30) : 0 ≤ edgeTurnLift u := by
  rcases le_or_gt u 18 with hu | hu
  · rw [edgeTurnLift_eq_zero hu]
  refine mul_nonneg (mul_nonneg (smoothStep_nonneg _ _ _)
    (sub_nonneg.2 (smoothStep_le_one _ _ _))) ?_
  rcases le_or_gt u 22 with hu' | hu'
  · exact add_nonneg (mul_nonneg (sub_nonneg.2 (smoothStep_le_one _ _ _)) (by nlinarith))
      (mul_nonneg (smoothStep_nonneg _ _ _) (by linarith))
  · rw [smoothStep_of_ge (by norm_num) hu'.le]
    linarith

theorem one_lt_edgeTurnLift {u : ℝ} (h : u ∈ Ico (41 / 2 : ℝ) 28) :
    1 < edgeTurnLift u := by
  rw [edgeTurnLift, smoothStep_of_ge (b := 19) (by norm_num) (by linarith [h.1]),
    smoothStep_of_le (a := 30) (by norm_num) (by linarith [h.2])]
  have c := smoothStep_nonneg 21 22 u
  have c' := smoothStep_le_one 21 22 u
  rcases le_or_gt u 22 with hu | hu
  · nlinarith [mul_nonneg (sub_nonneg.2 c') (show (0 : ℝ) ≤
      14 + 2 * (u - 39 / 2) * (41 / 2 - u) - 4 by nlinarith [h.1]), h.1]
  · rw [smoothStep_of_ge (by norm_num) hu.le]
    linarith [h.2]

theorem edgeTurnLift_lt {u : ℝ} (h : u < 39 / 2 ∨ u ∈ Ioc (41 / 2 : ℝ) 28) :
    edgeTurnLift u < 14 := by
  rcases h with h | h
  · rcases le_or_gt u 18 with hu | hu
    · rw [edgeTurnLift_eq_zero hu]
      norm_num
    rw [edgeTurnLift, smoothStep_of_le (a := 30) (by norm_num) (by linarith),
      smoothStep_of_le (a := 21) (by norm_num) (by linarith)]
    have a := smoothStep_le_one 18 19 u
    have a' := smoothStep_nonneg 18 19 u
    have hp : 14 + 2 * (u - 39 / 2) * (41 / 2 - u) < 14 := by
      nlinarith [mul_pos (sub_pos.2 h) (show (0 : ℝ) < 41 / 2 - u by linarith)]
    rcases a'.eq_or_lt with e | e
    · rw [← e]
      norm_num
    · nlinarith [mul_lt_mul_of_pos_left hp e]
  · rw [edgeTurnLift, smoothStep_of_ge (b := 19) (by norm_num) (by linarith [h.1]),
      smoothStep_of_le (a := 30) (by norm_num) (by linarith [h.2])]
    have c := smoothStep_nonneg 21 22 u
    have c' := smoothStep_le_one 21 22 u
    have hp : 14 + 2 * (u - 39 / 2) * (41 / 2 - u) < 14 := by nlinarith [h.1]
    rcases c'.eq_or_lt with e | e
    · rw [e]
      linarith [h.1]
    · nlinarith [mul_lt_mul_of_pos_left hp (sub_pos.2 e), h.1]

/-- The height is linear near the two vertices and quadratic at the pairing. -/
theorem edgeTurnHeight_eq :
    (∀ u ∈ Ioo (21 / 2 : ℝ) (25 / 2), edgeTurnHeight u = 19 - (u - 11) / 16) ∧
      (∀ u ∈ Ioo (22 : ℝ) 30, edgeTurnHeight u = 35 - u / 2) ∧
        ∀ u ∈ Ioo (19 : ℝ) 21, edgeTurnHeight u = 34 + 2 * (u - 39 / 2) * (41 / 2 - u) := by
  refine ⟨fun u h => ?_, fun u h => ?_, fun u h => ?_⟩
  · rw [edgeTurnHeight, edgeTurnLift_eq_zero (by linarith [h.2]), edgeTurnDip,
      smoothStep_of_ge (b := 21 / 2) (by norm_num) h.1.le,
      smoothStep_of_le (a := 25 / 2) (by norm_num) h.2.le]
    ring
  · rw [edgeTurnHeight, edgeTurnDip_eq_zero (.inr (by linarith [h.1])), edgeTurnLift,
      smoothStep_of_ge (b := 19) (by norm_num) (by linarith [h.1]),
      smoothStep_of_le (a := 30) (by norm_num) h.2.le,
      smoothStep_of_ge (b := 22) (by norm_num) h.1.le]
    ring
  · rw [edgeTurnHeight, edgeTurnDip_eq_zero (.inr (by linarith [h.1])), edgeTurnLift,
      smoothStep_of_ge (b := 19) (by norm_num) h.1.le,
      smoothStep_of_le (a := 30) (by norm_num) (by linarith [h.2]),
      smoothStep_of_le (a := 21) (by norm_num) h.2.le]
    ring

theorem deriv_edgeTurnHeight :
    deriv edgeTurnHeight 11 = -(1 / 16) ∧ deriv edgeTurnHeight 28 = -(1 / 2) ∧
      deriv edgeTurnHeight (39 / 2) = 2 ∧ deriv edgeTurnHeight (41 / 2) = -2 := by
  obtain ⟨h₁, h₂, h₃⟩ := edgeTurnHeight_eq
  have hq : ∀ x : ℝ, HasDerivAt (fun u : ℝ => 34 + 2 * (u - 39 / 2) * (41 / 2 - u))
      (2 * (41 / 2 - x) - 2 * (x - 39 / 2)) x := fun x => by
    have h := ((((hasDerivAt_id' x).sub_const (39 / 2)).const_mul 2).mul
      ((hasDerivAt_id' x).const_sub (41 / 2))).const_add (34 : ℝ)
    exact h.congr_deriv (by ring)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Filter.EventuallyEq.deriv_eq (Filter.mem_of_superset
      (Ioo_mem_nhds (by norm_num : (21 / 2 : ℝ) < 11) (by norm_num : (11 : ℝ) < 25 / 2)) h₁)]
    simp [div_eq_mul_inv]
  · rw [Filter.EventuallyEq.deriv_eq (Filter.mem_of_superset
      (Ioo_mem_nhds (by norm_num : (22 : ℝ) < 28) (by norm_num : (28 : ℝ) < 30)) h₂)]
    simp [div_eq_mul_inv]
  · rw [Filter.EventuallyEq.deriv_eq (Filter.mem_of_superset
      (Ioo_mem_nhds (by norm_num : (19 : ℝ) < 39 / 2) (by norm_num : (39 / 2 : ℝ) < 21)) h₃),
      (hq _).deriv]
    norm_num
  · rw [Filter.EventuallyEq.deriv_eq (Filter.mem_of_superset
      (Ioo_mem_nhds (by norm_num : (19 : ℝ) < 41 / 2) (by norm_num : (41 / 2 : ℝ) < 21)) h₃),
      (hq _).deriv]
    norm_num

/-- **The height satisfies the conditions.** -/
theorem isEdgeHeight_edgeTurnHeight : IsEdgeHeight edgeTurnHeight := by
  obtain ⟨h₁, h₂, h₃⟩ := edgeTurnHeight_eq
  obtain ⟨d₁, d₂, d₃, d₄⟩ := deriv_edgeTurnHeight
  have hlift : ∀ {u : ℝ}, u ≤ 18 → edgeTurnHeight u = 20 - edgeTurnDip u := fun h => by
    rw [edgeTurnHeight, edgeTurnLift_eq_zero h, add_zero]
  have hdip : ∀ {u : ℝ}, 201 / 16 ≤ u → edgeTurnHeight u = 20 + edgeTurnLift u := fun h => by
    rw [edgeTurnHeight, edgeTurnDip_eq_zero (.inr h), sub_zero]
  refine ⟨contDiff_edgeTurnHeight, fun u => ?_, ⟨?_, ?_⟩,
    ⟨by rw [h₁ 11 (by norm_num)]; norm_num, by linarith, fun u hu => ?_, fun u hu => ?_⟩,
    ⟨by rw [h₂ 28 (by norm_num)]; norm_num, by linarith, fun u hu => ?_, fun u hu => ?_⟩,
    by rw [h₃ _ (by norm_num)]; norm_num, by rw [h₃ _ (by norm_num)]; norm_num, by linarith,
    by linarith, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨a, a'⟩ := edgeTurnDip_mem u
    obtain ⟨b, b'⟩ := edgeTurnLift_mem u
    rw [edgeTurnHeight]
    constructor <;> linarith
  · rw [hlift (by norm_num), edgeTurnDip_eq_zero (.inl le_rfl), sub_zero]
  · rw [hdip (by norm_num), edgeTurnLift, smoothStep_of_ge (b := 22) (by norm_num) (by norm_num)]
    norm_num
  · have a := smoothStep_le_one 10 (21 / 2) u
    have a' := smoothStep_nonneg 10 (21 / 2) u
    rw [hlift (by linarith [hu.2]), edgeTurnDip,
      smoothStep_of_le (a := 25 / 2) (by norm_num) (by linarith [hu.2])]
    constructor <;> nlinarith [hu.1, hu.2]
  · rw [hlift (by linarith [hu.2])]
    linarith [one_lt_edgeTurnDip (u := u) ⟨hu.1, by linarith [hu.2]⟩]
  · rcases hu.2.eq_or_lt with rfl | h
    · rw [hdip (by norm_num), edgeTurnLift,
        smoothStep_of_ge (b := 22) (by norm_num) (by norm_num)]
      norm_num
    · rw [h₂ u ⟨by linarith [hu.1], h⟩]
      constructor <;> linarith [hu.1]
  · rw [hdip (by linarith [hu.1])]
    linarith [one_lt_edgeTurnLift (u := u) ⟨by linarith [hu.1], hu.2⟩]
  · rw [h₃ u ⟨by linarith [hu.1], by linarith [hu.2]⟩]
    constructor <;> nlinarith [mul_pos (sub_pos.2 hu.1) (sub_pos.2 hu.2), sq_nonneg (u - 20)]
  · rw [hdip (by linarith [hu.1])]
    linarith [edgeTurnLift_lt (u := u) (.inl hu.2)]
  · rw [hdip (by linarith [hu.1])]
    linarith [edgeTurnLift_lt (u := u) (.inr ⟨hu.1, by linarith [hu.2]⟩)]

end DefectTQFT.FRS

end
