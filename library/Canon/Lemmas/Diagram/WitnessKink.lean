/-
Explicit knot diagrams for the first Reidemeister move: the round circle with one or two kinks.
-/
import Canon.Lemmas.Diagram.WitnessProfile

/-!
# The round circle with kinks

The diagrams `Diagram.Witness.kinkDiagram a b r₁ r₂` are the round circle (`a = b = false`), the
circle with a kink at its top (`a = true`), at its bottom (`b = true`) or both, with either branch
passing over at each kink (`r₁`, `r₂`).  They differ from the round circle only on the arc
`[-kinkArc, kinkArc]` of the parameter circle, which is exactly what the closed disc with centre
`kinkCentre` and radius `197/100` contains of each of them.

Everything a first Reidemeister move or a framed first move asks of a pair of these diagrams is
proved here in coordinates:

* `kinkDiagram_of_not_mem`: off the open arc they are the round circle, without overcrossing;
* `kinkDiagram_mem_closedBall_iff`, `kinkDiagram_mem_ball_iff`: the closed (open) disc contains
  exactly the closed (open) arc;
* `kinkDiagram_eq_iff_of_mem`: the double points on the arc are the top kink, at the parameters
  `π/6 < 5π/6`, and the bottom kink, at `-5π/6 < -π/6`;
* `kinkDiagram_isOver_iff` and its two special cases at the top kink: the overcrossings;
* `planeDet_deriv_kinkDiagram_top`, `planeDet_deriv_kinkDiagram_bottom`: both loops turn clockwise;
* `crossings_kinkDiagram`, `localWrithe_kinkDiagram_top`, `localWrithe_kinkDiagram_bottom` and the
  crossing numbers and writhes of the circle, the circle with one kink and the circle with two.
-/

open scoped ContDiff Topology

noncomputable section

namespace Diagram

namespace Witness

/-! ### The profile of a kink -/

/-- The factor that makes a kink at the top of the circle: it is `1` for `w ≤ 3/10` and `1 - 2 w`
for `2/5 ≤ w`, and it vanishes exactly at `w = 1/2`. -/
def kinkFactor (w : ℝ) : ℝ := 1 - 2 * cut w * w

/-- The kink factor is smooth. -/
theorem contDiff_kinkFactor : ContDiff ℝ ∞ kinkFactor :=
  contDiff_const.sub ((contDiff_const.mul contDiff_cut).mul contDiff_id)

/-- The kink factor is `1` below `3/10`. -/
theorem kinkFactor_of_le {w : ℝ} (h : w ≤ 3 / 10) : kinkFactor w = 1 := by
  rw [kinkFactor, cut_of_le h]
  ring

/-- The kink factor is `1 - 2 w` above `2/5`. -/
theorem kinkFactor_of_ge {w : ℝ} (h : 2 / 5 ≤ w) : kinkFactor w = 1 - 2 * w := by
  rw [kinkFactor, cut_of_ge h]
  ring

/-- The kink factor vanishes exactly at `1/2`. -/
theorem kinkFactor_eq_zero_iff {w : ℝ} : kinkFactor w = 0 ↔ w = 1 / 2 := by
  constructor
  · intro h
    rcases le_or_gt w (3 / 10) with h1 | h1
    · rw [kinkFactor_of_le h1] at h
      exact absurd h one_ne_zero
    · rcases le_or_gt (2 / 5) w with h2 | h2
      · rw [kinkFactor_of_ge h2] at h
        linarith
      · exfalso
        have hc1 := cut_le_one w
        have hc0 := cut_nonneg w
        unfold kinkFactor at h
        nlinarith
  · rintro rfl
    rw [kinkFactor_of_ge (by norm_num)]
    norm_num

/-- The kink factor lies between `-1` and `1` on `w ≤ 1`. -/
theorem abs_kinkFactor_le_one {w : ℝ} (h : w ≤ 1) : |kinkFactor w| ≤ 1 := by
  rw [abs_le]
  have hc1 := cut_le_one w
  have hc0 := cut_nonneg w
  rcases le_or_gt w 0 with hw | hw
  · rw [kinkFactor_of_le (by linarith)]
    constructor <;> norm_num
  · unfold kinkFactor
    constructor <;> nlinarith

/-- The sign `1` or `-1` named by a boolean. -/
def boolSign (r : Bool) : ℝ := bif r then 1 else -1

/-- The sign named by a boolean is positive exactly for `true`. -/
theorem boolSign_pos_iff {r : Bool} : 0 < boolSign r ↔ r = true := by
  cases r <;> simp [boolSign]

/-- The sign named by a boolean is negative exactly for `false`. -/
theorem boolSign_neg_iff {r : Bool} : boolSign r < 0 ↔ r = false := by
  cases r <;> simp [boolSign]

/-- The sign named by a boolean is not zero. -/
theorem boolSign_ne_zero (r : Bool) : boolSign r ≠ 0 := by
  cases r <;> simp [boolSign]

/-- The profile of the round circle with a kink at the top if `a` is true and a kink at the bottom
if `b` is true. -/
def kinkProfile (a b : Bool) (w : ℝ) : ℝ :=
  (bif a then kinkFactor w else 1) * (bif b then kinkFactor (-w) else 1)

/-- The kink profiles are smooth. -/
theorem contDiff_kinkProfile (a b : Bool) : ContDiff ℝ ∞ (kinkProfile a b) := by
  have h1 : ContDiff ℝ ∞ fun w => bif a then kinkFactor w else 1 := by
    cases a
    · exact contDiff_const
    · exact contDiff_kinkFactor
  have h2 : ContDiff ℝ ∞ fun w => bif b then kinkFactor (-w) else 1 := by
    cases b
    · exact contDiff_const
    · exact contDiff_kinkFactor.comp contDiff_neg
  exact h1.mul h2

/-- A kink profile is `1` on `|w| ≤ 3/10`. -/
theorem kinkProfile_of_abs_le (a b : Bool) {w : ℝ} (h : |w| ≤ 3 / 10) : kinkProfile a b w = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have e1 : kinkFactor w = 1 := kinkFactor_of_le h2
  have e2 : kinkFactor (-w) = 1 := kinkFactor_of_le (by linarith)
  cases a <;> cases b <;> simp [kinkProfile, e1, e2]

/-- A kink profile lies between `-1` and `1` on `[-1, 1]`. -/
theorem abs_kinkProfile_le_one (a b : Bool) {w : ℝ} (h : w ∈ Set.Icc (-1 : ℝ) 1) :
    |kinkProfile a b w| ≤ 1 := by
  have e1 : |kinkFactor w| ≤ 1 := abs_kinkFactor_le_one h.2
  have e2 : |kinkFactor (-w)| ≤ 1 := abs_kinkFactor_le_one (by linarith [h.1])
  rw [kinkProfile, abs_mul]
  have f1 : |bif a then kinkFactor w else 1| ≤ 1 := by
    cases a
    · simp
    · exact e1
  have f2 : |bif b then kinkFactor (-w) else 1| ≤ 1 := by
    cases b
    · simp
    · exact e2
  exact mul_le_one₀ f1 (abs_nonneg _) f2

/-- A kink profile vanishes at `1/2` if there is a kink at the top, at `-1/2` if there is a kink at
the bottom, and nowhere else. -/
theorem kinkProfile_eq_zero_iff (a b : Bool) {w : ℝ} :
    kinkProfile a b w = 0 ↔ a = true ∧ w = 1 / 2 ∨ b = true ∧ w = -1 / 2 := by
  have e2 : kinkFactor (-w) = 0 ↔ w = -1 / 2 := by
    rw [kinkFactor_eq_zero_iff]
    constructor <;> intro h <;> linarith
  rw [kinkProfile, mul_eq_zero]
  cases a <;> cases b <;> simp [kinkFactor_eq_zero_iff, e2]

/-- A kink profile does not vanish at `1`. -/
theorem kinkProfile_one_ne_zero (a b : Bool) : kinkProfile a b 1 ≠ 0 := by
  rw [Ne, kinkProfile_eq_zero_iff]
  norm_num

/-- A kink profile does not vanish at `-1`. -/
theorem kinkProfile_neg_one_ne_zero (a b : Bool) : kinkProfile a b (-1) ≠ 0 := by
  rw [Ne, kinkProfile_eq_zero_iff]
  norm_num

/-- The derivative of a profile with a kink at the top, at its zero `1/2`. -/
theorem deriv_kinkProfile_half (b : Bool) : deriv (kinkProfile true b) (1 / 2) = -2 := by
  have h : kinkProfile true b =ᶠ[𝓝 (1 / 2)] fun w => 1 - 2 * w := by
    filter_upwards [lt_mem_nhds (show (2 / 5 : ℝ) < 1 / 2 by norm_num)] with w hw
    have e1 : kinkFactor w = 1 - 2 * w := kinkFactor_of_ge hw.le
    have e2 : kinkFactor (-w) = 1 := kinkFactor_of_le (by linarith)
    cases b <;> simp [kinkProfile, e1, e2]
  rw [h.deriv_eq]
  have hd : HasDerivAt (fun w : ℝ => 1 - 2 * w) (-(2 * 1)) (1 / 2) :=
    ((hasDerivAt_id' (1 / 2 : ℝ)).const_mul 2).const_sub 1
  rw [hd.deriv]
  norm_num

/-- The derivative of a profile with a kink at the bottom, at its zero `-1/2`. -/
theorem deriv_kinkProfile_neg_half (a : Bool) : deriv (kinkProfile a true) (-1 / 2) = 2 := by
  have h : kinkProfile a true =ᶠ[𝓝 (-1 / 2)] fun w => 1 + 2 * w := by
    filter_upwards [gt_mem_nhds (show (-1 / 2 : ℝ) < -2 / 5 by norm_num)] with w hw
    have e1 : kinkFactor w = 1 := kinkFactor_of_le (by linarith)
    have e2 : kinkFactor (-w) = 1 - 2 * (-w) := kinkFactor_of_ge (by linarith)
    cases a <;> simp [kinkProfile, e1, e2]
  rw [h.deriv_eq]
  have hd : HasDerivAt (fun w : ℝ => 1 + 2 * w) (2 * 1) (-1 / 2) :=
    ((hasDerivAt_id' (-1 / 2 : ℝ)).const_mul 2).const_add 1
  rw [hd.deriv]
  norm_num

/-- The height function that decides the overcrossings of the kinked circles: at the top kink the
branch on the right passes over exactly if `r₁` is true, at the bottom kink exactly if `r₂` is
true. -/
def kinkHeight (r₁ r₂ : Bool) (w : ℝ) : ℝ :=
  (boolSign r₁ + boolSign r₂) / 2 + (boolSign r₁ - boolSign r₂) * w

/-- The value of the height function at the top kink. -/
theorem kinkHeight_half (r₁ r₂ : Bool) : kinkHeight r₁ r₂ (1 / 2) = boolSign r₁ := by
  unfold kinkHeight
  ring

/-- The value of the height function at the bottom kink. -/
theorem kinkHeight_neg_half (r₁ r₂ : Bool) : kinkHeight r₁ r₂ (-1 / 2) = boolSign r₂ := by
  unfold kinkHeight
  ring

/-- At each zero of a kink profile its derivative and the height function do not vanish. -/
theorem kinkProfile_regular (a b r₁ r₂ : Bool) (w : ℝ) (h : kinkProfile a b w = 0) :
    deriv (kinkProfile a b) w ≠ 0 ∧ kinkHeight r₁ r₂ w ≠ 0 := by
  rcases (kinkProfile_eq_zero_iff a b).1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [deriv_kinkProfile_half, kinkHeight_half]
    exact ⟨by norm_num, boolSign_ne_zero r₁⟩
  · rw [deriv_kinkProfile_neg_half, kinkHeight_neg_half]
    exact ⟨by norm_num, boolSign_ne_zero r₂⟩

/-! ### The arc and the disc of the moves -/

/-- Half the length of the arc of the circle on which the kinks are made: the arc is
`[-kinkArc, kinkArc]`, the set of the parameters with `cos t ≥ -24/25`. -/
def kinkArc : ℝ := Real.arccos (-24 / 25)

/-- The centre of the disc in which the kinks are made; its radius is `197/100`. -/
def kinkCentre : EuclideanSpace ℝ (Fin 2) := !₂[99 / 100, 0]

/-- The cosine of the half-length of the arc. -/
theorem cos_kinkArc : Real.cos kinkArc = -24 / 25 :=
  Real.cos_arccos (by norm_num) (by norm_num)

/-- The half-length of the arc is less than `π`. -/
theorem kinkArc_lt_pi : kinkArc < Real.pi :=
  Real.arccos_lt_pi.2 (by norm_num)

/-- The square root of three is less than `48/25`. -/
theorem sqrt_three_lt : Real.sqrt 3 < 48 / 25 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- The square of the square root of three. -/
theorem sqrt_three_mul_self : Real.sqrt 3 * Real.sqrt 3 = 3 :=
  Real.mul_self_sqrt (by norm_num)

/-- The square root of three is positive. -/
theorem sqrt_three_pos : 0 < Real.sqrt 3 :=
  Real.sqrt_pos.2 (by norm_num)

/-- The sine of `5π/6`. -/
theorem sin_five_pi_div_six : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
  rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub, Real.sin_pi_div_six]

/-- The cosine of `5π/6`. -/
theorem cos_five_pi_div_six : Real.cos (5 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
  rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six]

/-- The arc reaches beyond the parameter `5π/6`. -/
theorem five_pi_div_six_lt_kinkArc : 5 * Real.pi / 6 < kinkArc := by
  have h := Real.arccos_lt_arccos (x := -24 / 25) (y := Real.cos (5 * Real.pi / 6))
    (by norm_num) (by rw [cos_five_pi_div_six]; linarith [sqrt_three_lt]) (Real.cos_le_one _)
  rwa [Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at h

/-- The half-length of the arc is positive. -/
theorem kinkArc_pos : 0 < kinkArc :=
  lt_trans (by positivity) five_pi_div_six_lt_kinkArc

/-- A point of the circle lies on the closed arc exactly if its cosine is at least `-24/25`. -/
theorem exists_mem_Icc_kinkArc_iff (u : ℝ) :
    (∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc (-kinkArc) kinkArc) ↔ -24 / 25 ≤ Real.cos u := by
  rw [exists_int_add_mem_Icc_iff kinkArc_pos.le kinkArc_lt_pi.le, cos_kinkArc]

/-- A point of the circle lies on the open arc exactly if its cosine is more than `-24/25`. -/
theorem exists_mem_Ioo_kinkArc_iff (u : ℝ) :
    (∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (-kinkArc) kinkArc) ↔ -24 / 25 < Real.cos u := by
  rw [exists_int_add_mem_Ioo_iff kinkArc_pos.le kinkArc_lt_pi.le, cos_kinkArc]

/-- The arc is shorter than the whole circle. -/
theorem kinkArc_sub_lt : kinkArc - -kinkArc < 2 * Real.pi := by
  linarith [kinkArc_lt_pi]

/-- The parameters `π/6`, `5π/6`, `-5π/6` and `-π/6` of the kinks lie on the arc. -/
theorem kink_params_mem :
    Real.pi / 6 ∈ Set.Icc (-kinkArc) kinkArc ∧ 5 * Real.pi / 6 ∈ Set.Icc (-kinkArc) kinkArc ∧
      -(5 * Real.pi / 6) ∈ Set.Icc (-kinkArc) kinkArc ∧
      -(Real.pi / 6) ∈ Set.Icc (-kinkArc) kinkArc := by
  have h := five_pi_div_six_lt_kinkArc
  have hp := Real.pi_pos
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- Two pairs of parameters of an arc shorter than the whole circle, each pair with equal sines
and opposite cosines and written in increasing order, coincide if their sines agree. -/
theorem pair_eq_of_sin_eq {lo hi s t a b : ℝ} (hlen : hi - lo < 2 * Real.pi)
    (hs : s ∈ Set.Icc lo hi) (ht : t ∈ Set.Icc lo hi) (ha : a ∈ Set.Icc lo hi)
    (hb : b ∈ Set.Icc lo hi) (hab : a < b) (hst : s < t) (hsab : Real.sin a = Real.sin b)
    (hcab : Real.cos a = -Real.cos b) (h1 : Real.sin s = Real.sin t)
    (h2 : Real.cos s = -Real.cos t) (h3 : Real.sin s = Real.sin a) : s = a ∧ t = b := by
  have hsq : Real.cos s ^ 2 = Real.cos a ^ 2 := by
    have e1 := Real.sin_sq_add_cos_sq s
    have e2 := Real.sin_sq_add_cos_sq a
    rw [h3] at e1
    linarith
  have hcc : (Real.cos s - Real.cos a) * (Real.cos s + Real.cos a) = 0 := by nlinarith
  rcases mul_eq_zero.1 hcc with h | h
  · have hsa : s = a := eq_of_sin_eq_of_cos_eq_of_mem hlen hs ha h3 (by linarith)
    have htb : t = b :=
      eq_of_sin_eq_of_cos_eq_of_mem hlen ht hb (by rw [← h1, h3, hsab]) (by linarith)
    exact ⟨hsa, htb⟩
  · have hsb : s = b :=
      eq_of_sin_eq_of_cos_eq_of_mem hlen hs hb (by rw [h3, hsab]) (by linarith)
    have hta : t = a := eq_of_sin_eq_of_cos_eq_of_mem hlen ht ha (by rw [← h1, h3]) (by linarith)
    rw [hsb, hta] at hst
    exact absurd hst (not_lt.2 hab.le)

section Disc

variable {φ : ℝ → ℝ}

/-- A parameter off the open arc has sine at most `3/10` in absolute value. -/
theorem abs_sin_le_of_cos_le {t : ℝ} (h : Real.cos t ≤ -24 / 25) : |Real.sin t| ≤ 3 / 10 := by
  have hsq := Real.sin_sq_add_cos_sq t
  rw [abs_le]
  constructor <;> nlinarith

/-- A profile curve whose profile is `1` on `|w| ≤ 3/10` and between `-1` and `1` on `[-1, 1]`
meets the closed disc with centre `kinkCentre` and radius `197/100` exactly in the points with
`cos t ≥ -24/25`. -/
theorem profCurve_mem_closedBall_iff (hφ1 : ∀ w, |w| ≤ 3 / 10 → φ w = 1)
    (hφ2 : ∀ w ∈ Set.Icc (-1 : ℝ) 1, |φ w| ≤ 1) (t : ℝ) :
    profCurve φ t ∈ Metric.closedBall kinkCentre (197 / 100) ↔ -24 / 25 ≤ Real.cos t := by
  rw [profCurve_apply, kinkCentre, mk_mem_closedBall_iff (by norm_num)]
  have hsq := Real.sin_sq_add_cos_sq t
  rcases le_or_gt |Real.sin t| (3 / 10) with h | h
  · rw [hφ1 _ h]
    constructor <;> intro h' <;> nlinarith
  · have hx : |Real.cos t * φ (Real.sin t)| ≤ |Real.cos t| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (hφ2 _ ⟨Real.neg_one_le_sin t, Real.sin_le_one t⟩)
    have hs2 : 9 / 100 < Real.sin t ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (Real.sin t)]
    have hc : |Real.cos t| < 24 / 25 := by
      rw [abs_lt]
      constructor <;> nlinarith
    have hx2 : (Real.cos t * φ (Real.sin t)) ^ 2 ≤ Real.cos t ^ 2 := sq_le_sq.2 hx
    obtain ⟨hx3, hx4⟩ := abs_lt.1 (lt_of_le_of_lt hx hc)
    obtain ⟨hc3, hc4⟩ := abs_lt.1 hc
    constructor
    · intro _
      linarith
    · intro _
      nlinarith

/-- A profile curve whose profile is `1` on `|w| ≤ 3/10` and between `-1` and `1` on `[-1, 1]`
meets the open disc with centre `kinkCentre` and radius `197/100` exactly in the points with
`cos t > -24/25`. -/
theorem profCurve_mem_ball_iff (hφ1 : ∀ w, |w| ≤ 3 / 10 → φ w = 1)
    (hφ2 : ∀ w ∈ Set.Icc (-1 : ℝ) 1, |φ w| ≤ 1) (t : ℝ) :
    profCurve φ t ∈ Metric.ball kinkCentre (197 / 100) ↔ -24 / 25 < Real.cos t := by
  rw [profCurve_apply, kinkCentre, mk_mem_ball_iff (by norm_num)]
  have hsq := Real.sin_sq_add_cos_sq t
  rcases le_or_gt |Real.sin t| (3 / 10) with h | h
  · rw [hφ1 _ h]
    constructor <;> intro h' <;> nlinarith
  · have hx : |Real.cos t * φ (Real.sin t)| ≤ |Real.cos t| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (hφ2 _ ⟨Real.neg_one_le_sin t, Real.sin_le_one t⟩)
    have hs2 : 9 / 100 < Real.sin t ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (Real.sin t)]
    have hc : |Real.cos t| < 24 / 25 := by
      rw [abs_lt]
      constructor <;> nlinarith
    have hx2 : (Real.cos t * φ (Real.sin t)) ^ 2 ≤ Real.cos t ^ 2 := sq_le_sq.2 hx
    obtain ⟨hx3, hx4⟩ := abs_lt.1 (lt_of_le_of_lt hx hc)
    obtain ⟨hc3, hc4⟩ := abs_lt.1 hc
    constructor
    · intro _
      linarith
    · intro _
      nlinarith

end Disc

/-! ### The kinked circles -/

/-- The knot diagram on the round circle with a kink at the top if `a` is true and a kink at the
bottom if `b` is true: the curve `t ↦ (cos t · kinkProfile a b (sin t), sin t)`.  Its crossings
are the point `(0, 1/2)`, passed at the parameters `π/6` and `5π/6`, if `a` is true, and the point
`(0, -1/2)`, passed at `-5π/6` and `-π/6`, if `b` is true.  At the top crossing the branch on the
right (through `π/6`) passes over exactly if `r₁` is true; at the bottom crossing the branch on the
right (through `-π/6`) passes over exactly if `r₂` is true.  Both loops turn clockwise. -/
def kinkDiagram (a b r₁ r₂ : Bool) : PlaneDiagram 1 :=
  profDiagram (kinkProfile a b) (kinkHeight r₁ r₂) (contDiff_kinkProfile a b)
    (kinkProfile_one_ne_zero a b) (kinkProfile_neg_one_ne_zero a b)
    (kinkProfile_regular a b r₁ r₂)

section

variable (a b r₁ r₂ : Bool) (i j : Fin 1)

/-- The curve of a kinked circle. -/
theorem kinkDiagram_apply (t : ℝ) :
    kinkDiagram a b r₁ r₂ i t = !₂[Real.cos t * kinkProfile a b (Real.sin t), Real.sin t] := rfl

/-- The diagram without kinks is the round circle. -/
theorem kinkDiagram_false_false_apply (t : ℝ) :
    kinkDiagram false false r₁ r₂ i t = !₂[Real.cos t, Real.sin t] := by
  rw [kinkDiagram_apply]
  simp [kinkProfile]

/-- Off the open arc a kinked circle is the round circle and has no overcrossing. -/
theorem kinkDiagram_of_not_mem {u : ℝ}
    (hu : ¬ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (-kinkArc) kinkArc) :
    kinkDiagram a b r₁ r₂ i u = !₂[Real.cos u, Real.sin u] ∧
      ¬ (kinkDiagram a b r₁ r₂).IsOver i u := by
  rw [exists_mem_Ioo_kinkArc_iff, not_lt] at hu
  have h1 : kinkProfile a b (Real.sin u) = 1 := kinkProfile_of_abs_le a b (abs_sin_le_of_cos_le hu)
  constructor
  · rw [kinkDiagram_apply, h1, mul_one]
  · intro ho
    have h0 := ((profDiagram_isOver_iff _ _ _ _ _ _ i u).1 ho).1
    rw [h1] at h0
    exact one_ne_zero h0

/-- A kinked circle meets the closed disc exactly in the closed arc. -/
theorem kinkDiagram_mem_closedBall_iff (u : ℝ) :
    kinkDiagram a b r₁ r₂ i u ∈ Metric.closedBall kinkCentre (197 / 100) ↔
      ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc (-kinkArc) kinkArc := by
  rw [exists_mem_Icc_kinkArc_iff]
  exact profCurve_mem_closedBall_iff (fun w => kinkProfile_of_abs_le a b)
    (fun w => abs_kinkProfile_le_one a b) u

/-- A kinked circle meets the open disc exactly in the open arc. -/
theorem kinkDiagram_mem_ball_iff (u : ℝ) :
    kinkDiagram a b r₁ r₂ i u ∈ Metric.ball kinkCentre (197 / 100) ↔
      ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (-kinkArc) kinkArc := by
  rw [exists_mem_Ioo_kinkArc_iff]
  exact profCurve_mem_ball_iff (fun w => kinkProfile_of_abs_le a b)
    (fun w => abs_kinkProfile_le_one a b) u

/-- The double points of a kinked circle on the arc: two parameters `s < t` of the arc have the
same image exactly if they are the parameters `-5π/6`, `-π/6` of the bottom kink or the parameters
`π/6`, `5π/6` of the top kink. -/
theorem kinkDiagram_eq_iff_of_mem {s t : ℝ} (hs : s ∈ Set.Icc (-kinkArc) kinkArc)
    (ht : t ∈ Set.Icc (-kinkArc) kinkArc) (hst : s < t) :
    kinkDiagram a b r₁ r₂ i s = kinkDiagram a b r₁ r₂ j t ↔
      b = true ∧ s = -(5 * Real.pi / 6) ∧ t = -(Real.pi / 6) ∨
        a = true ∧ s = Real.pi / 6 ∧ t = 5 * Real.pi / 6 := by
  obtain ⟨m1, m2, m3, m4⟩ := kink_params_mem
  have hp := Real.pi_pos
  have key := profCurve_eq_iff_of_mem (φ := kinkProfile a b) kinkArc_sub_lt hs ht hst
  have e : kinkDiagram a b r₁ r₂ i s = kinkDiagram a b r₁ r₂ j t ↔
      profCurve (kinkProfile a b) s = profCurve (kinkProfile a b) t := Iff.rfl
  rw [e, key, kinkProfile_eq_zero_iff]
  constructor
  · rintro ⟨h1, h2, ⟨ha, h3⟩ | ⟨hb, h3⟩⟩
    · right
      refine ⟨ha, pair_eq_of_sin_eq kinkArc_sub_lt hs ht m1 m2 (by linarith) hst ?_ ?_ h1 h2 ?_⟩
      · rw [Real.sin_pi_div_six, sin_five_pi_div_six]
      · rw [Real.cos_pi_div_six, cos_five_pi_div_six, neg_neg]
      · rw [h3, Real.sin_pi_div_six]
    · left
      refine ⟨hb, pair_eq_of_sin_eq kinkArc_sub_lt hs ht m3 m4 (by linarith) hst ?_ ?_ h1 h2 ?_⟩
      · rw [Real.sin_neg, Real.sin_neg, Real.sin_pi_div_six, sin_five_pi_div_six]
      · rw [Real.cos_neg, Real.cos_neg, Real.cos_pi_div_six, cos_five_pi_div_six]
      · rw [h3, Real.sin_neg, sin_five_pi_div_six]
        norm_num
  · rintro (⟨hb, rfl, rfl⟩ | ⟨ha, rfl, rfl⟩)
    · refine ⟨?_, ?_, Or.inr ⟨hb, ?_⟩⟩
      · rw [Real.sin_neg, Real.sin_neg, Real.sin_pi_div_six, sin_five_pi_div_six]
      · rw [Real.cos_neg, Real.cos_neg, Real.cos_pi_div_six, cos_five_pi_div_six]
      · rw [Real.sin_neg, sin_five_pi_div_six]
        norm_num
    · refine ⟨?_, ?_, Or.inl ⟨ha, ?_⟩⟩
      · rw [Real.sin_pi_div_six, sin_five_pi_div_six]
      · rw [Real.cos_pi_div_six, cos_five_pi_div_six, neg_neg]
      · rw [Real.sin_pi_div_six]

/-- The overcrossings of a kinked circle: the branch through `t` is chosen exactly if it passes
the top kink (`sin t = 1/2`) on the side named by `r₁`, or the bottom kink (`sin t = -1/2`) on the
side named by `r₂`. -/
theorem kinkDiagram_isOver_iff (t : ℝ) :
    (kinkDiagram a b r₁ r₂).IsOver i t ↔
      a = true ∧ Real.sin t = 1 / 2 ∧ 0 < Real.cos t * boolSign r₁ ∨
        b = true ∧ Real.sin t = -1 / 2 ∧ 0 < Real.cos t * boolSign r₂ := by
  have e : (kinkDiagram a b r₁ r₂).IsOver i t ↔ kinkProfile a b (Real.sin t) = 0 ∧
      0 < Real.cos t * kinkHeight r₁ r₂ (Real.sin t) := profDiagram_isOver_iff _ _ _ _ _ _ i t
  rw [e, kinkProfile_eq_zero_iff]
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

end

/-! ### The two kinks in coordinates -/

section

variable (a b r₁ r₂ : Bool) (i : Fin 1)

/-- The sine of `-5π/6`. -/
theorem sin_neg_five_pi_div_six : Real.sin (-(5 * Real.pi / 6)) = -1 / 2 := by
  rw [Real.sin_neg, sin_five_pi_div_six]
  norm_num

/-- The sine of `-π/6`. -/
theorem sin_neg_pi_div_six : Real.sin (-(Real.pi / 6)) = -1 / 2 := by
  rw [Real.sin_neg, Real.sin_pi_div_six]
  norm_num

/-- A profile with a kink at the top vanishes at `1/2`. -/
theorem kinkProfile_half : kinkProfile true b (1 / 2) = 0 :=
  (kinkProfile_eq_zero_iff true b).2 (Or.inl ⟨rfl, rfl⟩)

/-- A profile with a kink at the bottom vanishes at `-1/2`. -/
theorem kinkProfile_neg_half : kinkProfile a true (-1 / 2) = 0 :=
  (kinkProfile_eq_zero_iff a true).2 (Or.inr ⟨rfl, rfl⟩)

/-- The top kink is passed at the parameter `π/6`. -/
theorem kinkDiagram_pi_div_six : kinkDiagram true b r₁ r₂ i (Real.pi / 6) = !₂[0, 1 / 2] := by
  rw [kinkDiagram_apply, Real.sin_pi_div_six, kinkProfile_half, mul_zero]

/-- The top kink is passed at the parameter `5π/6`. -/
theorem kinkDiagram_five_pi_div_six :
    kinkDiagram true b r₁ r₂ i (5 * Real.pi / 6) = !₂[0, 1 / 2] := by
  rw [kinkDiagram_apply, sin_five_pi_div_six, kinkProfile_half, mul_zero]

/-- The bottom kink is passed at the parameter `-5π/6`. -/
theorem kinkDiagram_neg_five_pi_div_six :
    kinkDiagram a true r₁ r₂ i (-(5 * Real.pi / 6)) = !₂[0, -1 / 2] := by
  rw [kinkDiagram_apply, sin_neg_five_pi_div_six, kinkProfile_neg_half, mul_zero]

/-- The bottom kink is passed at the parameter `-π/6`. -/
theorem kinkDiagram_neg_pi_div_six :
    kinkDiagram a true r₁ r₂ i (-(Real.pi / 6)) = !₂[0, -1 / 2] := by
  rw [kinkDiagram_apply, sin_neg_pi_div_six, kinkProfile_neg_half, mul_zero]

/-- At the top kink the branch through `π/6` passes over exactly if `r₁` is true. -/
theorem kinkDiagram_isOver_pi_div_six :
    (kinkDiagram true b r₁ r₂).IsOver i (Real.pi / 6) ↔ r₁ = true := by
  rw [kinkDiagram_isOver_iff, Real.sin_pi_div_six, Real.cos_pi_div_six]
  have h3 := sqrt_three_pos
  constructor
  · rintro (⟨-, -, h⟩ | ⟨-, h, -⟩)
    · exact boolSign_pos_iff.1 ((mul_pos_iff_of_pos_left (by positivity)).1 h)
    · norm_num at h
  · intro h
    exact Or.inl ⟨rfl, rfl, mul_pos (by positivity) (boolSign_pos_iff.2 h)⟩

/-- At the top kink the branch through `5π/6` passes over exactly if `r₁` is false. -/
theorem kinkDiagram_isOver_five_pi_div_six :
    (kinkDiagram true b r₁ r₂).IsOver i (5 * Real.pi / 6) ↔ r₁ = false := by
  rw [kinkDiagram_isOver_iff, sin_five_pi_div_six, cos_five_pi_div_six]
  have h3 := sqrt_three_pos
  constructor
  · rintro (⟨-, -, h⟩ | ⟨-, h, -⟩)
    · exact boolSign_neg_iff.1 (by nlinarith)
    · norm_num at h
  · intro h
    exact Or.inl ⟨rfl, rfl, by nlinarith [boolSign_neg_iff.2 h]⟩

/-- The velocity of a circle with a kink at the top, at the parameter `π/6`. -/
theorem deriv_kinkDiagram_pi_div_six :
    deriv (kinkDiagram true b r₁ r₂ i) (Real.pi / 6) = !₂[-3 / 2, Real.sqrt 3 / 2] := by
  have h := deriv_profCurve (contDiff_kinkProfile true b) (Real.pi / 6)
  rw [Real.sin_pi_div_six, Real.cos_pi_div_six, deriv_kinkProfile_half, kinkProfile_half] at h
  have hx : -(1 / 2 : ℝ) * 0 + Real.sqrt 3 / 2 * (-2 * (Real.sqrt 3 / 2)) = -3 / 2 := by
    linear_combination (-1 / 2 : ℝ) * sqrt_three_mul_self
  rw [hx] at h
  exact h

/-- The velocity of a circle with a kink at the top, at the parameter `5π/6`. -/
theorem deriv_kinkDiagram_five_pi_div_six :
    deriv (kinkDiagram true b r₁ r₂ i) (5 * Real.pi / 6) = !₂[-3 / 2, -(Real.sqrt 3 / 2)] := by
  have h := deriv_profCurve (contDiff_kinkProfile true b) (5 * Real.pi / 6)
  rw [sin_five_pi_div_six, cos_five_pi_div_six, deriv_kinkProfile_half, kinkProfile_half] at h
  have hx : -(1 / 2 : ℝ) * 0 + -(Real.sqrt 3 / 2) * (-2 * -(Real.sqrt 3 / 2)) = -3 / 2 := by
    linear_combination (-1 / 2 : ℝ) * sqrt_three_mul_self
  rw [hx] at h
  exact h

/-- The velocity of a circle with a kink at the bottom, at the parameter `-5π/6`. -/
theorem deriv_kinkDiagram_neg_five_pi_div_six :
    deriv (kinkDiagram a true r₁ r₂ i) (-(5 * Real.pi / 6)) =
      !₂[3 / 2, -(Real.sqrt 3 / 2)] := by
  have h := deriv_profCurve (contDiff_kinkProfile a true) (-(5 * Real.pi / 6))
  rw [sin_neg_five_pi_div_six, Real.cos_neg, cos_five_pi_div_six, deriv_kinkProfile_neg_half,
    kinkProfile_neg_half] at h
  have hx : -(-1 / 2 : ℝ) * 0 + -(Real.sqrt 3 / 2) * (2 * -(Real.sqrt 3 / 2)) = 3 / 2 := by
    linear_combination (1 / 2 : ℝ) * sqrt_three_mul_self
  rw [hx] at h
  exact h

/-- The velocity of a circle with a kink at the bottom, at the parameter `-π/6`. -/
theorem deriv_kinkDiagram_neg_pi_div_six :
    deriv (kinkDiagram a true r₁ r₂ i) (-(Real.pi / 6)) = !₂[3 / 2, Real.sqrt 3 / 2] := by
  have h := deriv_profCurve (contDiff_kinkProfile a true) (-(Real.pi / 6))
  rw [sin_neg_pi_div_six, Real.cos_neg, Real.cos_pi_div_six, deriv_kinkProfile_neg_half,
    kinkProfile_neg_half] at h
  have hx : -(-1 / 2 : ℝ) * 0 + Real.sqrt 3 / 2 * (2 * (Real.sqrt 3 / 2)) = 3 / 2 := by
    linear_combination (1 / 2 : ℝ) * sqrt_three_mul_self
  rw [hx] at h
  exact h

/-- The determinant of the velocities at the two parameters of the top kink: it is positive, the
loop turns clockwise. -/
theorem planeDet_deriv_kinkDiagram_top :
    planeDet (deriv (kinkDiagram true b r₁ r₂ i) (Real.pi / 6))
      (deriv (kinkDiagram true b r₁ r₂ i) (5 * Real.pi / 6)) = 3 * Real.sqrt 3 / 2 := by
  rw [deriv_kinkDiagram_pi_div_six, deriv_kinkDiagram_five_pi_div_six, planeDet_mk]
  ring

/-- The determinant of the velocities at the two parameters of the bottom kink: it is positive,
the loop turns clockwise. -/
theorem planeDet_deriv_kinkDiagram_bottom :
    planeDet (deriv (kinkDiagram a true r₁ r₂ i) (-(5 * Real.pi / 6)))
      (deriv (kinkDiagram a true r₁ r₂ i) (-(Real.pi / 6))) = 3 * Real.sqrt 3 / 2 := by
  rw [deriv_kinkDiagram_neg_five_pi_div_six, deriv_kinkDiagram_neg_pi_div_six, planeDet_mk]
  ring

/-! ### Crossings and writhe of the kinked circles -/

/-- The crossings of a kinked circle: `(0, 1/2)` if there is a kink at the top, `(0, -1/2)` if
there is a kink at the bottom. -/
theorem crossings_kinkDiagram :
    (kinkDiagram a b r₁ r₂).crossings =
      {p | a = true ∧ p = !₂[0, 1 / 2] ∨ b = true ∧ p = !₂[0, -1 / 2]} := by
  rw [kinkDiagram, crossings_profDiagram]
  ext p
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, h0, -, -, rfl⟩
    rcases (kinkProfile_eq_zero_iff a b).1 h0 with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
    · exact Or.inl ⟨ha, rfl⟩
    · exact Or.inr ⟨hb, rfl⟩
  · rintro (⟨ha, rfl⟩ | ⟨hb, rfl⟩)
    · exact ⟨1 / 2, (kinkProfile_eq_zero_iff a b).2 (Or.inl ⟨ha, rfl⟩), by norm_num, by norm_num,
        rfl⟩
    · exact ⟨-1 / 2, (kinkProfile_eq_zero_iff a b).2 (Or.inr ⟨hb, rfl⟩), by norm_num, by norm_num,
        rfl⟩

/-- The round circle has no crossing. -/
theorem crossings_kinkDiagram_false_false : (kinkDiagram false false r₁ r₂).crossings = ∅ := by
  rw [crossings_kinkDiagram]
  simp

/-- The circle with a kink at the top has one crossing. -/
theorem crossings_kinkDiagram_true_false :
    (kinkDiagram true false r₁ r₂).crossings = {!₂[0, 1 / 2]} := by
  rw [crossings_kinkDiagram]
  ext p
  simp

/-- The circle with two kinks has two crossings. -/
theorem crossings_kinkDiagram_true_true :
    (kinkDiagram true true r₁ r₂).crossings = {!₂[0, 1 / 2], !₂[0, -1 / 2]} := by
  rw [crossings_kinkDiagram]
  ext p
  simp

/-- The two kinks lie at different points. -/
theorem kink_points_ne : (!₂[0, 1 / 2] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[0, -1 / 2] := by
  intro h
  have h1 : (1 / 2 : ℝ) = -1 / 2 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h
  norm_num at h1

/-- The round circle has crossing number zero. -/
theorem crossingNumber_kinkDiagram_false_false :
    (kinkDiagram false false r₁ r₂).crossingNumber = 0 := by
  rw [PlaneDiagram.crossingNumber, crossings_kinkDiagram_false_false, Set.ncard_empty]

/-- The circle with a kink at the top has crossing number one. -/
theorem crossingNumber_kinkDiagram_true_false :
    (kinkDiagram true false r₁ r₂).crossingNumber = 1 := by
  rw [PlaneDiagram.crossingNumber, crossings_kinkDiagram_true_false, Set.ncard_singleton]

/-- The circle with two kinks has crossing number two. -/
theorem crossingNumber_kinkDiagram_true_true :
    (kinkDiagram true true r₁ r₂).crossingNumber = 2 := by
  rw [PlaneDiagram.crossingNumber, crossings_kinkDiagram_true_true, Set.ncard_pair kink_points_ne]

/-- The sign of the top kink: positive exactly if the branch on the right passes over. -/
theorem localWrithe_kinkDiagram_top :
    (kinkDiagram true b r₁ r₂).localWrithe !₂[0, 1 / 2] = bif r₁ then 1 else -1 := by
  have h := localWrithe_profDiagram (kinkProfile true b) (kinkHeight r₁ r₂)
    (contDiff_kinkProfile true b) (kinkProfile_one_ne_zero true b)
    (kinkProfile_neg_one_ne_zero true b) (kinkProfile_regular true b r₁ r₂) (w := 1 / 2)
    (kinkProfile_half b) (by norm_num) (by norm_num)
  rw [kinkHeight_half, deriv_kinkProfile_half] at h
  rw [kinkDiagram, h]
  cases r₁ <;> norm_num [boolSign]

/-- The sign of the bottom kink: positive exactly if the branch on the left passes over. -/
theorem localWrithe_kinkDiagram_bottom :
    (kinkDiagram a true r₁ r₂).localWrithe !₂[0, -1 / 2] = bif r₂ then -1 else 1 := by
  have h := localWrithe_profDiagram (kinkProfile a true) (kinkHeight r₁ r₂)
    (contDiff_kinkProfile a true) (kinkProfile_one_ne_zero a true)
    (kinkProfile_neg_one_ne_zero a true) (kinkProfile_regular a true r₁ r₂) (w := -1 / 2)
    (kinkProfile_neg_half a) (by norm_num) (by norm_num)
  rw [kinkHeight_neg_half, deriv_kinkProfile_neg_half] at h
  rw [kinkDiagram, h]
  cases r₂ <;> norm_num [boolSign]

/-- The round circle has writhe zero. -/
theorem writhe_kinkDiagram_false_false : (kinkDiagram false false r₁ r₂).writhe = 0 := by
  rw [PlaneDiagram.writhe, crossings_kinkDiagram_false_false, finsum_mem_empty]

/-- The writhe of the circle with a kink at the top. -/
theorem writhe_kinkDiagram_true_false :
    (kinkDiagram true false r₁ r₂).writhe = bif r₁ then 1 else -1 := by
  rw [PlaneDiagram.writhe, crossings_kinkDiagram_true_false, finsum_mem_singleton,
    localWrithe_kinkDiagram_top]

/-- The writhe of the circle with two kinks: zero exactly if the same side passes over at both
kinks. -/
theorem writhe_kinkDiagram_true_true :
    (kinkDiagram true true r₁ r₂).writhe = (bif r₁ then 1 else -1) + bif r₂ then -1 else 1 := by
  rw [PlaneDiagram.writhe, crossings_kinkDiagram_true_true, finsum_mem_pair kink_points_ne,
    localWrithe_kinkDiagram_top, localWrithe_kinkDiagram_bottom]

end

end Witness

end Diagram
