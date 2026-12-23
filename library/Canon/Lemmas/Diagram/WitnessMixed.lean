/-
A closed plane curve with two kinks whose loops turn opposite ways, and the knot diagrams on it.
-/
import Canon.Lemmas.Diagram.WitnessKink

/-!
# The circle with two kinks on opposite sides

The round circle with a kink at the top, made by turning over the cap above the height `1/2`, and
a second kink at the bottom, made by pulling the lowest point of the circle through the centre:
near the bottom the point of the circle with parameter `t` is moved along its radius, its distance
from the centre being multiplied by a factor that is negative below the height `-4/5`.  The loop
of the top kink turns clockwise and lies outside the circle; the loop of the bottom kink turns
counterclockwise and lies inside.  So the two curls lie on opposite sides of the strand.

## Main definitions

* `Diagram.Witness.dipFactor`: the radial factor, `1` above the height `-3/10` and `w + 4/5` below
  the height `-2/5`.
* `Diagram.Witness.mixCurve`: the curve.
* `Diagram.Witness.mixDiagram r₁ r₂`: the knot diagram on this curve; at the top crossing `(0, 1/2)`
  the branch on the right passes over exactly if `r₁` is true, at the bottom crossing `(0, 0)` the
  branch on the right passes over exactly if `r₂` is true.

## Main results

* `Diagram.Witness.mixDiagram_changed`, `Diagram.Witness.mixDiagram_doublePoints`: the diagram
  differs from the round circle only inside the disc of the kinks, where its arc has exactly two
  double points.
* `Diagram.Witness.planeDet_deriv_mixDiagram_not_iff_of_lt`: two loops of the diagram passed one
  after the other within one turn never turn the same way.
-/

open scoped ContDiff Topology

noncomputable section

namespace Diagram

namespace Witness

/-! ### The radial factor -/

/-- The radial factor of the curve with two kinks on opposite sides: `1` for `-3/10 ≤ w`,
`w + 4/5` for `w ≤ -2/5`. -/
def dipFactor (w : ℝ) : ℝ := 1 - cut (-w) * (1 / 5 - w)

/-- The radial factor is smooth. -/
theorem contDiff_dipFactor : ContDiff ℝ ∞ dipFactor :=
  contDiff_const.sub ((contDiff_cut.comp contDiff_neg).mul (contDiff_const.sub contDiff_id))

/-- The radial factor is `1` above `-3/10`. -/
theorem dipFactor_of_ge {w : ℝ} (h : -3 / 10 ≤ w) : dipFactor w = 1 := by
  rw [dipFactor, cut_of_le (by linarith)]
  ring

/-- The radial factor is `w + 4/5` below `-2/5`. -/
theorem dipFactor_of_le {w : ℝ} (h : w ≤ -2 / 5) : dipFactor w = w + 4 / 5 := by
  rw [dipFactor, cut_of_ge (by linarith)]
  ring

/-- The radial factor is positive above `-4/5`. -/
theorem dipFactor_pos {w : ℝ} (h : -4 / 5 < w) : 0 < dipFactor w := by
  rcases le_or_gt w (-2 / 5) with h1 | h1
  · rw [dipFactor_of_le h1]
    linarith
  · have hc1 := cut_le_one (-w)
    have hc0 := cut_nonneg (-w)
    unfold dipFactor
    rcases le_or_gt (1 / 5 - w) 0 with h2 | h2
    · nlinarith
    · nlinarith

/-- The radial factor is at most `1`. -/
theorem dipFactor_le_one (w : ℝ) : dipFactor w ≤ 1 := by
  rcases le_or_gt (-3 / 10) w with h1 | h1
  · rw [dipFactor_of_ge h1]
  · have hc0 := cut_nonneg (-w)
    unfold dipFactor
    nlinarith

/-- The radial factor is at least `-1/5` on the heights of the circle. -/
theorem neg_one_fifth_le_dipFactor {w : ℝ} (h : -1 ≤ w) : -(1 / 5) ≤ dipFactor w := by
  rcases le_or_gt w (-4 / 5) with h1 | h1
  · rw [dipFactor_of_le (by linarith)]
    linarith
  · exact le_trans (by norm_num) (dipFactor_pos h1).le

/-- The radial factor vanishes exactly at `-4/5`. -/
theorem dipFactor_eq_zero_iff {w : ℝ} : dipFactor w = 0 ↔ w = -4 / 5 := by
  constructor
  · intro h
    rcases lt_trichotomy w (-4 / 5) with h1 | h1 | h1
    · rw [dipFactor_of_le (by linarith)] at h
      linarith
    · exact h1
    · exact absurd h (dipFactor_pos h1).ne'
  · rintro rfl
    rw [dipFactor_of_le (by norm_num)]
    norm_num

/-- The radial factor is negative only below `-4/5`. -/
theorem lt_of_dipFactor_neg {w : ℝ} (h : dipFactor w < 0) : w < -4 / 5 := by
  by_contra h1
  rw [not_lt] at h1
  rcases h1.eq_or_lt with h2 | h2
  · rw [dipFactor_eq_zero_iff.2 h2.symm] at h
    exact lt_irrefl _ h
  · exact absurd (dipFactor_pos h2) (not_lt.2 h.le)

/-- The derivative of the radial factor at its zero. -/
theorem deriv_dipFactor : deriv dipFactor (-4 / 5) = 1 := by
  have h : dipFactor =ᶠ[𝓝 (-4 / 5)] fun w => w + 4 / 5 := by
    filter_upwards [gt_mem_nhds (show (-4 / 5 : ℝ) < -2 / 5 by norm_num)] with w hw
    exact dipFactor_of_le hw.le
  rw [h.deriv_eq]
  simp

/-! ### Radial curves -/

/-- The radial curve of `ψ`: the point of the unit circle with parameter `t` is moved along its
radius, its distance from the centre being multiplied by `ψ (sin t)`. -/
def radCurve (ψ : ℝ → ℝ) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  planeCurve (fun t => Real.cos t * ψ (Real.sin t)) (fun t => Real.sin t * ψ (Real.sin t))

/-- The velocity of a radial curve. -/
theorem hasDerivAt_radCurve {ψ : ℝ → ℝ} {ψ' t : ℝ} (hψ : HasDerivAt ψ ψ' (Real.sin t)) :
    HasDerivAt (radCurve ψ)
      !₂[-Real.sin t * ψ (Real.sin t) + Real.cos t * (ψ' * Real.cos t),
        Real.cos t * ψ (Real.sin t) + Real.sin t * (ψ' * Real.cos t)] t :=
  hasDerivAt_planeCurve ((Real.hasDerivAt_cos t).mul (hψ.comp t (Real.hasDerivAt_sin t)))
    ((Real.hasDerivAt_sin t).mul (hψ.comp t (Real.hasDerivAt_sin t)))

/-! ### The curve -/

/-- The first coordinate of the curve with two kinks on opposite sides. -/
def mixX (t : ℝ) : ℝ :=
  Real.cos t * (kinkProfile true false (Real.sin t) * dipFactor (Real.sin t))

/-- The second coordinate of the curve with two kinks on opposite sides. -/
def mixY (t : ℝ) : ℝ := Real.sin t * dipFactor (Real.sin t)

/-- The round circle with a kink at the top, whose loop lies outside the circle, and a kink at the
bottom, whose loop lies inside. -/
def mixCurve : ℝ → EuclideanSpace ℝ (Fin 2) := planeCurve mixX mixY

/-- The curve is smooth. -/
theorem contDiff_mixCurve : ContDiff ℝ ∞ mixCurve :=
  contDiff_planeCurve
    (Real.contDiff_cos.mul (((contDiff_kinkProfile true false).comp Real.contDiff_sin).mul
      (contDiff_dipFactor.comp Real.contDiff_sin)))
    (Real.contDiff_sin.mul (contDiff_dipFactor.comp Real.contDiff_sin))

/-- The curve has period `2π`. -/
theorem periodic_mixCurve : Function.Periodic mixCurve (2 * Real.pi) := by
  refine periodic_planeCurve (fun t => ?_) (fun t => ?_)
  · simp only [mixX, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · simp only [mixY, Real.sin_add_two_pi]

/-- Above the height `-3/10` the curve is the circle with a kink at the top. -/
theorem mixCurve_of_ge {t : ℝ} (h : -3 / 10 ≤ Real.sin t) :
    mixCurve t = profCurve (kinkProfile true false) t := by
  rw [mixCurve, profCurve, planeCurve_eq_iff]
  simp only [mixX, mixY, profX, dipFactor_of_ge h, mul_one, and_self]

/-- The profile of the top kink is `1` below `3/10`. -/
theorem kinkProfile_true_false_of_le {w : ℝ} (h : w ≤ 3 / 10) : kinkProfile true false w = 1 := by
  simp [kinkProfile, kinkFactor_of_le h]

/-- Below the height `3/10` the curve is the radial curve of the radial factor. -/
theorem mixCurve_of_le {t : ℝ} (h : Real.sin t ≤ 3 / 10) : mixCurve t = radCurve dipFactor t := by
  rw [mixCurve, radCurve, planeCurve_eq_iff]
  simp only [mixX, mixY, kinkProfile_true_false_of_le h, one_mul, and_self]

/-- Above the height `-3/10` the velocity of the curve is that of the circle with a kink at the
top. -/
theorem deriv_mixCurve_of_gt {t : ℝ} (h : -3 / 10 < Real.sin t) :
    deriv mixCurve t = deriv (profCurve (kinkProfile true false)) t := by
  have hev : mixCurve =ᶠ[𝓝 t] profCurve (kinkProfile true false) := by
    filter_upwards [(isOpen_lt continuous_const Real.continuous_sin).mem_nhds h] with u hu
    exact mixCurve_of_ge (le_of_lt hu)
  exact hev.deriv_eq

/-- Below the height `3/10` the velocity of the curve is that of the radial curve. -/
theorem deriv_mixCurve_of_lt {t : ℝ} (h : Real.sin t < 3 / 10) :
    deriv mixCurve t =
      !₂[-Real.sin t * dipFactor (Real.sin t) +
          Real.cos t * (deriv dipFactor (Real.sin t) * Real.cos t),
        Real.cos t * dipFactor (Real.sin t) +
          Real.sin t * (deriv dipFactor (Real.sin t) * Real.cos t)] := by
  have hev : mixCurve =ᶠ[𝓝 t] radCurve dipFactor := by
    filter_upwards [(isOpen_lt Real.continuous_sin continuous_const).mem_nhds h] with u hu
    exact mixCurve_of_le (le_of_lt hu)
  rw [hev.deriv_eq]
  exact (hasDerivAt_radCurve
    ((contDiff_dipFactor.differentiable (by simp)).differentiableAt.hasDerivAt)).deriv

/-- The velocity of the curve vanishes nowhere. -/
theorem deriv_mixCurve_ne_zero (t : ℝ) : deriv mixCurve t ≠ 0 := by
  rcases lt_or_ge (-3 / 10) (Real.sin t) with h | h
  · rw [deriv_mixCurve_of_gt h]
    exact deriv_profCurve_ne_zero (contDiff_kinkProfile true false)
      (kinkProfile_one_ne_zero true false) (kinkProfile_neg_one_ne_zero true false) t
  · rw [deriv_mixCurve_of_lt (by linarith)]
    intro h0
    have hx : -Real.sin t * dipFactor (Real.sin t) +
        Real.cos t * (deriv dipFactor (Real.sin t) * Real.cos t) = 0 :=
      congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h0
    have hy : Real.cos t * dipFactor (Real.sin t) +
        Real.sin t * (deriv dipFactor (Real.sin t) * Real.cos t) = 0 :=
      congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h0
    have hsq := Real.sin_sq_add_cos_sq t
    have hψ : dipFactor (Real.sin t) = 0 := by
      linear_combination Real.cos t * hy - Real.sin t * hx - dipFactor (Real.sin t) * hsq
    have hw := dipFactor_eq_zero_iff.1 hψ
    have hd : deriv dipFactor (Real.sin t) * Real.cos t = 0 := by
      linear_combination Real.cos t * hx + Real.sin t * hy -
        deriv dipFactor (Real.sin t) * Real.cos t * hsq
    rw [hw, deriv_dipFactor, one_mul] at hd
    rw [hw, hd] at hsq
    norm_num at hsq

/-! ### Double points -/

/-- The height of a point of the curve above the height `-3/10` of the circle. -/
theorem mixCurve_snd_of_ge {t : ℝ} (h : -3 / 10 ≤ Real.sin t) : mixCurve t 1 = Real.sin t := by
  rw [mixCurve_of_ge h]
  rfl

/-- The points of the curve that come from below the height `-3/10` of the circle lie below the
height `1/5`. -/
theorem mixCurve_snd_le {t : ℝ} (h : Real.sin t < -3 / 10) : mixCurve t 1 ≤ 1 / 5 := by
  show Real.sin t * dipFactor (Real.sin t) ≤ 1 / 5
  have h1 := neg_one_fifth_le_dipFactor (Real.neg_one_le_sin t)
  have h3 := Real.neg_one_le_sin t
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ -Real.sin t by linarith)
    (show (0 : ℝ) ≤ dipFactor (Real.sin t) + 1 / 5 by linarith)]

/-- Two distinct points of the circle above the height `-3/10` with the same image lie at the
height `1/2`, on opposite sides. -/
theorem mixCurve_double_top {s t : ℝ} (e : mixCurve s = mixCurve t)
    (ne : ¬ SameParam (0 : Fin 1) 0 s t) (hs : -3 / 10 ≤ Real.sin s)
    (ht : -3 / 10 ≤ Real.sin t) :
    Real.sin s = Real.sin t ∧ Real.cos s = -Real.cos t ∧
      (Real.sin s = 1 / 2 ∨ Real.sin s = -4 / 5) := by
  rw [mixCurve_of_ge hs, mixCurve_of_ge ht] at e
  obtain ⟨h1, h2, -, h4⟩ := profCurve_double e ne
  rcases (kinkProfile_eq_zero_iff true false).1 h4 with ⟨-, h5⟩ | ⟨h5, -⟩
  · exact ⟨h1, h2, Or.inl h5⟩
  · exact absurd h5 (by decide)

/-- Two distinct points of the circle below the height `3/10` with the same image lie at the
height `-4/5`, on opposite sides. -/
theorem mixCurve_double_bottom {s t : ℝ} (e : mixCurve s = mixCurve t)
    (ne : ¬ SameParam (0 : Fin 1) 0 s t) (hs : Real.sin s ≤ 3 / 10) (ht : Real.sin t ≤ 3 / 10) :
    Real.sin s = Real.sin t ∧ Real.cos s = -Real.cos t ∧
      (Real.sin s = 1 / 2 ∨ Real.sin s = -4 / 5) := by
  rw [mixCurve_of_le hs, mixCurve_of_le ht, radCurve, planeCurve_eq_iff] at e
  obtain ⟨ex, ey⟩ := e
  have hss := Real.sin_sq_add_cos_sq s
  have hst := Real.sin_sq_add_cos_sq t
  have hab : dipFactor (Real.sin s) ^ 2 = dipFactor (Real.sin t) ^ 2 := by
    have h1 : (Real.cos s * dipFactor (Real.sin s)) ^ 2 +
        (Real.sin s * dipFactor (Real.sin s)) ^ 2 =
        (Real.cos t * dipFactor (Real.sin t)) ^ 2 + (Real.sin t * dipFactor (Real.sin t)) ^ 2 := by
      rw [ex, ey]
    nlinarith
  rcases eq_or_ne (dipFactor (Real.sin s)) 0 with h0 | h0
  · have hb0 : dipFactor (Real.sin t) = 0 := by
      have h1 : dipFactor (Real.sin t) ^ 2 = 0 := by
        rw [← hab, h0]
        ring
      exact (pow_eq_zero_iff two_ne_zero).1 h1
    have e1 := dipFactor_eq_zero_iff.1 h0
    have e2 := dipFactor_eq_zero_iff.1 hb0
    refine ⟨e1.trans e2.symm, ?_, Or.inr e1⟩
    have hcc : (Real.cos s - Real.cos t) * (Real.cos s + Real.cos t) = 0 := by
      rw [e1] at hss
      rw [e2] at hst
      nlinarith
    rcases mul_eq_zero.1 hcc with h | h
    · exact absurd (sameParam_of_sin_eq_of_cos_eq (e1.trans e2.symm) (by linarith)) ne
    · linarith
  · exfalso
    have hab' : (dipFactor (Real.sin s) - dipFactor (Real.sin t)) *
        (dipFactor (Real.sin s) + dipFactor (Real.sin t)) = 0 := by nlinarith
    rcases mul_eq_zero.1 hab' with h | h
    · have hab2 : dipFactor (Real.sin t) = dipFactor (Real.sin s) := by linarith
      rw [hab2] at ex ey
      exact ne (sameParam_of_sin_eq_of_cos_eq (mul_right_cancel₀ h0 ey) (mul_right_cancel₀ h0 ex))
    · have hab2 : dipFactor (Real.sin t) = -dipFactor (Real.sin s) := by linarith
      rw [hab2] at ey
      have h2 : Real.sin s = -Real.sin t :=
        mul_right_cancel₀ h0 (by linarith : Real.sin s * dipFactor (Real.sin s) =
          -Real.sin t * dipFactor (Real.sin s))
      rcases lt_or_gt_of_ne h0 with hneg | hpos
      · have h3 := lt_of_dipFactor_neg hneg
        linarith
      · have h3 := lt_of_dipFactor_neg (show dipFactor (Real.sin t) < 0 by linarith)
        linarith

/-- Two distinct points of the circle with the same image under the curve lie at the same height,
`1/2` or `-4/5`, on opposite sides. -/
theorem mixCurve_double {i j : Fin 1} {s t : ℝ} (e : mixCurve s = mixCurve t)
    (ne : ¬ SameParam i j s t) :
    Real.sin s = Real.sin t ∧ Real.cos s = -Real.cos t ∧
      (Real.sin s = 1 / 2 ∨ Real.sin s = -4 / 5) := by
  have hij : SameParam i j s t ↔ SameParam (0 : Fin 1) 0 s t := by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  rw [hij] at ne
  rcases le_or_gt (Real.sin s) (3 / 10) with hs | hs <;>
    rcases le_or_gt (Real.sin t) (3 / 10) with ht | ht
  · exact mixCurve_double_bottom e ne hs ht
  · rcases le_or_gt (-3 / 10) (Real.sin s) with hs' | hs'
    · exact mixCurve_double_top e ne hs' (by linarith)
    · exfalso
      have h1 := mixCurve_snd_le hs'
      rw [e, mixCurve_snd_of_ge (by linarith)] at h1
      linarith
  · rcases le_or_gt (-3 / 10) (Real.sin t) with ht' | ht'
    · exact mixCurve_double_top e ne (by linarith) ht'
    · exfalso
      have h1 := mixCurve_snd_le ht'
      rw [← e, mixCurve_snd_of_ge (by linarith)] at h1
      linarith
  · exact mixCurve_double_top e ne (by linarith) (by linarith)

/-- The determinant of the velocities at the two parameters of the top crossing. -/
theorem planeDet_deriv_mixCurve_top {s t : ℝ} (hs : Real.sin s = 1 / 2) (ht : Real.sin t = 1 / 2)
    (hc : Real.cos s = -Real.cos t) :
    planeDet (deriv mixCurve s) (deriv mixCurve t) = -4 * Real.cos t ^ 3 := by
  rw [deriv_mixCurve_of_gt (by rw [hs]; norm_num), deriv_mixCurve_of_gt (by rw [ht]; norm_num),
    planeDet_deriv_profCurve (contDiff_kinkProfile true false) (hs.trans ht.symm) hc
      (by rw [hs]; exact kinkProfile_half false), ht, deriv_kinkProfile_half]
  ring

/-- The determinant of the velocities at the two parameters of the bottom crossing. -/
theorem planeDet_deriv_mixCurve_bottom {s t : ℝ} (hs : Real.sin s = -4 / 5)
    (ht : Real.sin t = -4 / 5) (hc : Real.cos s = -Real.cos t) :
    planeDet (deriv mixCurve s) (deriv mixCurve t) = 8 / 5 * Real.cos s ^ 3 := by
  rw [deriv_mixCurve_of_lt (by rw [hs]; norm_num), deriv_mixCurve_of_lt (by rw [ht]; norm_num),
    planeDet_mk, hs, ht, dipFactor_eq_zero_iff.2 rfl, deriv_dipFactor, hc]
  ring

/-- At a double point of the curve the cosine of the parameter does not vanish. -/
theorem cos_ne_zero_of_sin_eq {s : ℝ} (h : Real.sin s = 1 / 2 ∨ Real.sin s = -4 / 5) :
    Real.cos s ≠ 0 := by
  intro hc
  have hsq := Real.sin_sq_add_cos_sq s
  rcases h with h | h
  · rw [h, hc] at hsq
    norm_num at hsq
  · rw [h, hc] at hsq
    norm_num at hsq

/-! ### The diagram -/

/-- The function whose sign, multiplied by the cosine of the parameter, chooses the overcrossings
of the diagram: it takes the value `boolSign r₁` at the height `1/2` of the top crossing and
`boolSign r₂` at the height `-4/5` of the parameters of the bottom crossing. -/
def mixHeight (r₁ r₂ : Bool) (w : ℝ) : ℝ :=
  boolSign r₁ + (boolSign r₁ - boolSign r₂) * (10 / 13) * (w - 1 / 2)

/-- The value of the height function at the top crossing. -/
theorem mixHeight_half (r₁ r₂ : Bool) : mixHeight r₁ r₂ (1 / 2) = boolSign r₁ := by
  unfold mixHeight
  ring

/-- The value of the height function at the bottom crossing. -/
theorem mixHeight_neg_four_fifths (r₁ r₂ : Bool) : mixHeight r₁ r₂ (-4 / 5) = boolSign r₂ := by
  unfold mixHeight
  ring

/-- The height function does not vanish at the heights of the double points. -/
theorem mixHeight_ne_zero (r₁ r₂ : Bool) {w : ℝ} (h : w = 1 / 2 ∨ w = -4 / 5) :
    mixHeight r₁ r₂ w ≠ 0 := by
  rcases h with rfl | rfl
  · rw [mixHeight_half]
    exact boolSign_ne_zero r₁
  · rw [mixHeight_neg_four_fifths]
    exact boolSign_ne_zero r₂

/-- The knot diagram on the round circle with a kink at the top, whose loop turns clockwise, and a
kink at the bottom, whose loop turns counterclockwise.  Its crossings are the point `(0, 1/2)`,
passed at the parameters `π/6` and `5π/6`, and the centre `(0, 0)`, passed at the parameters
`-arccos (-3/5)` and `-arccos (3/5)`.  At the top crossing the branch on the right (through `π/6`)
passes over exactly if `r₁` is true; at the bottom crossing the branch on the right (through
`-arccos (3/5)`) passes over exactly if `r₂` is true. -/
def mixDiagram (r₁ r₂ : Bool) : PlaneDiagram 1 :=
  ofHeight (fun _ => mixCurve) (fun _ t => Real.cos t * mixHeight r₁ r₂ (Real.sin t))
    (fun _ => contDiff_mixCurve) (fun _ => periodic_mixCurve) (fun _ t => deriv_mixCurve_ne_zero t)
    (fun i j s t e ne => by
      obtain ⟨h1, h2, h3⟩ := mixCurve_double e ne
      have hc := cos_ne_zero_of_sin_eq h3
      have hct : Real.cos t ≠ 0 := fun h => hc (by rw [h2, h, neg_zero])
      rcases h3 with h3 | h3
      · rw [planeDet_deriv_mixCurve_top h3 (h1 ▸ h3) h2]
        exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hct)
      · rw [planeDet_deriv_mixCurve_bottom h3 (h1 ▸ h3) h2]
        exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hc))
    (fun i j k s t u e e' => by
      by_contra hcon
      rw [not_or, not_or] at hcon
      obtain ⟨-, hc1, h3⟩ := mixCurve_double e hcon.1
      obtain ⟨-, hc2, -⟩ := mixCurve_double e' hcon.2.1
      obtain ⟨-, hc3, -⟩ := mixCurve_double (e.trans e') hcon.2.2
      exact cos_ne_zero_of_sin_eq h3 (by linarith))
    (fun _ t => by simp only [Real.cos_add_two_pi, Real.sin_add_two_pi])
    (fun i j s t e ne => by
      obtain ⟨h1, h2, h3⟩ := mixCurve_double e ne
      have hc := cos_ne_zero_of_sin_eq h3
      have hη := mixHeight_ne_zero r₁ r₂ h3
      rw [← h1, h2]
      intro h
      have h4 : Real.cos t * mixHeight r₁ r₂ (Real.sin s) = 0 := by linarith
      have hct : Real.cos t ≠ 0 := fun h => hc (by rw [h2, h, neg_zero])
      exact hη ((mul_eq_zero.1 h4).resolve_left hct))

section

variable (r₁ r₂ : Bool) (i j : Fin 1)

/-- The curve of the diagram. -/
theorem mixDiagram_apply (t : ℝ) : mixDiagram r₁ r₂ i t = mixCurve t := rfl

/-- Two distinct points of the circle with the same image under the diagram lie at the same
height, `1/2` or `-4/5`, on opposite sides. -/
theorem mixDiagram_double {s t : ℝ} (e : mixDiagram r₁ r₂ i s = mixDiagram r₁ r₂ j t)
    (ne : ¬ SameParam i j s t) :
    Real.sin s = Real.sin t ∧ Real.cos s = -Real.cos t ∧
      (Real.sin s = 1 / 2 ∨ Real.sin s = -4 / 5) :=
  mixCurve_double e ne

/-- The two points of the circle at the height `1/2` or `-4/5` with opposite cosines have the same
image under the curve. -/
theorem mixCurve_eq_of_sin_eq {s t : ℝ} (h1 : Real.sin s = Real.sin t)
    (h3 : Real.sin s = 1 / 2 ∨ Real.sin s = -4 / 5) (h2 : Real.cos s = -Real.cos t) :
    mixCurve s = mixCurve t := by
  rcases h3 with h3 | h3
  · rw [mixCurve_of_ge (by rw [h3]; norm_num), mixCurve_of_ge (by rw [← h1, h3]; norm_num)]
    exact profCurve_eq_iff.2 ⟨h1, Or.inr ⟨h2, by rw [h3]; exact kinkProfile_half false⟩⟩
  · rw [mixCurve_of_le (by rw [h3]; norm_num), mixCurve_of_le (by rw [← h1, h3]; norm_num),
      radCurve, planeCurve_eq_iff, ← h1, h3, dipFactor_eq_zero_iff.2 rfl]
    simp

/-- The overcrossings of the diagram: the branch through `t` is chosen exactly if `t` lies at the
height `1/2` and `cos t · boolSign r₁ > 0`, or at the height `-4/5` and
`cos t · boolSign r₂ > 0`. -/
theorem mixDiagram_isOver_iff (t : ℝ) :
    (mixDiagram r₁ r₂).IsOver i t ↔
      Real.sin t = 1 / 2 ∧ 0 < Real.cos t * boolSign r₁ ∨
        Real.sin t = -4 / 5 ∧ 0 < Real.cos t * boolSign r₂ := by
  constructor
  · rintro ⟨j, u, e, ne, hlt⟩
    obtain ⟨h1, h2, h3⟩ := mixCurve_double e ne
    have hlt' : Real.cos u * mixHeight r₁ r₂ (Real.sin u) <
        Real.cos t * mixHeight r₁ r₂ (Real.sin t) := hlt
    have hcu : Real.cos u = -Real.cos t := by linarith
    rw [← h1, hcu] at hlt'
    rcases h3 with h3 | h3
    · rw [h3, mixHeight_half] at hlt'
      exact Or.inl ⟨h3, by linarith⟩
    · rw [h3, mixHeight_neg_four_fifths] at hlt'
      exact Or.inr ⟨h3, by linarith⟩
  · intro h
    have h3 : Real.sin t = 1 / 2 ∨ Real.sin t = -4 / 5 := h.elim (fun h => Or.inl h.1) fun h =>
      Or.inr h.1
    have hpos : 0 < Real.cos t * mixHeight r₁ r₂ (Real.sin t) := by
      rcases h with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · rwa [h4, mixHeight_half]
      · rwa [h4, mixHeight_neg_four_fifths]
    have hc := cos_ne_zero_of_sin_eq h3
    refine ⟨i, Real.pi - t, ?_, ?_, ?_⟩
    · exact mixCurve_eq_of_sin_eq (by rw [Real.sin_pi_sub]) h3 (by rw [Real.cos_pi_sub, neg_neg])
    · intro hsame
      have := (sin_eq_and_cos_eq_of_sameParam hsame).2
      rw [Real.cos_pi_sub] at this
      exact hc (by linarith)
    · show Real.cos (Real.pi - t) * mixHeight r₁ r₂ (Real.sin (Real.pi - t)) <
        Real.cos t * mixHeight r₁ r₂ (Real.sin t)
      rw [Real.cos_pi_sub, Real.sin_pi_sub]
      linarith

/-! ### The disc of the kink moves -/

/-- The diagram meets the closed disc with centre `kinkCentre` and radius `197/100` exactly in the
arc `[-kinkArc, kinkArc]`. -/
theorem mixDiagram_mem_closedBall_iff (u : ℝ) :
    mixDiagram r₁ r₂ i u ∈ Metric.closedBall kinkCentre (197 / 100) ↔
      ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc (-kinkArc) kinkArc := by
  rw [exists_mem_Icc_kinkArc_iff, mixDiagram_apply]
  rcases le_or_gt (-3 / 10) (Real.sin u) with h | h
  · rw [mixCurve_of_ge h]
    exact profCurve_mem_closedBall_iff (fun w => kinkProfile_of_abs_le true false)
      (fun w => abs_kinkProfile_le_one true false) u
  · rw [mixCurve_of_le (by linarith), radCurve, planeCurve, kinkCentre,
      mk_mem_closedBall_iff (by norm_num)]
    have hsq := Real.sin_sq_add_cos_sq u
    have h1 := neg_one_fifth_le_dipFactor (Real.neg_one_le_sin u)
    have h2 := dipFactor_le_one (Real.sin u)
    have hψ : dipFactor (Real.sin u) ^ 2 ≤ 1 := by nlinarith
    have hc2 : Real.cos u ^ 2 ≤ 91 / 100 := by nlinarith
    have hx2 : (Real.cos u * dipFactor (Real.sin u)) ^ 2 ≤ 91 / 100 := by
      rw [mul_pow]
      nlinarith [sq_nonneg (Real.cos u), sq_nonneg (dipFactor (Real.sin u))]
    have hx : -(Real.cos u * dipFactor (Real.sin u)) ≤ 24 / 25 := by
      nlinarith [sq_nonneg (Real.cos u * dipFactor (Real.sin u) + 24 / 25)]
    constructor
    · intro _
      nlinarith [sq_nonneg (Real.cos u + 24 / 25)]
    · intro _
      have e : (Real.cos u * dipFactor (Real.sin u) - 99 / 100) ^ 2 +
          (Real.sin u * dipFactor (Real.sin u) - 0) ^ 2 =
          dipFactor (Real.sin u) ^ 2 * (Real.sin u ^ 2 + Real.cos u ^ 2) -
            99 / 50 * (Real.cos u * dipFactor (Real.sin u)) + (99 / 100) ^ 2 := by ring
      rw [e, hsq]
      nlinarith

/-- The diagram meets the open disc with centre `kinkCentre` and radius `197/100` exactly in the
open arc `(-kinkArc, kinkArc)`. -/
theorem mixDiagram_mem_ball_iff (u : ℝ) :
    mixDiagram r₁ r₂ i u ∈ Metric.ball kinkCentre (197 / 100) ↔
      ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (-kinkArc) kinkArc := by
  rw [exists_mem_Ioo_kinkArc_iff, mixDiagram_apply]
  rcases le_or_gt (-3 / 10) (Real.sin u) with h | h
  · rw [mixCurve_of_ge h]
    exact profCurve_mem_ball_iff (fun w => kinkProfile_of_abs_le true false)
      (fun w => abs_kinkProfile_le_one true false) u
  · rw [mixCurve_of_le (by linarith), radCurve, planeCurve, kinkCentre,
      mk_mem_ball_iff (by norm_num)]
    have hsq := Real.sin_sq_add_cos_sq u
    have h1 := neg_one_fifth_le_dipFactor (Real.neg_one_le_sin u)
    have h2 := dipFactor_le_one (Real.sin u)
    have hψ : dipFactor (Real.sin u) ^ 2 ≤ 1 := by nlinarith
    have hc2 : Real.cos u ^ 2 < 91 / 100 := by nlinarith
    have hx2 : (Real.cos u * dipFactor (Real.sin u)) ^ 2 ≤ 91 / 100 := by
      rw [mul_pow]
      nlinarith [sq_nonneg (Real.cos u), sq_nonneg (dipFactor (Real.sin u))]
    have hx : -(Real.cos u * dipFactor (Real.sin u)) ≤ 24 / 25 := by
      nlinarith [sq_nonneg (Real.cos u * dipFactor (Real.sin u) + 24 / 25)]
    constructor
    · intro _
      nlinarith [sq_nonneg (Real.cos u + 24 / 25)]
    · intro _
      have e : (Real.cos u * dipFactor (Real.sin u) - 99 / 100) ^ 2 +
          (Real.sin u * dipFactor (Real.sin u) - 0) ^ 2 =
          dipFactor (Real.sin u) ^ 2 * (Real.sin u ^ 2 + Real.cos u ^ 2) -
            99 / 50 * (Real.cos u * dipFactor (Real.sin u)) + (99 / 100) ^ 2 := by ring
      rw [e, hsq]
      nlinarith

/-- Off the open arc `(-kinkArc, kinkArc)` the diagram is the round circle, without
overcrossings. -/
theorem mixDiagram_of_not_mem {u : ℝ}
    (hu : ¬ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (-kinkArc) kinkArc) :
    mixDiagram r₁ r₂ i u = !₂[Real.cos u, Real.sin u] ∧ ¬ (mixDiagram r₁ r₂).IsOver i u := by
  rw [exists_mem_Ioo_kinkArc_iff, not_lt] at hu
  have hs := abs_sin_le_of_cos_le hu
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  constructor
  · rw [mixDiagram_apply, mixCurve_of_ge (by linarith), profCurve_apply,
      kinkProfile_of_abs_le true false hs, mul_one]
  · rw [mixDiagram_isOver_iff]
    rintro (⟨h, -⟩ | ⟨h, -⟩) <;> linarith

/-! ### The two crossings -/

/-- The sine of the arccosine of `3/5`. -/
theorem sin_arccos_three_fifths : Real.sin (Real.arccos (3 / 5)) = 4 / 5 := by
  rw [Real.sin_arccos, show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- The sine of the arccosine of `-3/5`. -/
theorem sin_arccos_neg_three_fifths : Real.sin (Real.arccos (-3 / 5)) = 4 / 5 := by
  rw [Real.sin_arccos, show (1 : ℝ) - (-3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- The sines and cosines of the two parameters of the bottom crossing. -/
theorem mix_params_sin_cos :
    Real.sin (-Real.arccos (-3 / 5)) = -4 / 5 ∧ Real.cos (-Real.arccos (-3 / 5)) = -3 / 5 ∧
      Real.sin (-Real.arccos (3 / 5)) = -4 / 5 ∧ Real.cos (-Real.arccos (3 / 5)) = 3 / 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Real.sin_neg, sin_arccos_neg_three_fifths]
    norm_num
  · rw [Real.cos_neg, Real.cos_arccos (by norm_num) (by norm_num)]
  · rw [Real.sin_neg, sin_arccos_three_fifths]
    norm_num
  · rw [Real.cos_neg, Real.cos_arccos (by norm_num) (by norm_num)]

/-- The parameters `-arccos (-3/5) < -arccos (3/5) < π/6` of the bottom crossing lie on the arc
`[-kinkArc, kinkArc]`, before the parameters of the top crossing. -/
theorem mix_params_mem :
    -Real.arccos (-3 / 5) ∈ Set.Icc (-kinkArc) kinkArc ∧
      -Real.arccos (3 / 5) ∈ Set.Icc (-kinkArc) kinkArc ∧
      -Real.arccos (-3 / 5) < -Real.arccos (3 / 5) ∧ -Real.arccos (3 / 5) < Real.pi / 6 := by
  have h1 : Real.arccos (-3 / 5) ≤ kinkArc := Real.arccos_le_arccos (by norm_num)
  have h2 : Real.arccos (3 / 5) < Real.arccos (-3 / 5) :=
    Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  have h3 : 0 < Real.arccos (3 / 5) := Real.arccos_pos.2 (by norm_num)
  have h4 := kinkArc_pos
  have hp := Real.pi_pos
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The top crossing is passed at the parameter `π/6`. -/
theorem mixDiagram_pi_div_six : mixDiagram r₁ r₂ i (Real.pi / 6) = !₂[0, 1 / 2] := by
  rw [mixDiagram_apply, mixCurve_of_ge (by rw [Real.sin_pi_div_six]; norm_num), profCurve_apply,
    Real.sin_pi_div_six, kinkProfile_half, mul_zero]

/-- The top crossing is passed at the parameter `5π/6`. -/
theorem mixDiagram_five_pi_div_six : mixDiagram r₁ r₂ i (5 * Real.pi / 6) = !₂[0, 1 / 2] := by
  rw [mixDiagram_apply, mixCurve_of_ge (by rw [sin_five_pi_div_six]; norm_num), profCurve_apply,
    sin_five_pi_div_six, kinkProfile_half, mul_zero]

/-- The bottom crossing is passed at the parameter `-arccos (-3/5)`. -/
theorem mixDiagram_neg_arccos_neg : mixDiagram r₁ r₂ i (-Real.arccos (-3 / 5)) = !₂[0, 0] := by
  obtain ⟨h1, -, -, -⟩ := mix_params_sin_cos
  rw [mixDiagram_apply, mixCurve_of_le (by rw [h1]; norm_num), radCurve, planeCurve, h1,
    dipFactor_eq_zero_iff.2 rfl, mul_zero, mul_zero]

/-- The bottom crossing is passed at the parameter `-arccos (3/5)`. -/
theorem mixDiagram_neg_arccos : mixDiagram r₁ r₂ i (-Real.arccos (3 / 5)) = !₂[0, 0] := by
  obtain ⟨-, -, h1, -⟩ := mix_params_sin_cos
  rw [mixDiagram_apply, mixCurve_of_le (by rw [h1]; norm_num), radCurve, planeCurve, h1,
    dipFactor_eq_zero_iff.2 rfl, mul_zero, mul_zero]

/-- Two parameters `s < t` of the arc `[-kinkArc, kinkArc]` have the same image under the diagram
exactly if they are the two parameters of the bottom crossing or the two parameters of the top
crossing. -/
theorem mixDiagram_eq_iff_of_mem {s t : ℝ} (hs : s ∈ Set.Icc (-kinkArc) kinkArc)
    (ht : t ∈ Set.Icc (-kinkArc) kinkArc) (hst : s < t) :
    mixDiagram r₁ r₂ i s = mixDiagram r₁ r₂ j t ↔
      s = -Real.arccos (-3 / 5) ∧ t = -Real.arccos (3 / 5) ∨
        s = Real.pi / 6 ∧ t = 5 * Real.pi / 6 := by
  obtain ⟨c1, c2, c3, c4⟩ := mix_params_sin_cos
  obtain ⟨m1, m2, m3, m4⟩ := mix_params_mem
  obtain ⟨k1, k2, -, -⟩ := kink_params_mem
  have hp := Real.pi_pos
  constructor
  · intro e
    have ne : ¬ SameParam i j s t := by
      rintro ⟨-, k, hk⟩
      exact hst.ne (eq_of_mem_Icc_of_sub_eq kinkArc_sub_lt hs ht hk)
    obtain ⟨h1, h2, h3 | h3⟩ := mixCurve_double e ne
    · exact Or.inr (pair_eq_of_sin_eq kinkArc_sub_lt hs ht k1 k2 (by linarith) hst
        (by rw [Real.sin_pi_div_six, sin_five_pi_div_six])
        (by rw [Real.cos_pi_div_six, cos_five_pi_div_six, neg_neg]) h1 h2
        (by rw [h3, Real.sin_pi_div_six]))
    · exact Or.inl (pair_eq_of_sin_eq kinkArc_sub_lt hs ht m1 m2 m3 hst (by rw [c1, c3])
        (by rw [c2, c4]; norm_num) h1 h2 (by rw [h3, c1]))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact mixCurve_eq_of_sin_eq (by rw [c1, c3]) (Or.inr c1) (by rw [c2, c4]; norm_num)
    · exact mixCurve_eq_of_sin_eq (by rw [Real.sin_pi_div_six, sin_five_pi_div_six])
        (Or.inl Real.sin_pi_div_six)
        (by rw [Real.cos_pi_div_six, cos_five_pi_div_six, neg_neg])

/-- The loop of the top kink turns clockwise: the determinant of the velocities at its two
passages, in their order, is positive. -/
theorem planeDet_deriv_mixDiagram_top :
    planeDet (deriv (mixDiagram r₁ r₂ i) (Real.pi / 6))
      (deriv (mixDiagram r₁ r₂ i) (5 * Real.pi / 6)) = 3 * Real.sqrt 3 / 2 := by
  show planeDet (deriv mixCurve (Real.pi / 6)) (deriv mixCurve (5 * Real.pi / 6)) = _
  rw [planeDet_deriv_mixCurve_top Real.sin_pi_div_six sin_five_pi_div_six
    (by rw [Real.cos_pi_div_six, cos_five_pi_div_six, neg_neg]), cos_five_pi_div_six]
  linear_combination (Real.sqrt 3 / 2) * sqrt_three_mul_self

/-- The loop of the bottom kink turns counterclockwise: the determinant of the velocities at its
two passages, in their order, is negative. -/
theorem planeDet_deriv_mixDiagram_bottom :
    planeDet (deriv (mixDiagram r₁ r₂ i) (-Real.arccos (-3 / 5)))
      (deriv (mixDiagram r₁ r₂ i) (-Real.arccos (3 / 5))) = -(216 / 625) := by
  obtain ⟨c1, c2, c3, c4⟩ := mix_params_sin_cos
  show planeDet (deriv mixCurve (-Real.arccos (-3 / 5))) (deriv mixCurve (-Real.arccos (3 / 5))) = _
  rw [planeDet_deriv_mixCurve_bottom c1 c3 (by rw [c2, c4]; norm_num), c2]
  norm_num

/-- The two loops of the diagram turn opposite ways. -/
theorem planeDet_deriv_mixDiagram_not_iff :
    ¬ (planeDet (deriv (mixDiagram r₁ r₂ i) (-Real.arccos (-3 / 5)))
          (deriv (mixDiagram r₁ r₂ i) (-Real.arccos (3 / 5))) < 0 ↔
        planeDet (deriv (mixDiagram r₁ r₂ i) (Real.pi / 6))
          (deriv (mixDiagram r₁ r₂ i) (5 * Real.pi / 6)) < 0) := by
  rw [planeDet_deriv_mixDiagram_top, planeDet_deriv_mixDiagram_bottom]
  have h3 := sqrt_three_pos
  intro h
  have h' := h.1 (by norm_num)
  linarith

/-- At the top crossing the branch through `π/6` passes over exactly if `r₁` is true. -/
theorem mixDiagram_isOver_pi_div_six :
    (mixDiagram r₁ r₂).IsOver i (Real.pi / 6) ↔ r₁ = true := by
  rw [mixDiagram_isOver_iff, Real.sin_pi_div_six, Real.cos_pi_div_six]
  have h3 := sqrt_three_pos
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact boolSign_pos_iff.1 (by nlinarith)
    · norm_num at h
  · intro h
    exact Or.inl ⟨rfl, by nlinarith [boolSign_pos_iff.2 h]⟩

/-- At the top crossing the branch through `5π/6` passes over exactly if `r₁` is false. -/
theorem mixDiagram_isOver_five_pi_div_six :
    (mixDiagram r₁ r₂).IsOver i (5 * Real.pi / 6) ↔ r₁ = false := by
  rw [mixDiagram_isOver_iff, sin_five_pi_div_six, cos_five_pi_div_six]
  have h3 := sqrt_three_pos
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact boolSign_neg_iff.1 (by nlinarith)
    · norm_num at h
  · intro h
    exact Or.inl ⟨rfl, by nlinarith [boolSign_neg_iff.2 h]⟩

/-- At the bottom crossing the branch through `-arccos (-3/5)` passes over exactly if `r₂` is
false. -/
theorem mixDiagram_isOver_neg_arccos_neg :
    (mixDiagram r₁ r₂).IsOver i (-Real.arccos (-3 / 5)) ↔ r₂ = false := by
  obtain ⟨c1, c2, -, -⟩ := mix_params_sin_cos
  rw [mixDiagram_isOver_iff, c1, c2]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · norm_num at h
    · exact boolSign_neg_iff.1 (by linarith)
  · intro h
    exact Or.inr ⟨rfl, by linarith [boolSign_neg_iff.2 h]⟩

/-- At the bottom crossing the branch through `-arccos (3/5)` passes over exactly if `r₂` is
true. -/
theorem mixDiagram_isOver_neg_arccos :
    (mixDiagram r₁ r₂).IsOver i (-Real.arccos (3 / 5)) ↔ r₂ = true := by
  obtain ⟨-, -, c3, c4⟩ := mix_params_sin_cos
  rw [mixDiagram_isOver_iff, c3, c4]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · norm_num at h
    · exact boolSign_pos_iff.1 (by linarith)
  · intro h
    exact Or.inr ⟨rfl, by linarith [boolSign_pos_iff.2 h]⟩

/-- The two parameters of the top crossing are different points of the circle. -/
theorem not_sameParam_mix_top : ¬ SameParam i j (Real.pi / 6) (5 * Real.pi / 6) := by
  intro h
  have h' := (sin_eq_and_cos_eq_of_sameParam h).2
  rw [Real.cos_pi_div_six, cos_five_pi_div_six] at h'
  linarith [sqrt_three_pos]

/-- The two parameters of the bottom crossing are different points of the circle. -/
theorem not_sameParam_mix_bottom :
    ¬ SameParam i j (-Real.arccos (-3 / 5)) (-Real.arccos (3 / 5)) := by
  obtain ⟨-, c2, -, c4⟩ := mix_params_sin_cos
  intro h
  have h' := (sin_eq_and_cos_eq_of_sameParam h).2
  rw [c2, c4] at h'
  norm_num at h'

/-- The sign of the top crossing: positive exactly if the branch on the right passes over. -/
theorem localWrithe_mixDiagram_top :
    (mixDiagram r₁ r₂).localWrithe !₂[0, 1 / 2] = bif r₁ then 1 else -1 := by
  have h3 := sqrt_three_pos
  have e1 := mixDiagram_pi_div_six r₁ r₂ 0
  have e2 := mixDiagram_five_pi_div_six r₁ r₂ 0
  cases r₁
  · have ho := (mixDiagram_isOver_five_pi_div_six false r₂ 0).2 rfl
    have key := (mixDiagram false r₂).localWrithe_of_over (e2.trans e1.symm)
      (fun h => not_sameParam_mix_top 0 0 h.symm) ho
    rw [e2, planeDet_swap, planeDet_deriv_mixDiagram_top, if_neg (by linarith)] at key
    exact key
  · have ho := (mixDiagram_isOver_pi_div_six true r₂ 0).2 rfl
    have key := (mixDiagram true r₂).localWrithe_of_over (e1.trans e2.symm)
      (not_sameParam_mix_top 0 0) ho
    rw [e1, planeDet_deriv_mixDiagram_top, if_pos (by linarith)] at key
    exact key

/-- The sign of the bottom crossing: positive exactly if the branch on the right passes over. -/
theorem localWrithe_mixDiagram_bottom :
    (mixDiagram r₁ r₂).localWrithe !₂[0, 0] = bif r₂ then 1 else -1 := by
  have e1 := mixDiagram_neg_arccos_neg r₁ r₂ 0
  have e2 := mixDiagram_neg_arccos r₁ r₂ 0
  cases r₂
  · have ho := (mixDiagram_isOver_neg_arccos_neg r₁ false 0).2 rfl
    have key := (mixDiagram r₁ false).localWrithe_of_over (e1.trans e2.symm)
      (not_sameParam_mix_bottom 0 0) ho
    rw [e1, planeDet_deriv_mixDiagram_bottom, if_neg (by norm_num)] at key
    exact key
  · have ho := (mixDiagram_isOver_neg_arccos r₁ true 0).2 rfl
    have key := (mixDiagram r₁ true).localWrithe_of_over (e2.trans e1.symm)
      (fun h => not_sameParam_mix_bottom 0 0 h.symm) ho
    rw [e2, planeDet_swap, planeDet_deriv_mixDiagram_bottom, if_pos (by norm_num)] at key
    exact key

/-- The crossings of the diagram are the point `(0, 1/2)` and the centre. -/
theorem crossings_mixDiagram : (mixDiagram r₁ r₂).crossings = {!₂[0, 1 / 2], !₂[0, 0]} := by
  ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, j, s, t, rfl, e, ne⟩
    have e' : mixCurve s = mixCurve t := e.symm
    obtain ⟨-, -, h3 | h3⟩ := mixCurve_double e' ne
    · left
      rw [mixDiagram_apply, mixCurve_of_ge (by rw [h3]; norm_num), profCurve_apply, h3,
        kinkProfile_half, mul_zero]
    · right
      rw [mixDiagram_apply, mixCurve_of_le (by rw [h3]; norm_num), radCurve, planeCurve, h3,
        dipFactor_eq_zero_iff.2 rfl, mul_zero, mul_zero]
  · rintro (rfl | rfl)
    · exact ⟨0, 0, Real.pi / 6, 5 * Real.pi / 6, mixDiagram_pi_div_six r₁ r₂ 0,
        mixDiagram_five_pi_div_six r₁ r₂ 0, not_sameParam_mix_top 0 0⟩
    · exact ⟨0, 0, -Real.arccos (-3 / 5), -Real.arccos (3 / 5), mixDiagram_neg_arccos_neg r₁ r₂ 0,
        mixDiagram_neg_arccos r₁ r₂ 0, not_sameParam_mix_bottom 0 0⟩

/-- The two crossings of the diagram are different points. -/
theorem mix_points_ne : (!₂[0, 1 / 2] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[0, 0] := by
  intro h
  have h1 : (1 / 2 : ℝ) = 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h
  norm_num at h1

/-- The diagram has two crossings. -/
theorem crossingNumber_mixDiagram : (mixDiagram r₁ r₂).crossingNumber = 2 := by
  rw [PlaneDiagram.crossingNumber, crossings_mixDiagram, Set.ncard_pair mix_points_ne]

/-- The writhe of the diagram. -/
theorem writhe_mixDiagram :
    (mixDiagram r₁ r₂).writhe = (bif r₁ then 1 else -1) + bif r₂ then 1 else -1 := by
  rw [PlaneDiagram.writhe, crossings_mixDiagram, finsum_mem_pair mix_points_ne,
    localWrithe_mixDiagram_top, localWrithe_mixDiagram_bottom]

/-! ### The clauses of the framed first move, assembled -/

/-- The round circle and the circle with two kinks on opposite sides differ only inside the disc
of the kinks: off the open arc `(-kinkArc, kinkArc)` the two curves and their overcrossings agree,
and each of the two diagrams meets the closed disc exactly in the closed arc and the open disc
exactly in the open arc. -/
theorem mixDiagram_changed (r₁' r₂' : Bool) :
    (∀ (j : Fin 1) (u : ℝ),
        ¬ (j = 0 ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (-kinkArc) kinkArc) →
        mixDiagram r₁ r₂ j u = kinkDiagram false false r₁' r₂' j u ∧
          ((mixDiagram r₁ r₂).IsOver j u ↔ (kinkDiagram false false r₁' r₂').IsOver j u)) ∧
      ((∀ (j : Fin 1) (u : ℝ),
          kinkDiagram false false r₁' r₂' j u ∈ Metric.closedBall kinkCentre (197 / 100) ↔
            j = 0 ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc (-kinkArc) kinkArc) ∧
        ∀ (j : Fin 1) (u : ℝ),
          kinkDiagram false false r₁' r₂' j u ∈ Metric.ball kinkCentre (197 / 100) ↔
            j = 0 ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (-kinkArc) kinkArc) ∧
      (∀ (j : Fin 1) (u : ℝ),
          mixDiagram r₁ r₂ j u ∈ Metric.closedBall kinkCentre (197 / 100) ↔
            j = 0 ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc (-kinkArc) kinkArc) ∧
        ∀ (j : Fin 1) (u : ℝ),
          mixDiagram r₁ r₂ j u ∈ Metric.ball kinkCentre (197 / 100) ↔
            j = 0 ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (-kinkArc) kinkArc := by
  refine ⟨fun j u hu => ?_, ⟨fun j u => ?_, fun j u => ?_⟩, fun j u => ?_, fun j u => ?_⟩
  · have hu' : ¬ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (-kinkArc) kinkArc :=
      fun h => hu ⟨Subsingleton.elim _ _, h⟩
    obtain ⟨h1, h2⟩ := mixDiagram_of_not_mem r₁ r₂ j hu'
    obtain ⟨h3, h4⟩ := kinkDiagram_of_not_mem false false r₁' r₂' j hu'
    exact ⟨h1.trans h3.symm, ⟨fun h => absurd h h2, fun h => absurd h h4⟩⟩
  · rw [kinkDiagram_mem_closedBall_iff]
    exact ⟨fun h => ⟨Subsingleton.elim _ _, h⟩, fun h => h.2⟩
  · rw [kinkDiagram_mem_ball_iff]
    exact ⟨fun h => ⟨Subsingleton.elim _ _, h⟩, fun h => h.2⟩
  · rw [mixDiagram_mem_closedBall_iff]
    exact ⟨fun h => ⟨Subsingleton.elim _ _, h⟩, fun h => h.2⟩
  · rw [mixDiagram_mem_ball_iff]
    exact ⟨fun h => ⟨Subsingleton.elim _ _, h⟩, fun h => h.2⟩

/-- The arc of the circle with two kinks on opposite sides has exactly two double points: the
bottom kink, passed at the parameters `-arccos (-3/5) < -arccos (3/5)`, and the top kink, passed
at `π/6 < 5π/6`. -/
theorem mixDiagram_doublePoints :
    {p : ℝ × ℝ | p.1 ∈ Set.Icc (-kinkArc) kinkArc ∧ p.2 ∈ Set.Icc (-kinkArc) kinkArc ∧
      p.1 < p.2 ∧ mixDiagram r₁ r₂ 0 p.1 = mixDiagram r₁ r₂ 0 p.2} =
      {(-Real.arccos (-3 / 5), -Real.arccos (3 / 5)), (Real.pi / 6, 5 * Real.pi / 6)} := by
  obtain ⟨m1, m2, m3, -⟩ := mix_params_mem
  obtain ⟨k1, k2, -, -⟩ := kink_params_mem
  have hp := Real.pi_pos
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hs, ht, hst, heq⟩
    rcases (mixDiagram_eq_iff_of_mem r₁ r₂ 0 0 hs ht hst).1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Prod.ext h1 h2)
    · exact Or.inr (Prod.ext h1 h2)
  · rintro (rfl | rfl)
    · exact ⟨m1, m2, m3, (mixDiagram_eq_iff_of_mem r₁ r₂ 0 0 m1 m2 m3).2 (Or.inl ⟨rfl, rfl⟩)⟩
    · have hlt : Real.pi / 6 < 5 * Real.pi / 6 := by linarith
      exact ⟨k1, k2, hlt, (mixDiagram_eq_iff_of_mem r₁ r₂ 0 0 k1 k2 hlt).2 (Or.inr ⟨rfl, rfl⟩)⟩

/-- The two kinks of the circle with two kinks on opposite sides have opposite signs when the
branch on the right passes over at one of them and under at the other. -/
theorem localWrithe_mixDiagram_add (r : Bool) :
    (mixDiagram r (!r)).localWrithe (mixDiagram r (!r) 0 (-Real.arccos (-3 / 5))) +
      (mixDiagram r (!r)).localWrithe (mixDiagram r (!r) 0 (Real.pi / 6)) = 0 := by
  rw [mixDiagram_neg_arccos_neg, mixDiagram_pi_div_six, localWrithe_mixDiagram_top,
    localWrithe_mixDiagram_bottom]
  cases r <;> rfl

/-! ### The two loops turn opposite ways on every arc -/

/-- The cosine is nonnegative on the interval `[-π/2 + 2πk, π/2 + 2πk]`. -/
theorem cos_nonneg_of_mem_shift {x : ℝ} (k : ℤ) (h1 : -(Real.pi / 2) + k * (2 * Real.pi) ≤ x)
    (h2 : x ≤ Real.pi / 2 + k * (2 * Real.pi)) : 0 ≤ Real.cos x := by
  rw [← Real.cos_sub_int_mul_two_pi x k]
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩

/-- The cosine is nonpositive on the interval `[π/2 + 2πk, 3π/2 + 2πk]`. -/
theorem cos_nonpos_of_mem_shift {x : ℝ} (k : ℤ) (h1 : Real.pi / 2 + k * (2 * Real.pi) ≤ x)
    (h2 : x ≤ 3 * Real.pi / 2 + k * (2 * Real.pi)) : Real.cos x ≤ 0 := by
  rw [← Real.cos_sub_int_mul_two_pi x k]
  exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)

/-- **Four points of one turn with alternating cosines.**  If `p₁ < p₂ < q₁ < q₂ < p₁ + 2π`, the
cosines of `p₁` and `p₂` are opposite and nonzero, and so are the cosines of `q₁` and `q₂`, then
the cosines of `p₁` and `q₁` have opposite signs: otherwise the cosine would change its sign four
times in one turn. -/
theorem not_cos_neg_iff_of_lt {p₁ p₂ q₁ q₂ : ℝ} (h1 : p₁ < p₂) (h2 : p₂ < q₁) (h3 : q₁ < q₂)
    (h4 : q₂ < p₁ + 2 * Real.pi) (hp : Real.cos p₁ = -Real.cos p₂)
    (hq : Real.cos q₁ = -Real.cos q₂) (hp0 : Real.cos p₁ ≠ 0) (hq0 : Real.cos q₁ ≠ 0) :
    ¬ (Real.cos p₁ < 0 ↔ Real.cos q₁ < 0) := by
  have hπ := Real.pi_pos
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℤ, -(Real.pi / 2) + k * (2 * Real.pi) ≤ p₁ ∧
      p₁ < 3 * Real.pi / 2 + k * (2 * Real.pi) := by
    refine ⟨⌊(p₁ + Real.pi / 2) / (2 * Real.pi)⌋, ?_, ?_⟩
    · have h := Int.floor_le ((p₁ + Real.pi / 2) / (2 * Real.pi))
      rw [le_div_iff₀ (by linarith)] at h
      linarith
    · have h := Int.lt_floor_add_one ((p₁ + Real.pi / 2) / (2 * Real.pi))
      rw [div_lt_iff₀ (by linarith)] at h
      linarith
  have c1 : ((k + 1 : ℤ) : ℝ) = k + 1 := by push_cast; ring
  intro hiff
  rcases lt_or_gt_of_ne hp0 with hneg | hpos
  · have hqneg := hiff.1 hneg
    -- `p₁` lies in the left half turn
    have a1 : Real.pi / 2 + k * (2 * Real.pi) < p₁ := by
      by_contra hcon
      exact absurd (cos_nonneg_of_mem_shift k hk1 (not_lt.1 hcon)) (not_le.2 hneg)
    -- `p₂` lies in the next right half turn
    have a2 : 3 * Real.pi / 2 + k * (2 * Real.pi) < p₂ := by
      by_contra hcon
      have := cos_nonpos_of_mem_shift k (by linarith) (not_lt.1 hcon)
      linarith
    have a3 : p₂ < Real.pi / 2 + (k + 1 : ℤ) * (2 * Real.pi) := by
      by_contra hcon
      have := cos_nonpos_of_mem_shift (k + 1) (not_lt.1 hcon) (by rw [c1]; linarith)
      linarith
    -- `q₁` lies in the next left half turn
    have a4 : Real.pi / 2 + (k + 1 : ℤ) * (2 * Real.pi) < q₁ := by
      by_contra hcon
      have := cos_nonneg_of_mem_shift (k + 1) (by rw [c1]; linarith) (not_lt.1 hcon)
      linarith
    -- and so does `q₂`
    have := cos_nonpos_of_mem_shift (k + 1) (x := q₂) (by linarith) (by rw [c1]; linarith)
    linarith
  · have hqpos : 0 < Real.cos q₁ := by
      rcases lt_or_gt_of_ne hq0 with h | h
      · exact absurd (hiff.2 h) (not_lt.2 hpos.le)
      · exact h
    have a1 : p₁ < Real.pi / 2 + k * (2 * Real.pi) := by
      by_contra hcon
      have := cos_nonpos_of_mem_shift k (not_lt.1 hcon) hk2.le
      linarith
    have a2 : Real.pi / 2 + k * (2 * Real.pi) < p₂ := by
      by_contra hcon
      have := cos_nonneg_of_mem_shift k (by linarith) (not_lt.1 hcon)
      linarith
    have a3 : p₂ < -(Real.pi / 2) + (k + 1 : ℤ) * (2 * Real.pi) := by
      by_contra hcon
      have := cos_nonneg_of_mem_shift (k + 1) (not_lt.1 hcon) (by rw [c1]; linarith)
      linarith
    have a4 : -(Real.pi / 2) + (k + 1 : ℤ) * (2 * Real.pi) < q₁ := by
      by_contra hcon
      have := cos_nonpos_of_mem_shift k (by linarith) (x := q₁) (by rw [c1] at hcon; linarith)
      linarith
    have := cos_nonneg_of_mem_shift (k + 1) (x := q₂) (by linarith) (by rw [c1]; linarith)
    linarith

/-- The loop between two parameters of a double point of the curve turns clockwise exactly if
the first parameter lies on the left half of the circle. -/
theorem planeDet_deriv_mixCurve_neg_iff {s t : ℝ} (e : mixCurve s = mixCurve t)
    (ne : ¬ SameParam (0 : Fin 1) 0 s t) :
    planeDet (deriv mixCurve s) (deriv mixCurve t) < 0 ↔ Real.cos s < 0 := by
  obtain ⟨h1, h2, h3 | h3⟩ := mixCurve_double e ne
  · rw [planeDet_deriv_mixCurve_top h3 (h1 ▸ h3) h2]
    have ht : Real.cos t = -Real.cos s := by linarith
    rw [ht]
    constructor
    · intro h
      by_contra hcon
      have := pow_nonneg (not_lt.1 hcon) 3
      nlinarith
    · intro h
      have : 0 < (-Real.cos s) ^ 3 := pow_pos (by linarith) 3
      linarith
  · rw [planeDet_deriv_mixCurve_bottom h3 (h1 ▸ h3) h2]
    constructor
    · intro h
      by_contra hcon
      have := pow_nonneg (not_lt.1 hcon) 3
      nlinarith
    · intro h
      have : 0 < (-Real.cos s) ^ 3 := pow_pos (by linarith) 3
      nlinarith

/-- **The two loops of the diagram turn opposite ways, whatever the arc**: if two double points of
the curve are passed one after the other within one turn, at the parameters `p₁ < p₂` and then
`q₁ < q₂ < p₁ + 2π`, then one of the two loops turns clockwise and the other counterclockwise. -/
theorem planeDet_deriv_mixDiagram_not_iff_of_lt {p₁ p₂ q₁ q₂ : ℝ} (h1 : p₁ < p₂) (h2 : p₂ < q₁)
    (h3 : q₁ < q₂) (h4 : q₂ < p₁ + 2 * Real.pi)
    (hp : mixDiagram r₁ r₂ i p₁ = mixDiagram r₁ r₂ i p₂)
    (hq : mixDiagram r₁ r₂ i q₁ = mixDiagram r₁ r₂ i q₂) :
    ¬ (planeDet (deriv (mixDiagram r₁ r₂ i) p₁) (deriv (mixDiagram r₁ r₂ i) p₂) < 0 ↔
        planeDet (deriv (mixDiagram r₁ r₂ i) q₁) (deriv (mixDiagram r₁ r₂ i) q₂) < 0) := by
  have hπ := Real.pi_pos
  have hp' : mixCurve p₁ = mixCurve p₂ := hp
  have hq' : mixCurve q₁ = mixCurve q₂ := hq
  have nep : ¬ SameParam (0 : Fin 1) 0 p₁ p₂ := by
    rintro ⟨-, k, hk⟩
    have hk1 : (k : ℝ) * (2 * Real.pi) < 0 := by linarith
    have hk2 : -(2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by linarith
    have hk3 : (k : ℝ) < 0 := by nlinarith
    have hk4 : (-1 : ℝ) < k := by nlinarith
    have hk5 : k < 0 := by exact_mod_cast hk3
    have hk6 : -1 < k := by exact_mod_cast hk4
    omega
  have neq : ¬ SameParam (0 : Fin 1) 0 q₁ q₂ := by
    rintro ⟨-, k, hk⟩
    have hk1 : (k : ℝ) * (2 * Real.pi) < 0 := by linarith
    have hk2 : -(2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by linarith
    have hk3 : (k : ℝ) < 0 := by nlinarith
    have hk4 : (-1 : ℝ) < k := by nlinarith
    have hk5 : k < 0 := by exact_mod_cast hk3
    have hk6 : -1 < k := by exact_mod_cast hk4
    omega
  obtain ⟨-, cp, sp⟩ := mixCurve_double hp' nep
  obtain ⟨-, cq, sq⟩ := mixCurve_double hq' neq
  show ¬ (planeDet (deriv mixCurve p₁) (deriv mixCurve p₂) < 0 ↔
    planeDet (deriv mixCurve q₁) (deriv mixCurve q₂) < 0)
  rw [planeDet_deriv_mixCurve_neg_iff hp' nep, planeDet_deriv_mixCurve_neg_iff hq' neq]
  exact not_cos_neg_iff_of_lt h1 h2 h3 h4 cp cq (cos_ne_zero_of_sin_eq sp)
    (cos_ne_zero_of_sin_eq sq)

end

end Witness

end Diagram
