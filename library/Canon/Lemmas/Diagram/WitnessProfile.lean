/-
Closed plane curves of the form `t ↦ (cos t · φ (sin t), sin t)` and the knot diagrams made of them.
-/
import Canon.Lemmas.Diagram.WitnessTools
import Canon.Lemmas.Diagram.PlaneCrossings
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Profile curves

For a smooth function `φ` of one real variable the curve `t ↦ (cos t · φ (sin t), sin t)` is the
unit circle with every horizontal chord rescaled by the factor `φ` of its height.  Two distinct
points of the circle are sent to the same point exactly if they lie at the same height `w`, on
opposite sides, and `φ w = 0`; so the double points of the curve are the points `(0, w)` with
`φ w = 0` and `-1 < w < 1`, and each zero of `φ` at which `φ` has non-zero derivative is a
transversal double point.  Near such a zero the curve makes a kink.

## Main definitions

* `Diagram.Witness.profCurve φ`: the curve.
* `Diagram.Witness.profDiagram φ η`: the knot diagram on this curve; at the double point of height
  `w` the branch on the right (`cos t > 0`) passes over if `η w > 0` and under if `η w < 0`.
* `Diagram.Witness.cut`: a smooth step from `0` (on `w ≤ 3/10`) to `1` (on `2/5 ≤ w`).
-/

open scoped ContDiff Topology

noncomputable section

namespace Diagram

namespace Witness

/-! ### The smooth step -/

/-- A smooth step: `0` for `w ≤ 3/10`, `1` for `2/5 ≤ w`, between `0` and `1` everywhere. -/
def cut (w : ℝ) : ℝ := Real.smoothTransition (10 * w - 3)

/-- The step is smooth. -/
theorem contDiff_cut : ContDiff ℝ ∞ cut :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The step is nonnegative. -/
theorem cut_nonneg (w : ℝ) : 0 ≤ cut w := Real.smoothTransition.nonneg _

/-- The step is at most `1`. -/
theorem cut_le_one (w : ℝ) : cut w ≤ 1 := Real.smoothTransition.le_one _

/-- The step vanishes below `3/10`. -/
theorem cut_of_le {w : ℝ} (h : w ≤ 3 / 10) : cut w = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The step is `1` above `2/5`. -/
theorem cut_of_ge {w : ℝ} (h : 2 / 5 ≤ w) : cut w = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The step is positive above `3/10`. -/
theorem cut_pos {w : ℝ} (h : 3 / 10 < w) : 0 < cut w :=
  Real.smoothTransition.pos_of_pos (by linarith)

/-- Near a point above `2/5` the step is constantly `1`. -/
theorem cut_eventuallyEq_one {w : ℝ} (h : 2 / 5 < w) : cut =ᶠ[𝓝 w] fun _ => 1 := by
  filter_upwards [lt_mem_nhds h] with v hv
  exact cut_of_ge hv.le

/-- Near a point below `3/10` the step is constantly `0`. -/
theorem cut_eventuallyEq_zero {w : ℝ} (h : w < 3 / 10) : cut =ᶠ[𝓝 w] fun _ => 0 := by
  filter_upwards [gt_mem_nhds h] with v hv
  exact cut_of_le hv.le

/-! ### Profile curves -/

/-- The first coordinate of the profile curve of `φ`. -/
def profX (φ : ℝ → ℝ) (t : ℝ) : ℝ := Real.cos t * φ (Real.sin t)

/-- The profile curve of `φ`: the point of the unit circle with parameter `t` is moved
horizontally so that its first coordinate is multiplied by `φ (sin t)`. -/
def profCurve (φ : ℝ → ℝ) : ℝ → EuclideanSpace ℝ (Fin 2) := planeCurve (profX φ) Real.sin

/-- The coordinates of a profile curve. -/
theorem profCurve_apply (φ : ℝ → ℝ) (t : ℝ) :
    profCurve φ t = !₂[Real.cos t * φ (Real.sin t), Real.sin t] := rfl

/-- The first coordinate of a profile curve is smooth. -/
theorem contDiff_profX {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (profX φ) :=
  Real.contDiff_cos.mul (hφ.comp Real.contDiff_sin)

/-- A profile curve is smooth. -/
theorem contDiff_profCurve {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (profCurve φ) :=
  contDiff_planeCurve (contDiff_profX hφ) Real.contDiff_sin

/-- A profile curve has period `2π`. -/
theorem periodic_profCurve (φ : ℝ → ℝ) : Function.Periodic (profCurve φ) (2 * Real.pi) := by
  refine periodic_planeCurve (fun t => ?_) Real.sin_periodic
  simp only [profX, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The derivative of the first coordinate of a profile curve. -/
theorem hasDerivAt_profX {φ : ℝ → ℝ} {φ' t : ℝ} (hφ : HasDerivAt φ φ' (Real.sin t)) :
    HasDerivAt (profX φ) (-Real.sin t * φ (Real.sin t) + Real.cos t * (φ' * Real.cos t)) t :=
  (Real.hasDerivAt_cos t).mul (hφ.comp t (Real.hasDerivAt_sin t))

/-- The velocity of a profile curve. -/
theorem hasDerivAt_profCurve {φ : ℝ → ℝ} {φ' t : ℝ} (hφ : HasDerivAt φ φ' (Real.sin t)) :
    HasDerivAt (profCurve φ)
      !₂[-Real.sin t * φ (Real.sin t) + Real.cos t * (φ' * Real.cos t), Real.cos t] t :=
  hasDerivAt_planeCurve (hasDerivAt_profX hφ) (Real.hasDerivAt_sin t)

/-- The velocity of a profile curve. -/
theorem deriv_profCurve {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (t : ℝ) :
    deriv (profCurve φ) t =
      !₂[-Real.sin t * φ (Real.sin t) + Real.cos t * (deriv φ (Real.sin t) * Real.cos t),
        Real.cos t] :=
  (hasDerivAt_profCurve ((hφ.differentiable (by simp)).differentiableAt.hasDerivAt)).deriv

/-- The velocity of a profile curve vanishes nowhere if `φ` does not vanish at `1` and `-1`. -/
theorem deriv_profCurve_ne_zero {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h1 : φ 1 ≠ 0)
    (h2 : φ (-1) ≠ 0) (t : ℝ) : deriv (profCurve φ) t ≠ 0 := by
  rw [deriv_profCurve hφ]
  by_cases hc : Real.cos t = 0
  · refine mk_ne_zero (Or.inl ?_)
    have hs : Real.sin t = 1 ∨ Real.sin t = -1 := by
      have h := Real.sin_sq_add_cos_sq t
      rw [hc] at h
      have h' : (Real.sin t - 1) * (Real.sin t + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 h' with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (add_eq_zero_iff_eq_neg.1 h)
    rcases hs with hs | hs
    · rw [hc, hs]
      simpa using h1
    · rw [hc, hs]
      simpa using h2
  · exact mk_ne_zero (Or.inr hc)

/-- Two points of a profile curve coincide exactly if the parameters have the same sine and either
the same cosine, or opposite cosines while `φ` vanishes at this sine. -/
theorem profCurve_eq_iff {φ : ℝ → ℝ} {s t : ℝ} :
    profCurve φ s = profCurve φ t ↔
      Real.sin s = Real.sin t ∧
        (Real.cos s = Real.cos t ∨ Real.cos s = -Real.cos t ∧ φ (Real.sin s) = 0) := by
  rw [profCurve, planeCurve_eq_iff]
  simp only [profX]
  constructor
  · rintro ⟨hx, hy⟩
    refine ⟨hy, ?_⟩
    rw [← hy] at hx
    have hsq : Real.cos s ^ 2 = Real.cos t ^ 2 := by
      have h1 := Real.sin_sq_add_cos_sq s
      have h2 := Real.sin_sq_add_cos_sq t
      rw [hy] at h1
      linarith
    have hcc : (Real.cos s - Real.cos t) * (Real.cos s + Real.cos t) = 0 := by nlinarith
    rcases mul_eq_zero.1 hcc with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · by_cases h0 : φ (Real.sin s) = 0
      · exact Or.inr ⟨add_eq_zero_iff_eq_neg.1 h, h0⟩
      · left
        have h3 : (Real.cos s - Real.cos t) * φ (Real.sin s) = 0 := by linarith
        have h4 := (mul_eq_zero.1 h3).resolve_right h0
        exact sub_eq_zero.1 h4
  · rintro ⟨hy, h | ⟨_, h0⟩⟩
    · exact ⟨by rw [h, hy], hy⟩
    · refine ⟨?_, hy⟩
      rw [← hy, h0]
      simp

/-- Parameters with the same sine and the same cosine are the same point of the circle. -/
theorem sameParam_of_sin_eq_of_cos_eq {s t : ℝ} (hs : Real.sin s = Real.sin t)
    (hc : Real.cos s = Real.cos t) : SameParam (0 : Fin 1) 0 s t :=
  ⟨rfl, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq hc hs⟩

/-- The same point of the circle has the same sine and cosine. -/
theorem sin_eq_and_cos_eq_of_sameParam {i j : Fin 1} {s t : ℝ} (h : SameParam i j s t) :
    Real.sin s = Real.sin t ∧ Real.cos s = Real.cos t := by
  obtain ⟨_, k, hk⟩ := h
  have e : s = t + k * (2 * Real.pi) := by linarith
  rw [e]
  exact ⟨Real.sin_add_int_mul_two_pi t k, Real.cos_add_int_mul_two_pi t k⟩

/-- At two distinct points of the circle with the same image under a profile curve, the sines
agree, the cosines are opposite and not zero, and `φ` vanishes at the common sine. -/
theorem profCurve_double {φ : ℝ → ℝ} {i j : Fin 1} {s t : ℝ} (e : profCurve φ s = profCurve φ t)
    (ne : ¬ SameParam i j s t) :
    Real.sin s = Real.sin t ∧ Real.cos s = -Real.cos t ∧ Real.cos s ≠ 0 ∧
      φ (Real.sin s) = 0 := by
  have hij : SameParam i j s t ↔ SameParam (0 : Fin 1) 0 s t := by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  rw [hij] at ne
  obtain ⟨hs, h | ⟨hc, h0⟩⟩ := profCurve_eq_iff.1 e
  · exact absurd (sameParam_of_sin_eq_of_cos_eq hs h) ne
  · refine ⟨hs, hc, fun hz => ne (sameParam_of_sin_eq_of_cos_eq hs ?_), h0⟩
    rw [hz] at hc
    rw [hz]
    linarith

/-- The determinant of the velocities at the two parameters of a double point of a profile
curve. -/
theorem planeDet_deriv_profCurve {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {s t : ℝ}
    (hs : Real.sin s = Real.sin t) (hc : Real.cos s = -Real.cos t) (h0 : φ (Real.sin s) = 0) :
    planeDet (deriv (profCurve φ) s) (deriv (profCurve φ) t) =
      2 * Real.cos t ^ 3 * deriv φ (Real.sin t) := by
  rw [deriv_profCurve hφ, deriv_profCurve hφ, planeDet_mk, ← hs, h0, hc]
  ring

/-- Two parameters `s < t` of an arc shorter than the whole circle have the same image under a
profile curve exactly if they have the same sine and opposite cosines and `φ` vanishes at this
sine. -/
theorem profCurve_eq_iff_of_mem {φ : ℝ → ℝ} {a b s t : ℝ} (hab : b - a < 2 * Real.pi)
    (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) (hst : s < t) :
    profCurve φ s = profCurve φ t ↔
      Real.sin s = Real.sin t ∧ Real.cos s = -Real.cos t ∧ φ (Real.sin s) = 0 := by
  rw [profCurve_eq_iff]
  constructor
  · rintro ⟨h1, h | ⟨h2, h3⟩⟩
    · exact absurd (eq_of_sin_eq_of_cos_eq_of_mem hab hs ht h1 h) hst.ne
    · exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, Or.inr ⟨h2, h3⟩⟩

/-! ### Profile diagrams -/

/-- The knot diagram on the profile curve of `φ`.  The function `φ` is smooth, does not vanish at
`1` and `-1`, and has non-zero derivative at each of its zeros, so that the double points of the
curve, the points `(0, w)` with `φ w = 0` and `-1 < w < 1`, are transversal.  At such a double
point the branch through the parameter `t` with `cos t · η w > 0` is the overcrossing; `η` does not
vanish at the zeros of `φ`. -/
def profDiagram (φ η : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (h1 : φ 1 ≠ 0) (h2 : φ (-1) ≠ 0)
    (hz : ∀ w, φ w = 0 → deriv φ w ≠ 0 ∧ η w ≠ 0) : PlaneDiagram 1 :=
  ofHeight (fun _ => profCurve φ) (fun _ t => Real.cos t * η (Real.sin t))
    (fun _ => contDiff_profCurve hφ) (fun _ => periodic_profCurve φ)
    (fun _ t => deriv_profCurve_ne_zero hφ h1 h2 t)
    (fun i j s t e ne => by
      obtain ⟨hs, hc, hc0, h0⟩ := profCurve_double e ne
      rw [planeDet_deriv_profCurve hφ hs hc h0]
      have hct : Real.cos t ≠ 0 := fun h => hc0 (by rw [hc, h, neg_zero])
      rw [hs] at h0
      exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 3 hct)) (hz _ h0).1)
    (fun i j k s t u e e' => by
      by_contra hcon
      rw [not_or, not_or] at hcon
      obtain ⟨_, hc1, hc0, _⟩ := profCurve_double e hcon.1
      obtain ⟨_, hc2, _, _⟩ := profCurve_double e' hcon.2.1
      obtain ⟨_, hc3, _, _⟩ := profCurve_double (e.trans e') hcon.2.2
      apply hc0
      linarith)
    (fun _ t => by simp only [Real.cos_add_two_pi, Real.sin_add_two_pi])
    (fun i j s t e ne => by
      obtain ⟨hs, hc, hc0, h0⟩ := profCurve_double e ne
      rw [← hs, hc]
      intro h
      have h3 : Real.cos t * η (Real.sin s) = 0 := by linarith
      have hct : Real.cos t ≠ 0 := fun h => hc0 (by rw [hc, h, neg_zero])
      exact (hz _ h0).2 ((mul_eq_zero.1 h3).resolve_left hct))

section

variable (φ η : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (h1 : φ 1 ≠ 0) (h2 : φ (-1) ≠ 0)
  (hz : ∀ w, φ w = 0 → deriv φ w ≠ 0 ∧ η w ≠ 0)

/-- The curve of a profile diagram. -/
theorem profDiagram_apply (i : Fin 1) (t : ℝ) :
    profDiagram φ η hφ h1 h2 hz i t = !₂[Real.cos t * φ (Real.sin t), Real.sin t] := rfl

/-- The curve of a profile diagram is the profile curve. -/
theorem profDiagram_apply' (i : Fin 1) (t : ℝ) :
    profDiagram φ η hφ h1 h2 hz i t = profCurve φ t := rfl

/-- Two parameters of a profile diagram have the same image exactly if they have the same sine and
either the same cosine, or opposite cosines while `φ` vanishes at this sine. -/
theorem profDiagram_eq_iff (i j : Fin 1) (s t : ℝ) :
    profDiagram φ η hφ h1 h2 hz i s = profDiagram φ η hφ h1 h2 hz j t ↔
      Real.sin s = Real.sin t ∧
        (Real.cos s = Real.cos t ∨ Real.cos s = -Real.cos t ∧ φ (Real.sin s) = 0) :=
  profCurve_eq_iff

/-- The velocity of a profile diagram. -/
theorem deriv_profDiagram (i : Fin 1) (t : ℝ) :
    deriv (profDiagram φ η hφ h1 h2 hz i) t =
      !₂[-Real.sin t * φ (Real.sin t) + Real.cos t * (deriv φ (Real.sin t) * Real.cos t),
        Real.cos t] :=
  deriv_profCurve hφ t

/-- The overcrossings of a profile diagram: the branch through `t` is chosen exactly if `φ`
vanishes at `sin t`, and `cos t · η (sin t) > 0`. -/
theorem profDiagram_isOver_iff (i : Fin 1) (t : ℝ) :
    (profDiagram φ η hφ h1 h2 hz).IsOver i t ↔
      φ (Real.sin t) = 0 ∧ 0 < Real.cos t * η (Real.sin t) := by
  constructor
  · rintro ⟨j, u, e, ne, hlt⟩
    obtain ⟨hs, hc, hc0, h0⟩ := profCurve_double e ne
    refine ⟨h0, ?_⟩
    have hcu : Real.cos u = -Real.cos t := le_antisymm (le_neg.2 hc.le) (neg_le.2 hc.ge)
    have hlt' : Real.cos u * η (Real.sin u) < Real.cos t * η (Real.sin t) := hlt
    rw [← hs, hcu] at hlt'
    linarith
  · rintro ⟨h0, hpos⟩
    have hc0 : Real.cos t ≠ 0 := by
      intro h
      rw [h, zero_mul] at hpos
      exact lt_irrefl _ hpos
    refine ⟨i, Real.pi - t, ?_, ?_, ?_⟩
    · exact profCurve_eq_iff.2
        ⟨by rw [Real.sin_pi_sub], Or.inr ⟨by rw [Real.cos_pi_sub, neg_neg], h0⟩⟩
    · intro hsame
      have := (sin_eq_and_cos_eq_of_sameParam hsame).2
      rw [Real.cos_pi_sub] at this
      exact hc0 (self_eq_neg.1 this)
    · show Real.cos (Real.pi - t) * η (Real.sin (Real.pi - t)) < Real.cos t * η (Real.sin t)
      rw [Real.cos_pi_sub, Real.sin_pi_sub]
      linarith

/-- The cosine of the arcsine of a number strictly between `-1` and `1` is positive. -/
theorem cos_arcsin_pos {w : ℝ} (hw1 : -1 < w) (hw2 : w < 1) : 0 < Real.cos (Real.arcsin w) :=
  Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arcsin.2 hw1, Real.arcsin_lt_pi_div_two.2 hw2⟩

/-- The two parameters `arcsin w` and `π - arcsin w` are different points of the circle, for `w`
strictly between `-1` and `1`. -/
theorem not_sameParam_arcsin {w : ℝ} (hw1 : -1 < w) (hw2 : w < 1) (i j : Fin 1) :
    ¬ SameParam i j (Real.arcsin w) (Real.pi - Real.arcsin w) := by
  intro h
  have h3 := (sin_eq_and_cos_eq_of_sameParam h).2
  rw [Real.cos_pi_sub] at h3
  linarith [cos_arcsin_pos hw1 hw2]

/-- The two parameters `arcsin w` and `π - arcsin w` have the same image `(0, w)` under a profile
diagram when `φ w = 0`. -/
theorem profDiagram_arcsin {w : ℝ} (h0 : φ w = 0) (hw1 : -1 < w) (hw2 : w < 1) (i : Fin 1) :
    profDiagram φ η hφ h1 h2 hz i (Real.arcsin w) = !₂[0, w] ∧
      profDiagram φ η hφ h1 h2 hz i (Real.pi - Real.arcsin w) = !₂[0, w] := by
  rw [profDiagram_apply, profDiagram_apply, Real.sin_pi_sub, Real.sin_arcsin hw1.le hw2.le, h0,
    mul_zero, mul_zero]
  exact ⟨rfl, rfl⟩

/-- The crossings of a profile diagram are the points `(0, w)` with `φ w = 0` and `-1 < w < 1`. -/
theorem crossings_profDiagram :
    (profDiagram φ η hφ h1 h2 hz).crossings =
      {p | ∃ w, φ w = 0 ∧ -1 < w ∧ w < 1 ∧ p = !₂[0, w]} := by
  ext p
  constructor
  · rintro ⟨i, j, s, t, rfl, e, ne⟩
    have e' : profCurve φ s = profCurve φ t := e.symm
    obtain ⟨hs, hc, hc0, h0⟩ := profCurve_double e' ne
    have hsq := Real.sin_sq_add_cos_sq s
    have hpos : 0 < Real.cos s ^ 2 := by positivity
    refine ⟨Real.sin s, h0, ?_, ?_, ?_⟩
    · nlinarith [Real.neg_one_le_sin s, Real.sin_le_one s]
    · nlinarith [Real.neg_one_le_sin s, Real.sin_le_one s]
    · rw [profDiagram_apply, h0, mul_zero]
  · rintro ⟨w, h0, hw1, hw2, rfl⟩
    obtain ⟨e1, e2⟩ := profDiagram_arcsin φ η hφ h1 h2 hz h0 hw1 hw2 0
    exact ⟨0, 0, Real.arcsin w, Real.pi - Real.arcsin w, e1, e2, not_sameParam_arcsin hw1 hw2 0 0⟩

/-- The local writhe of a profile diagram at its crossing `(0, w)`: it is `1` exactly if `η w` and
the derivative of `φ` at `w` have opposite signs. -/
theorem localWrithe_profDiagram {w : ℝ} (h0 : φ w = 0) (hw1 : -1 < w) (hw2 : w < 1) :
    (profDiagram φ η hφ h1 h2 hz).localWrithe !₂[0, w] =
      if η w * deriv φ w < 0 then 1 else -1 := by
  obtain ⟨e1, e2⟩ := profDiagram_arcsin φ η hφ h1 h2 hz h0 hw1 hw2 0
  have hc := cos_arcsin_pos hw1 hw2
  have hsin : Real.sin (Real.arcsin w) = w := Real.sin_arcsin hw1.le hw2.le
  have hne := not_sameParam_arcsin hw1 hw2 0 0
  have hc3 : 0 < Real.cos (Real.arcsin w) ^ 3 := pow_pos hc 3
  rcases lt_or_gt_of_ne (hz w h0).2 with he | he
  · -- the branch on the left passes over
    have ho : (profDiagram φ η hφ h1 h2 hz).IsOver 0 (Real.pi - Real.arcsin w) := by
      rw [profDiagram_isOver_iff, Real.sin_pi_sub, Real.cos_pi_sub, hsin]
      exact ⟨h0, by nlinarith⟩
    have key := (profDiagram φ η hφ h1 h2 hz).localWrithe_of_over (e2.trans e1.symm)
      (fun h => hne h.symm) ho
    rw [e2] at key
    rw [key]
    have hdet : planeDet (deriv (profDiagram φ η hφ h1 h2 hz 0) (Real.pi - Real.arcsin w))
        (deriv (profDiagram φ η hφ h1 h2 hz 0) (Real.arcsin w)) =
        2 * Real.cos (Real.arcsin w) ^ 3 * deriv φ w := by
      have := planeDet_deriv_profCurve hφ (s := Real.pi - Real.arcsin w) (t := Real.arcsin w)
        (by rw [Real.sin_pi_sub]) (by rw [Real.cos_pi_sub]) (by rw [Real.sin_pi_sub, hsin, h0])
      rw [hsin] at this
      exact this
    rw [hdet]
    by_cases hd : deriv φ w < 0
    · rw [if_neg (by nlinarith), if_neg ((mul_nonneg_of_nonpos_of_nonpos he.le hd.le).not_gt)]
    · rw [not_lt] at hd
      have hd' : 0 < deriv φ w := lt_of_le_of_ne hd (Ne.symm (hz w h0).1)
      rw [if_pos (mul_pos (mul_pos zero_lt_two hc3) hd'), if_pos (mul_neg_of_neg_of_pos he hd')]
  · -- the branch on the right passes over
    have ho : (profDiagram φ η hφ h1 h2 hz).IsOver 0 (Real.arcsin w) := by
      rw [profDiagram_isOver_iff, hsin]
      exact ⟨h0, mul_pos hc he⟩
    have key := (profDiagram φ η hφ h1 h2 hz).localWrithe_of_over (e1.trans e2.symm) hne ho
    rw [e1] at key
    rw [key]
    have hdet : planeDet (deriv (profDiagram φ η hφ h1 h2 hz 0) (Real.arcsin w))
        (deriv (profDiagram φ η hφ h1 h2 hz 0) (Real.pi - Real.arcsin w)) =
        -(2 * Real.cos (Real.arcsin w) ^ 3 * deriv φ w) := by
      have := planeDet_deriv_profCurve hφ (s := Real.arcsin w) (t := Real.pi - Real.arcsin w)
        (by rw [Real.sin_pi_sub]) (by rw [Real.cos_pi_sub, neg_neg]) (by rw [hsin, h0])
      rw [Real.sin_pi_sub, hsin, Real.cos_pi_sub] at this
      rw [show profDiagram φ η hφ h1 h2 hz 0 = profCurve φ from rfl, this]
      ring
    rw [hdet]
    by_cases hd : deriv φ w < 0
    · rw [if_pos (by nlinarith), if_pos (mul_neg_of_pos_of_neg he hd)]
    · rw [not_lt] at hd
      have hd' : 0 < deriv φ w := lt_of_le_of_ne hd (Ne.symm (hz w h0).1)
      rw [if_neg ((neg_nonpos.2 (mul_nonneg (mul_nonneg zero_le_two hc3.le) hd)).not_gt), if_neg
          ((mul_nonneg he.le hd).not_gt)]

end

end Witness

end Diagram
