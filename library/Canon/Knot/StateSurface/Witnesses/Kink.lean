/-
The all-A state surface of a diagram of the unknot with one crossing.
-/
import Canon.Knot.StateSurface
import Canon.Lemmas.Jordan.CutHomeomorph
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Knot.KinkKnot
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The state surface of the figure-eight curve

Over the figure-eight curve `t ↦ (sin t, sin t cos t)` lies a knot which is in the plane outside
a box about the origin. Its two all-`A` state circles are the two lobes cut along the chords
`x = ± sin (1/4)`; with a disc under each lobe and the twisted band they give a state surface.

## Main results

* `Diagram.StateKink.link`, `Diagram.StateKink.surface`: the knot and the surface.
* `Diagram.StateKink.isAllAStateSurface`: the surface is an all-`A` state surface.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Diagram.StateKink

open PlaneDiagram

/-- The sine of the half width of the box. -/
def c : ℝ := Real.sin (1 / 4)

/-- The cosine of the half width of the box. -/
def C : ℝ := Real.cos (1 / 4)

theorem c_pos : 0 < c := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])

theorem C_pos : 0 < C :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩

theorem c_sq_add_C_sq : c ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq _

/-- The height of the knot as a function of the cosine of the parameter. -/
def height (x : ℝ) : ℝ := expNegInvGlue (x - C) - expNegInvGlue (-x - C)

theorem height_pos {x : ℝ} (h : C < x) : 0 < height x := by
  have := C_pos
  rw [height, expNegInvGlue.zero_of_nonpos (show -x - C ≤ 0 by linarith), sub_zero]
  exact expNegInvGlue.pos_of_pos (by linarith)

theorem height_neg {x : ℝ} (h : x < -C) : height x < 0 := by
  have := C_pos
  rw [height, expNegInvGlue.zero_of_nonpos (show x - C ≤ 0 by linarith), zero_sub, neg_lt_zero]
  exact expNegInvGlue.pos_of_pos (by linarith)

theorem height_eq_zero {x : ℝ} (h : |x| ≤ C) : height x = 0 := by
  have := abs_le.1 h
  rw [height, expNegInvGlue.zero_of_nonpos (by linarith), expNegInvGlue.zero_of_nonpos (by linarith),
    sub_zero]

theorem contDiff_height : ContDiff ℝ ∞ height :=
  (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).sub
    (expNegInvGlue.contDiff.comp (contDiff_id.neg.sub contDiff_const))

/-- The point of the knot with given cosine and sine of the parameter. -/
def point (x y : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[y, y * x, height x]

/-- The knot as a curve. -/
def curve (t : ℝ) : EuclideanSpace ℝ (Fin 3) := point (Real.cos t) (Real.sin t)

theorem contDiff_curve : ContDiff ℝ ∞ curve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_sin
  · exact Real.contDiff_sin.mul Real.contDiff_cos
  · exact contDiff_height.comp Real.contDiff_cos

theorem deriv_curve_ne_zero (t : ℝ) : deriv curve t ≠ 0 := by
  intro h
  have hd := ((contDiff_curve.differentiable (by simp)) t).hasDerivAt
  rw [h, Knot.hasDerivAt_euclidean_iff] at hd
  have h0 : Real.cos t = 0 := (Real.hasDerivAt_sin t).unique (hd 0)
  have h1 : Real.cos t * Real.cos t + Real.sin t * -Real.sin t = 0 :=
    ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)).unique (hd 1)
  nlinarith [Real.sin_sq_add_cos_sq t]

theorem height_cos_eq_imp {s t : ℝ} (hs : Real.sin s = 0) (ht : Real.sin t = 0)
    (h : height (Real.cos s) = height (Real.cos t)) : Real.cos s = Real.cos t := by
  have hC : C < 1 := by nlinarith [c_pos, C_pos, c_sq_add_C_sq]
  have p1 := height_pos hC
  have p2 := height_neg (neg_lt_neg hC)
  rcases Real.sin_eq_zero_iff_cos_eq.1 hs with a | a <;>
    rcases Real.sin_eq_zero_iff_cos_eq.1 ht with b | b <;> rw [a, b] at h ⊢ <;> linarith

theorem curve_injective {s t : ℝ} (h : curve s = curve t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : Real.sin s = Real.sin t := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.sin s * Real.cos s = Real.sin t * Real.cos t :=
    congrFun (congrArg WithLp.ofLp h) 1
  have h2 : height (Real.cos s) = height (Real.cos t) := congrFun (congrArg WithLp.ofLp h) 2
  refine Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq ?_ h0
  by_cases hs : Real.sin s = 0
  · exact height_cos_eq_imp hs (h0 ▸ hs) h2
  · rw [← h0] at h1
    exact mul_left_cancel₀ hs h1

/-- The knot over the figure-eight curve, in the plane outside the box. -/
def link : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ => curve) (fun _ => contDiff_curve)
    (fun _ t => by simp [curve]) (fun _ => deriv_curve_ne_zero)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, curve_injective h⟩)

theorem link_apply (i : Fin 1) (t : ℝ) : link i t = curve t := rfl

theorem carrier_link : link.carrier = range curve :=
  iUnion_const (ι := Fin 1) (range curve)

theorem vertProj_curve (t : ℝ) : vertProj (curve t) = Example.kinkPlane 0 t := by
  ext i
  fin_cases i <;> simp [vertProj, curve, point, Example.kinkPlane_apply, kinkCurve]

theorem isProjectionOf : Example.kinkPlane.IsProjectionOf link := by
  refine ⟨fun i t => ?_, fun i j s t h hne => ?_⟩
  · rw [link_apply, vertProj_curve, Subsingleton.elim i 0]
  · rw [Example.kinkPlane_isOver_iff, link_apply, link_apply]
    obtain ⟨-, -, hc, hor⟩ := kinkCurve_double_point h
      fun hk => hne ⟨Subsingleton.elim i j, hk⟩
    have hC : C < 1 := by nlinarith [c_pos, C_pos, c_sq_add_C_sq]
    have p1 := height_pos hC
    have p2 := height_neg (neg_lt_neg hC)
    change Real.cos s = 1 ↔ height (Real.cos t) < height (Real.cos s)
    rcases hor with h1 | h1
    · rw [show Real.cos t = -1 by linarith, h1]
      exact iff_of_true rfl (by linarith)
    · rw [show Real.cos t = 1 by linarith, h1]
      exact iff_of_false (by norm_num) (by linarith)

/-- The chart of the box at the origin. -/
def chart (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.sin ((p.1 - p.2) / 4), Real.sin ((p.1 + p.2) / 4) * Real.cos ((p.1 + p.2) / 4)]

/-- The height of the overcrossing arc. -/
def over (s : ℝ) : ℝ := height (Real.cos (s / 4))

/-- The height of the undercrossing arc. -/
def under (s : ℝ) : ℝ := height (-Real.cos (s / 4))

theorem sin_mul_cos_injOn {a b : ℝ} (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2)
    (h : Real.sin a * Real.cos a = Real.sin b * Real.cos b) : a = b := by
  have := Real.pi_gt_three
  rw [abs_le] at ha hb
  have h2 : Real.sin (2 * a) = Real.sin (2 * b) := by
    rw [Real.sin_two_mul, Real.sin_two_mul]; linarith
  have := Real.injOn_sin (show 2 * a ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
    (show 2 * b ∈ Icc _ _ from ⟨by linarith, by linarith⟩) h2
  linarith

theorem abs_of_mem_square {p : ℝ × ℝ} (hp : p ∈ square) :
    |(p.1 - p.2) / 4| ≤ 1 / 2 ∧ |(p.1 + p.2) / 4| ≤ 1 / 2 := by
  obtain ⟨⟨a, b⟩, c', d⟩ := hp
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

theorem abs_sin_le {a : ℝ} (h : |a| ≤ 1 / 4) : |Real.sin a| ≤ c := by
  have := Real.pi_gt_three
  rw [abs_le] at h ⊢
  constructor
  · rw [c, ← Real.sin_neg]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h.1
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h.2

theorem cos_eq_or {t a : ℝ} (h : Real.sin t = Real.sin a) :
    Real.cos t = Real.cos a ∨ Real.cos t = -Real.cos a := by
  refine eq_or_eq_neg_of_sq_eq_sq _ _ ?_
  rw [Real.cos_sq', Real.cos_sq', h]

/-- Which points of the knot lie over the box. -/
theorem curve_over_chart {t : ℝ} {p : ℝ × ℝ} (hp : p ∈ square)
    (h : vertProj (curve t) = chart p) :
    (∃ s ∈ Icc (-1 : ℝ) 1, curve t = lift (chart (s, 0)) (over s) ∧ |Real.sin t| ≤ c) ∨
      ∃ s ∈ Icc (-1 : ℝ) 1, curve t = lift (chart (0, s)) (under s) ∧ |Real.sin t| ≤ c := by
  obtain ⟨ha, hb⟩ := abs_of_mem_square hp
  have h0 : Real.sin t = Real.sin ((p.1 - p.2) / 4) := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.sin t * Real.cos t =
      Real.sin ((p.1 + p.2) / 4) * Real.cos ((p.1 + p.2) / 4) :=
    congrFun (congrArg WithLp.ofLp h) 1
  rw [h0] at h1
  rcases cos_eq_or h0 with hc | hc <;> rw [hc] at h1
  · have := sin_mul_cos_injOn ha hb h1
    have hu : p.2 = 0 := by linarith
    refine Or.inl ⟨p.1, hp.1, ?_, ?_⟩
    · simp [curve, point, lift, chart, over, h0, hc, hu]
    · rw [h0, hu, sub_zero]
      exact abs_sin_le (abs_le.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
  · have := sin_mul_cos_injOn (a := -((p.1 - p.2) / 4)) (by rwa [abs_neg]) hb
      (by rw [Real.sin_neg, Real.cos_neg]; linarith)
    have hs : p.1 = 0 := by linarith
    refine Or.inr ⟨p.2, hp.2, ?_, ?_⟩
    · simp [curve, point, lift, chart, under, h0, hc, hs, neg_div]
    · rw [h0, hs, zero_sub, neg_div, Real.sin_neg, abs_neg]
      exact abs_sin_le (abs_le.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩)

theorem cos_quarter_gt {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) : C < Real.cos (s / 4) := by
  rw [← Real.cos_abs (s / 4)]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_gt_three])
    (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)

/-- A point of the knot with small sine is over the box. -/
theorem mem_chart_of_abs_sin_le {t : ℝ} (h : |Real.sin t| ≤ c) :
    vertProj (curve t) ∈ chart '' square := by
  have hpi := Real.pi_gt_three
  set a := Real.arcsin (Real.sin t) with hadef
  have hc1 : Real.arcsin c = 1 / 4 := Real.arcsin_sin (by linarith) (by linarith)
  have ha : a ∈ Icc (-(1 / 4) : ℝ) (1 / 4) := by
    obtain ⟨h1, h2⟩ := abs_le.1 h
    refine ⟨?_, hc1 ▸ Real.monotone_arcsin h2⟩
    rw [← hc1, ← Real.arcsin_neg]
    exact Real.monotone_arcsin h1
  have hsin : Real.sin a = Real.sin t :=
    Real.sin_arcsin (Real.neg_one_le_sin t) (Real.sin_le_one t)
  rcases cos_eq_or hsin.symm with hc | hc
  · refine ⟨(4 * a, 0), ⟨⟨by linarith [ha.1], by linarith [ha.2]⟩, by norm_num⟩, ?_⟩
    ext i
    fin_cases i <;> simp [chart, vertProj, curve, point, hc, hsin]
  · refine ⟨(0, -(4 * a)), ⟨by norm_num, by linarith [ha.2], by linarith [ha.1]⟩, ?_⟩
    ext i
    fin_cases i <;> simp [chart, vertProj, curve, point, hc, hsin, neg_div]

theorem hasFDerivAt_chart (p : ℝ × ℝ) : HasFDerivAt chart (fderiv ℝ chart p) p :=
  (((contDiff_euclidean (n := ∞)).2 fun i => by
    fin_cases i <;> simp [chart] <;> fun_prop).differentiable (by simp) p).hasFDerivAt

theorem contDiff_chart : ContDiff ℝ ∞ chart :=
  (contDiff_euclidean (n := ∞)).2 fun i => by
    fin_cases i <;> simp [chart] <;> fun_prop

/-- The coordinates of the derivative of the chart in a direction. -/
theorem fderiv_chart (p v : ℝ × ℝ) :
    fderiv ℝ chart p v 0 = Real.cos ((p.1 - p.2) / 4) * ((v.1 - v.2) / 4) ∧
      fderiv ℝ chart p v 1 = (Real.cos ((p.1 + p.2) / 4) ^ 2 - Real.sin ((p.1 + p.2) / 4) ^ 2) *
        ((v.1 + v.2) / 4) := by
  have hl : HasDerivAt (fun x : ℝ => p + x • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hf : HasFDerivAt chart (fderiv ℝ chart p) (p + (0 : ℝ) • v) := by
    simpa using hasFDerivAt_chart p
  have hd := (Knot.hasDerivAt_euclidean_iff.1 (hf.comp_hasDerivAt (0 : ℝ) hl))
  have e1 : HasDerivAt (fun x : ℝ => ((p + x • v).1 - (p + x • v).2) / 4) ((v.1 - v.2) / 4) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).mul_const (v.1 - v.2)).const_add (p.1 - p.2)).div_const 4)
    simp only [id_eq, one_mul] at this
    exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp; ring)
  have e2 : HasDerivAt (fun x : ℝ => ((p + x • v).1 + (p + x • v).2) / 4) ((v.1 + v.2) / 4) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).mul_const (v.1 + v.2)).const_add (p.1 + p.2)).div_const 4)
    simp only [id_eq, one_mul] at this
    exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp; ring)
  constructor
  · have := (hd 0).unique (by simpa [chart] using e1.sin)
    simpa using this
  · have := (hd 1).unique (by simpa [chart] using e2.sin.fun_mul e2.cos)
    rw [this]; ring

theorem isCrossingBox : IsCrossingBox link.carrier (chart (0, 0)) chart over under := by
  have hpi := Real.pi_gt_three
  refine ⟨rfl, contDiff_chart, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun s hs => ⟨?_, ?_⟩, ?_⟩
  · intro p hp q hq h
    obtain ⟨ha, hb⟩ := abs_of_mem_square hp
    obtain ⟨ha', hb'⟩ := abs_of_mem_square hq
    rw [abs_le] at ha ha'
    have e1 := Real.injOn_sin (show (p.1 - p.2) / 4 ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
      (show (q.1 - q.2) / 4 ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
      (congrFun (congrArg WithLp.ofLp h) 0)
    have e2 := sin_mul_cos_injOn hb hb' (congrFun (congrArg WithLp.ofLp h) 1)
    exact Prod.ext (by linarith) (by linarith)
  · intro p hp
    obtain ⟨ha, hb⟩ := abs_of_mem_square hp
    rw [abs_le] at ha hb
    have A : 0 < Real.cos ((p.1 - p.2) / 4) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have B : 0 < Real.cos (2 * ((p.1 + p.2) / 4)) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    rw [Real.cos_two_mul'] at B
    simp only [planeDet, (fderiv_chart p _).1, (fderiv_chart p _).2]
    nlinarith [mul_pos A B]
  · exact contDiff_height.continuous.comp (by fun_prop)
  · exact contDiff_height.continuous.comp (by fun_prop)
  · exact height_eq_zero (by rw [neg_div, Real.cos_neg]; exact (abs_of_pos C_pos).le)
  · exact height_eq_zero (abs_of_pos C_pos).le
  · exact height_eq_zero (by rw [neg_div, Real.cos_neg, abs_neg]; exact (abs_of_pos C_pos).le)
  · exact height_eq_zero (by rw [abs_neg]; exact (abs_of_pos C_pos).le)
  · exact height_pos (cos_quarter_gt hs)
  · exact height_neg (neg_lt_neg (cos_quarter_gt hs))
  · rw [carrier_link]
    ext p
    constructor
    · rintro ⟨⟨t, rfl⟩, q, hq, h⟩
      rcases curve_over_chart hq h.symm with ⟨s, hs, e, -⟩ | ⟨s, hs, e, -⟩
      · exact Or.inl ⟨s, hs, e.symm⟩
      · exact Or.inr ⟨s, hs, e.symm⟩
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · refine ⟨⟨s / 4, ?_⟩, (s, 0), ⟨hs, by norm_num⟩, ?_⟩
        · simp [curve, point, lift, chart, over]
        · ext i; fin_cases i <;> simp [vertProj, lift]
      · refine ⟨⟨s / 4 + Real.pi, ?_⟩, (0, s), ⟨by norm_num, hs⟩, ?_⟩
        · simp [curve, point, lift, chart, under, Real.sin_add_pi, Real.cos_add_pi, neg_div]
        · ext i; fin_cases i <;> simp [vertProj, lift]

/-- The sign of a lobe. -/
def sign (j : Fin 2) : ℝ := if j = 0 then 1 else -1

theorem sign_sq (j : Fin 2) : sign j * sign j = 1 := by
  unfold sign; split <;> norm_num

/-- The half width `√(1 - q²)` of the disc at the height `q`. -/
def width (z : Metric.closedBall (0 : ℂ) 1) : ℝ := Real.sqrt (1 - (z : ℂ).im ^ 2)

/-- The distance of a point of a lobe from the vertical axis. -/
def dist' (z : Metric.closedBall (0 : ℂ) 1) : ℝ :=
  c + C ^ 2 * width z / (2 * (Real.sqrt (1 - (C * (z : ℂ).im) ^ 2) + c)) * (width z + (z : ℂ).re)

/-- The disc under a lobe. -/
def disc (j : Fin 2) (z : Metric.closedBall (0 : ℂ) 1) : EuclideanSpace ℝ (Fin 3) :=
  !₂[sign j * dist' z, dist' z * (C * (z : ℂ).im), ‖(z : ℂ)‖ ^ 2 - 1]

theorem ball_facts (z : Metric.closedBall (0 : ℂ) 1) :
    (z : ℂ).im ^ 2 ≤ 1 ∧ 0 ≤ width z + (z : ℂ).re ∧ (z : ℂ).re ≤ width z ∧
      (‖(z : ℂ)‖ = 1 ↔ (z : ℂ).re ^ 2 = width z ^ 2) := by
  have h1 := mem_closedBall_zero_iff.1 z.2
  have h2 : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = ‖(z : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h3 : ‖(z : ℂ)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (z : ℂ)]
  have hi : (z : ℂ).im ^ 2 ≤ 1 := by nlinarith
  have hw : width z ^ 2 = 1 - (z : ℂ).im ^ 2 := Real.sq_sqrt (by linarith)
  have habs := abs_le_of_sq_le_sq (show (z : ℂ).re ^ 2 ≤ width z ^ 2 by linarith)
    (Real.sqrt_nonneg _)
  rw [abs_le] at habs
  refine ⟨hi, by linarith [habs.1], habs.2, ?_⟩
  rw [hw, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← h2]
  constructor <;> intro h <;> linarith

theorem denom_pos (q : ℝ) : 0 < 2 * (Real.sqrt (1 - (C * q) ^ 2) + c) := by
  linarith [c_pos, Real.sqrt_nonneg (1 - (C * q) ^ 2)]

theorem c_le_dist' (z : Metric.closedBall (0 : ℂ) 1) : c ≤ dist' z :=
  le_add_of_nonneg_right (mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg C) (Real.sqrt_nonneg _))
    (denom_pos _).le) (ball_facts z).2.1)

/-- A lobe point at minimal distance is on the chord. -/
theorem norm_eq_one_of_dist'_eq {z : Metric.closedBall (0 : ℂ) 1} (h : dist' z = c) :
    ‖(z : ℂ)‖ = 1 := by
  obtain ⟨-, h1, h2, h3⟩ := ball_facts z
  rw [h3]
  rcases mul_eq_zero.1 (add_left_cancel (h.trans (add_zero c).symm)) with h4 | h4
  · have hw : width z = 0 := by
      rcases div_eq_zero_iff.1 h4 with h5 | h5
      · exact (mul_eq_zero.1 h5).resolve_left (pow_ne_zero 2 C_pos.ne')
      · exact absurd h5 (denom_pos _).ne'
    rw [hw] at h1 h2 ⊢
    nlinarith
  · rw [show (z : ℂ).re = -width z by linarith, neg_sq]

/-- On the right end of a horizontal chord the distance is `√(1 - C² q²)`. -/
theorem dist'_of_re_eq {z : Metric.closedBall (0 : ℂ) 1} (h : (z : ℂ).re = width z) :
    dist' z = Real.sqrt (1 - (C * (z : ℂ).im) ^ 2) := by
  have hi := (ball_facts z).1
  have hw : width z ^ 2 = 1 - (z : ℂ).im ^ 2 := Real.sq_sqrt (by linarith)
  have hR : Real.sqrt (1 - (C * (z : ℂ).im) ^ 2) ^ 2 = 1 - (C * (z : ℂ).im) ^ 2 := by
    refine Real.sq_sqrt ?_
    nlinarith [c_sq_add_C_sq, sq_nonneg C, sq_nonneg c]
  have hd := denom_pos (z : ℂ).im
  rw [dist', h]
  set R := Real.sqrt (1 - (C * (z : ℂ).im) ^ 2) with hRdef
  have key : C ^ 2 * width z * (width z + width z) = (R - c) * (2 * (R + c)) := by
    linear_combination (-2) * hR + 2 * C ^ 2 * hw + 2 * c_sq_add_C_sq
  rw [div_mul_eq_mul_div, key, mul_div_assoc, div_self hd.ne']
  ring

theorem continuous_disc (j : Fin 2) : Continuous (disc j) := by
  have hw : Continuous width := by unfold width; fun_prop
  have hd : Continuous dist' := by
    refine continuous_const.add (Continuous.mul (Continuous.div (continuous_const.mul hw)
      (by fun_prop) fun z => (denom_pos _).ne') (hw.add (by fun_prop)))
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_const.mul hd
  · exact hd.mul (by fun_prop)
  · exact ((continuous_norm.comp continuous_subtype_val).pow 2).sub continuous_const

theorem planar_injective (j : Fin 2) {z w : Metric.closedBall (0 : ℂ) 1}
    (h0 : sign j * dist' z = sign j * dist' w)
    (h1 : dist' z * (C * (z : ℂ).im) = dist' w * (C * (w : ℂ).im)) : z = w := by
  have hX : dist' z = dist' w := by
    have := congrArg (sign j * ·) h0
    simpa [← mul_assoc, sign_sq] using this
  have hpos : 0 < dist' w := c_pos.trans_le (c_le_dist' w)
  rw [hX] at h1
  have hq : (z : ℂ).im = (w : ℂ).im :=
    mul_left_cancel₀ C_pos.ne' (mul_left_cancel₀ hpos.ne' h1)
  obtain ⟨-, a1, a2, -⟩ := ball_facts z
  obtain ⟨-, b1, b2, -⟩ := ball_facts w
  have hw : width z = width w := by rw [width, width, hq]
  refine Subtype.ext (Complex.ext ?_ hq)
  by_cases h0 : width w = 0
  · rw [hw, h0] at a1 a2; rw [h0] at b1 b2; linarith
  · rw [dist', dist', hw, hq] at hX
    have := mul_left_cancel₀ (div_ne_zero (mul_ne_zero (pow_ne_zero 2 C_pos.ne') h0)
      (denom_pos _).ne') (add_left_cancel hX)
    linarith

theorem injective_disc (j : Fin 2) : Function.Injective (disc j) := fun _ _ h =>
  planar_injective j (congrFun (congrArg WithLp.ofLp h) 0) (congrFun (congrArg WithLp.ofLp h) 1)

theorem isEmbedding_disc (j : Fin 2) : Topology.IsEmbedding (disc j) :=
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  ((continuous_disc j).isClosedEmbedding (injective_disc j)).isEmbedding

/-- The plane map under a disc. -/
def planar (j : Fin 2) (z : Metric.closedBall (0 : ℂ) 1) : ℂ :=
  ⟨sign j * dist' z, dist' z * (C * (z : ℂ).im)⟩

/-- An embedding of the closed unit disc in the plane extends to a homeomorphism of the plane. -/
theorem exists_homeomorph_extend {g : ℂ → ℂ} (hc : ContinuousOn g (Metric.closedBall 0 1))
    (hinj : InjOn g (Metric.closedBall 0 1)) :
    ∃ Φ : ℂ ≃ₜ ℂ, EqOn Φ g (Metric.closedBall 0 1) := by
  have hJ : ∀ f : ℂ → ℂ, ContinuousOn f (Metric.closedBall 0 1) →
      InjOn f (Metric.closedBall 0 1) → Jordan.IsJordanCurve (f '' Metric.sphere 0 1) := by
    intro f hf hfi
    refine ⟨fun ζ : Circle => f ζ, hf.comp_continuous continuous_subtype_val fun ζ =>
      mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le, fun ζ ζ' h => Circle.coe_injective
      (hfi (mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le)
        (mem_closedBall_zero_iff.2 (Circle.norm_coe ζ').le) h), ?_⟩
    rw [← Jordan.range_coe_circle, ← range_comp]
    rfl
  have hS : Jordan.IsJordanCurve (Metric.sphere (0 : ℂ) 1) := by
    simpa using hJ id continuousOn_id (injOn_id _)
  obtain ⟨G, hG⟩ := Jordan.exists_homeomorph_plane hS (hJ g hc hinj)
    (hc.mono Metric.sphere_subset_closedBall) (hinj.mono Metric.sphere_subset_closedBall) rfl
  have himg : G '' Metric.closedBall 0 1 = g '' Metric.closedBall 0 1 := by
    rw [Jordan.image_closedBall_eq_closure G.continuous.continuousOn,
      Jordan.image_closedBall_eq_closure hc,
      ← Jordan.inside_image_sphere G.continuous.continuousOn G.injective.injOn,
      ← Jordan.inside_image_sphere hc hinj, hG.image_eq]
  classical
  set k : ℂ → ℂ := fun z => if z ∈ Metric.closedBall (0 : ℂ) 1 then g z else G z with hkdef
  have hk : Continuous k := by
    refine continuous_if (fun z hz => ?_) ?_ G.continuous.continuousOn
    · have : z ∈ Metric.sphere (0 : ℂ) 1 := by
        have h := Metric.frontier_closedBall_subset_sphere hz
        exact h
      exact (hG this).symm
    · exact hc.mono (closure_minimal Subset.rfl Metric.isClosed_closedBall)
  have hout : ∀ z, z ∉ Metric.closedBall (0 : ℂ) 1 → G z ∉ g '' Metric.closedBall 0 1 := by
    intro z hz hm
    rw [← himg] at hm
    exact hz (G.injective.mem_set_image.1 hm)
  have hb : Function.Bijective k := by
    constructor
    · intro x y h
      by_cases hx : x ∈ Metric.closedBall (0 : ℂ) 1 <;>
        by_cases hy : y ∈ Metric.closedBall (0 : ℂ) 1 <;>
          simp only [hkdef, hx, hy, if_true, if_false] at h
      · exact hinj hx hy h
      · exact absurd (h ▸ mem_image_of_mem g hx) (hout y hy)
      · exact absurd (h ▸ mem_image_of_mem g hy) (hout x hx)
      · exact G.injective h
    · intro w
      by_cases hw : w ∈ g '' Metric.closedBall 0 1
      · obtain ⟨z, hz, rfl⟩ := hw
        exact ⟨z, by simp only [hkdef, hz, if_true]⟩
      · refine ⟨G.symm w, ?_⟩
        have : G.symm w ∉ Metric.closedBall (0 : ℂ) 1 := fun h => hw (by
          rw [← himg]
          exact ⟨_, h, G.apply_symm_apply w⟩)
        simp only [hkdef, this, if_false, G.apply_symm_apply]
  obtain ⟨Φ, hΦ⟩ := Jordan.exists_homeomorph_of_bijective hk hb
  exact ⟨Φ, fun z hz => by rw [hΦ, hkdef]; simp only [hz, if_true]⟩

/-- The discs are tame: each is the flat disc of an open embedding of `ℂ × ℝ`. -/
theorem exists_thickening_disc (j : Fin 2) :
    ∃ e : ℂ × ℝ → EuclideanSpace ℝ (Fin 3),
      Topology.IsOpenEmbedding e ∧ ∀ z : Metric.closedBall (0 : ℂ) 1, e ((z : ℂ), 0) = disc j z := by
  classical
  set g : ℂ → ℂ := fun z =>
    if hz : z ∈ Metric.closedBall (0 : ℂ) 1 then planar j ⟨z, hz⟩ else 0 with hgdef
  have hgz : ∀ z : Metric.closedBall (0 : ℂ) 1, g z = planar j z := fun z => by
    simp only [hgdef, dif_pos z.2]
  have hcp : Continuous (planar j) := by
    have h := continuous_disc j
    have h0 : Continuous fun z => disc j z 0 :=
      (continuous_apply (0 : Fin 3)).comp ((PiLp.continuous_ofLp 2 _).comp h)
    have h1 : Continuous fun z => disc j z 1 :=
      (continuous_apply (1 : Fin 3)).comp ((PiLp.continuous_ofLp 2 _).comp h)
    have h' : Continuous fun z => ((disc j z 0 : ℝ) : ℂ) + (disc j z 1 : ℝ) * Complex.I :=
      (Complex.continuous_ofReal.comp h0).add ((Complex.continuous_ofReal.comp h1).mul continuous_const)
    exact h'.congr fun z => Complex.ext (by simp [planar, disc]) (by simp [planar, disc])
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_extend (g := g)
    (continuousOn_iff_continuous_domRestrict.2 (hcp.congr fun z => (hgz z).symm))
    fun x hx y hy h => by
      rw [show g x = planar j ⟨x, hx⟩ from hgz ⟨x, hx⟩,
        show g y = planar j ⟨y, hy⟩ from hgz ⟨y, hy⟩] at h
      have h0 := congrArg Complex.re h
      have h1 := congrArg Complex.im h
      exact congrArg Subtype.val (planar_injective j h0 h1)
  let T : ℂ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun w => !₂[(Φ w.1).re, (Φ w.1).im, ‖w.1‖ ^ 2 - 1 + w.2]
      invFun := fun p => (Φ.symm ⟨p 0, p 1⟩, p 2 + 1 - ‖Φ.symm ⟨p 0, p 1⟩‖ ^ 2)
      left_inv := fun w => by
        refine Prod.ext ?_ ?_ <;> simp
        ring
      right_inv := fun p => by ext i; fin_cases i <;> simp
      continuous_toFun := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
        fin_cases i <;> simp <;> fun_prop
      continuous_invFun := by
        have h : Continuous fun p : EuclideanSpace ℝ (Fin 3) =>
            Φ.symm ((p 0 : ℝ) + (p 1 : ℝ) * Complex.I) := by fun_prop
        have h' : Continuous fun p : EuclideanSpace ℝ (Fin 3) => Φ.symm ⟨p 0, p 1⟩ :=
          h.congr fun p => congrArg Φ.symm (Complex.ext (by simp) (by simp))
        exact h'.prodMk (by fun_prop) }
  refine ⟨T, T.isOpenEmbedding, fun z => ?_⟩
  have hz : Φ z = planar j z := (hΦ z.2).trans (hgz z)
  ext i
  fin_cases i <;> simp [T, disc, hz, planar]

theorem pairwise_disjoint_disc :
    Pairwise fun j k => Disjoint (range (disc j)) (range (disc k)) := by
  intro j k hjk
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨z, rfl⟩ ⟨w, h⟩
  have h0 : sign k * dist' w = sign j * dist' z := congrFun (congrArg WithLp.ofLp h) 0
  have := c_pos.trans_le (c_le_dist' z)
  have := c_pos.trans_le (c_le_dist' w)
  fin_cases j <;> fin_cases k <;> simp_all [sign] <;> linarith

theorem exists_cos_sin {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ t : ℝ, Real.cos t = x ∧ Real.sin t = y := by
  have hn : ‖(⟨x, y⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, h, Real.sqrt_one]
  have h0 : (⟨x, y⟩ : ℂ) ≠ 0 := fun h0 => by simp [h0] at hn
  exact ⟨Complex.arg ⟨x, y⟩, by rw [Complex.cos_arg h0, hn, div_one],
    by rw [Complex.sin_arg, hn, div_one]⟩

/-- The two corner segments are the two chords. -/
theorem chart_cornerSegments :
    chart '' cornerSegments = {q | |q 0| = c ∧ |q 1| ≤ c * C} := by
  have hpi := Real.pi_gt_three
  have hcC : c * C = Real.sin (1 / 2) / 2 := by
    rw [show (1 / 2 : ℝ) = 2 * (1 / 4) by norm_num, Real.sin_two_mul, c, C]; ring
  ext q
  constructor
  · rintro ⟨_, ⟨s, u, hs, ⟨h0, h1⟩, rfl⟩, rfl⟩
    have ha : ((1 - u) * s - -(u * s)) / 4 = s / 4 := by ring
    refine ⟨?_, ?_⟩
    · have hc' : |Real.sin (1 / 4)| = c := abs_of_pos c_pos
      have he : chart ((1 - u) * s, -(u * s)) 0 = Real.sin (s / 4) := by
        rw [← ha]; rfl
      rcases hs with rfl | rfl
      · rw [he, hc']
      · rw [he, neg_div, Real.sin_neg, abs_neg, hc']
    · have hb : |2 * (((1 - u) * s + -(u * s)) / 4)| ≤ 1 / 2 := by
        rcases hs with rfl | rfl <;> exact abs_le.2 ⟨by linarith, by linarith⟩
      rw [abs_le] at hb
      rw [hcC]
      simp only [chart]
      change |Real.sin _ * Real.cos _| ≤ _
      have key : ∀ x, Real.sin x * Real.cos x = Real.sin (2 * x) / 2 := fun x => by
        rw [Real.sin_two_mul]; ring
      rw [key, abs_le]
      constructor
      · have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := -(1 / 2)) (by linarith) (by linarith)
          hb.1
        rw [Real.sin_neg] at this
        linarith
      · have := Real.sin_le_sin_of_le_of_le_pi_div_two (y := 1 / 2) (by linarith) (by linarith)
          hb.2
        linarith
  · rintro ⟨h0, h1⟩
    rw [hcC, abs_le] at h1
    set b := Real.arcsin (2 * q 1) / 2 with hbdef
    have hb1 : Real.arcsin (Real.sin (1 / 2)) = 1 / 2 :=
      Real.arcsin_sin (by linarith) (by linarith)
    have hb : b ∈ Icc (-(1 / 4) : ℝ) (1 / 4) := by
      have l := Real.monotone_arcsin (show -Real.sin (1 / 2) ≤ 2 * q 1 by linarith)
      have r := Real.monotone_arcsin (show 2 * q 1 ≤ Real.sin (1 / 2) by linarith)
      rw [Real.arcsin_neg, hb1] at l
      rw [hb1] at r
      constructor <;> linarith
    have hs : Real.sin b * Real.cos b = q 1 := by
      have := Real.sin_arcsin (x := 2 * q 1) (by linarith [Real.sin_le_one (1 / 2 : ℝ)])
        (by linarith [Real.sin_le_one (1 / 2 : ℝ)])
      rw [show Real.arcsin (2 * q 1) = 2 * b by ring, Real.sin_two_mul] at this
      linarith
    rcases (abs_eq c_pos.le).1 h0 with h | h
    · refine ⟨_, ⟨1, (1 - 4 * b) / 2, Or.inl rfl, ⟨by linarith [hb.2], by linarith [hb.1]⟩, rfl⟩, ?_⟩
      ext i
      fin_cases i
      · simp [chart, h, c]
      · simp only [chart]
        change Real.sin _ * Real.cos _ = q 1
        rw [← hs]; ring_nf
    · refine ⟨_, ⟨-1, (1 + 4 * b) / 2, Or.inr rfl, ⟨by linarith [hb.1], by linarith [hb.2]⟩, rfl⟩,
        ?_⟩
      ext i
      fin_cases i
      · simp [chart, h, c, neg_div]
      · simp only [chart]
        change Real.sin _ * Real.cos _ = q 1
        rw [← hs]; ring_nf

theorem lift_vertProj {p : EuclideanSpace ℝ (Fin 3)} (h : p 2 = 0) :
    lift (vertProj p) 0 = p := by
  ext i; fin_cases i <;> simp [lift, vertProj, h]

/-- The all-`A` state surface: two discs and a twisted band. -/
def surface : Set (EuclideanSpace ℝ (Fin 3)) :=
  (⋃ j, range (disc j)) ∪ band chart over under

theorem disc_boundary_eq :
    (⋃ j, disc j '' {z | ‖(z : ℂ)‖ = 1}) =
      (fun q => lift q 0) '' ((range (Example.kinkPlane 0) \ chart '' square) ∪
        chart '' cornerSegments) := by
  ext p
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, z, hz, rfl⟩
    have hz2 : disc j z 2 = 0 := by
      change ‖(z : ℂ)‖ ^ 2 - 1 = 0
      rw [show ‖(z : ℂ)‖ = 1 from hz]; norm_num
    refine ⟨vertProj (disc j z), ?_, lift_vertProj hz2⟩
    obtain ⟨hi, -, -, h3⟩ := ball_facts z
    have hY : |C * (z : ℂ).im| ≤ C := by
      rw [abs_mul, abs_of_pos C_pos]
      exact mul_le_of_le_one_right C_pos.le (abs_le_one_iff_mul_self_le_one.2 (by linarith))
    have hx : |sign j| = 1 := by unfold sign; split <;> norm_num
    by_cases hX : dist' z = c
    · refine Or.inr (chart_cornerSegments.ge ⟨?_, ?_⟩)
      · change |sign j * dist' z| = c
        rw [abs_mul, hx, one_mul, hX, abs_of_pos c_pos]
      · change |dist' z * (C * (z : ℂ).im)| ≤ c * C
        rw [abs_mul, hX, abs_of_pos c_pos]
        exact mul_le_mul_of_nonneg_left hY c_pos.le
    · rcases eq_or_eq_neg_of_sq_eq_sq _ _ (h3.1 hz) with hp | hp
      · have hR := dist'_of_re_eq hp
        have hlt : c < dist' z := lt_of_le_of_ne (c_le_dist' z) (Ne.symm hX)
        have hsq : dist' z ^ 2 + (C * (z : ℂ).im) ^ 2 = 1 := by
          rw [hR, Real.sq_sqrt, sub_add_cancel]
          nlinarith [c_sq_add_C_sq, abs_le.1 hY]
        obtain ⟨t, htc, hts⟩ := exists_cos_sin (x := sign j * (C * (z : ℂ).im))
          (y := sign j * dist' z)
          (by linear_combination hsq + (dist' z ^ 2 + (C * (z : ℂ).im) ^ 2) * sign_sq j)
        have he : vertProj (disc j z) = Example.kinkPlane 0 t := by
          rw [← vertProj_curve]
          ext i
          fin_cases i <;> simp [vertProj, disc, curve, point, htc, hts]
          linear_combination -(dist' z * (C * (z : ℂ).im)) * sign_sq j
        refine Or.inl ⟨⟨t, he.symm⟩, ?_⟩
        rintro ⟨q, hq, h⟩
        rw [he, ← vertProj_curve] at h
        have habs : |Real.sin t| ≤ c := by
          rcases curve_over_chart hq h.symm with ⟨_, _, _, a⟩ | ⟨_, _, _, a⟩ <;> exact a
        rw [hts, abs_mul, hx, one_mul, abs_of_pos (c_pos.trans hlt)] at habs
        linarith
      · exact absurd (by rw [dist', hp]; ring) hX
  · rintro ⟨q, hq, rfl⟩
    rcases hq with ⟨⟨t, rfl⟩, hout⟩ | hq
    · have hs : c < |Real.sin t| := by
        by_contra hle
        exact hout (vertProj_curve t ▸ mem_chart_of_abs_sin_le (not_lt.1 hle))
      have hc : |Real.cos t| < C := by
        refine abs_lt_of_sq_lt_sq ?_ C_pos.le
        nlinarith [Real.sin_sq_add_cos_sq t, c_sq_add_C_sq, sq_abs (Real.sin t), c_pos]
      obtain ⟨j, hj⟩ : ∃ j : Fin 2, sign j * |Real.sin t| = Real.sin t := by
        rcases abs_choice (Real.sin t) with h | h
        · exact ⟨0, by simp [sign, h]⟩
        · exact ⟨1, by simp [sign, h]⟩
      set q := sign j * Real.cos t / C with hqdef
      have hCq : C * q = sign j * Real.cos t := by rw [hqdef]; field_simp [C_pos.ne']
      have hq1 : q ^ 2 ≤ 1 := by
        rw [hqdef, div_pow, mul_pow, sq (sign j), sign_sq, one_mul, div_le_one (pow_pos C_pos 2)]
        nlinarith [abs_lt.1 hc]
      have hmem : (⟨Real.sqrt (1 - q ^ 2), q⟩ : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, Complex.norm_def, Complex.normSq_mk, Real.sqrt_le_one,
          Real.mul_self_sqrt (by linarith)]
        linarith
      have hn : ‖(⟨Real.sqrt (1 - q ^ 2), q⟩ : ℂ)‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_mk, Real.mul_self_sqrt (by linarith), Real.sqrt_eq_one]
        ring
      refine mem_iUnion.2 ⟨j, ⟨_, hmem⟩, hn, ?_⟩
      have hR : dist' ⟨_, hmem⟩ = |Real.sin t| := by
        rw [dist'_of_re_eq rfl]
        change Real.sqrt (1 - (C * q) ^ 2) = _
        rw [hCq, mul_pow, sq (sign j), sign_sq, one_mul, ← Real.sin_sq, Real.sqrt_sq_eq_abs]
      ext i
      fin_cases i <;> simp [disc, lift, kinkCurve, Example.kinkPlane_apply, hR, hn, hCq, hj]
      · linear_combination Real.cos t * hj
    · obtain ⟨h0, h1⟩ := chart_cornerSegments.le hq
      obtain ⟨j, hj⟩ : ∃ j : Fin 2, sign j * c = q 0 := by
        rcases (abs_eq c_pos.le).1 h0 with h | h
        · exact ⟨0, by simp [sign, h]⟩
        · exact ⟨1, by simp [sign, h]⟩
      set v := q 1 / (c * C) with hvdef
      have hv : v ^ 2 ≤ 1 := by
        rw [sq_le_one_iff_abs_le_one, hvdef, abs_div, abs_of_pos (mul_pos c_pos C_pos),
          div_le_one (mul_pos c_pos C_pos)]
        exact h1
      have hmem : (⟨-Real.sqrt (1 - v ^ 2), v⟩ : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, Complex.norm_def, Complex.normSq_mk, Real.sqrt_le_one,
          neg_mul_neg, Real.mul_self_sqrt (by linarith)]
        linarith
      have hn : ‖(⟨-Real.sqrt (1 - v ^ 2), v⟩ : ℂ)‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_mk, neg_mul_neg, Real.mul_self_sqrt (by linarith),
          Real.sqrt_eq_one]
        ring
      refine mem_iUnion.2 ⟨j, ⟨_, hmem⟩, hn, ?_⟩
      have hR : dist' ⟨_, hmem⟩ = c := by simp [dist', width]
      ext i
      fin_cases i <;> simp [disc, lift, hR, hn, hj]
      rw [hvdef]; field_simp [c_pos.ne', C_pos.ne']

theorem crossings_kinkPlane : ∀ x ∈ Example.kinkPlane.crossings, x = chart (0, 0) := by
  rintro x ⟨i, j, s, t, hs, ht, hne⟩
  obtain ⟨h0, -, -, -⟩ := kinkCurve_double_point (hs.trans ht.symm)
    fun hk => hne ⟨Subsingleton.elim i j, hk⟩
  rw [← hs, Example.kinkPlane_apply, (kinkCurve_eq_zero_iff s).2 h0]
  ext k
  fin_cases k <;> simp [chart]

theorem zero_mem_crossings : chart (0, 0) ∈ Example.kinkPlane.crossings := by
  refine ⟨0, 0, 0, Real.pi, ?_, ?_, Example.not_sameParam_zero_pi 0 0⟩ <;>
    · ext k; fin_cases k <;> simp [chart, Example.kinkPlane_apply, kinkCurve]

/-- The two discs with the twisted band form an all-`A` state surface. -/
theorem isAllAStateSurface : Example.kinkPlane.IsAllAStateSurface link surface := by
  refine ⟨isProjectionOf, fun _ => chart, fun _ => over, fun _ => under,
    fun x => crossings_kinkPlane x x.2 ▸ isCrossingBox,
    fun x y h => absurd (Subtype.ext ((crossings_kinkPlane x x.2).trans
      (crossings_kinkPlane y y.2).symm)) h, ?_, 2, disc, isEmbedding_disc,
    exists_thickening_disc, pairwise_disjoint_disc, ?_, ?_, ?_, ?_⟩
  · rw [carrier_link]
    rintro _ ⟨t, rfl⟩ hout
    refine height_eq_zero ?_
    have hs : c < |Real.sin t| := by
      by_contra hle
      exact hout ⟨_, zero_mem_crossings⟩ (mem_chart_of_abs_sin_le (not_lt.1 hle))
    refine abs_le_of_sq_le_sq ?_ C_pos.le
    nlinarith [Real.sin_sq_add_cos_sq t, c_sq_add_C_sq, sq_abs (Real.sin t), c_pos]
  · intro j z
    have h1 := mem_closedBall_zero_iff.1 z.2
    change ‖(z : ℂ)‖ ^ 2 - 1 ≤ 0 ∧ (‖(z : ℂ)‖ ^ 2 - 1 = 0 ↔ _)
    refine ⟨by nlinarith [norm_nonneg (z : ℂ)], fun h => ?_, fun h => by rw [h]; norm_num⟩
    nlinarith [norm_nonneg (z : ℂ)]
  · have hne : Nonempty Example.kinkPlane.crossings := ⟨⟨_, zero_mem_crossings⟩⟩
    rw [disc_boundary_eq, iUnion_const, iUnion_const, ← (iUnion_const (ι := Fin 1)
      (range (Example.kinkPlane 0)))]
    simp only [Subsingleton.elim _ (0 : Fin 1)]
  · intro j x
    rintro _ ⟨⟨z, rfl⟩, s, ⟨s1, s2⟩, u, -, h⟩
    have h0 : sign j * dist' z = Real.sin (((1 - u) * s - -(u * s)) / 4) :=
      congrFun (congrArg WithLp.ofLp h) 0
    rw [show ((1 - u) * s - -(u * s)) / 4 = s / 4 by ring] at h0
    have hle : |sign j * dist' z| ≤ c := by
      rw [h0]; exact abs_sin_le (abs_le.2 ⟨by linarith, by linarith⟩)
    have hx : |sign j| = 1 := by unfold sign; split <;> norm_num
    have hpos := c_pos.trans_le (c_le_dist' z)
    rw [abs_mul, hx, one_mul, abs_of_pos hpos] at hle
    have hX := le_antisymm hle (c_le_dist' z)
    have hn := norm_eq_one_of_dist'_eq hX
    refine ⟨vertProj (disc j z), chart_cornerSegments.ge ⟨?_, ?_⟩, lift_vertProj ?_⟩
    · change |sign j * dist' z| = c
      rw [abs_mul, hx, one_mul, hX, abs_of_pos c_pos]
    · change |dist' z * (C * (z : ℂ).im)| ≤ c * C
      rw [abs_mul, hX, abs_of_pos c_pos, abs_mul, abs_of_pos C_pos]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right C_pos.le
        (abs_le_one_iff_mul_self_le_one.2 (by linarith [(ball_facts z).1]))) c_pos.le
    · change ‖(z : ℂ)‖ ^ 2 - 1 = 0
      rw [hn]; norm_num
  · have hne : Nonempty Example.kinkPlane.crossings := ⟨⟨_, zero_mem_crossings⟩⟩
    rw [iUnion_const]
    rfl

end Diagram.StateKink
