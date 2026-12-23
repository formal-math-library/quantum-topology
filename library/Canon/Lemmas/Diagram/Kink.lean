/-
Kinks: a small loop inserted into a component of a link in Euclidean 3-space.
-/
import Canon.Diagram.PlaneMoves
import Canon.Lemmas.Diagram.BlackboardLift
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Reidemeister.Smooth.DividedDifference
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Kinks

A kink is a small loop inserted into a component of a link in `ℝ³`, at a parameter `l` where the
velocity is not vertical.  Seen from above, the component runs towards the point of parameter `l`,
turns back through a small loop on one side and goes on; the two branches of the loop pass at
different heights.  The kinked curve is given by a closed formula, `Diagram.kinkedCurve`, in the
chart `(x, y) ↦ π (γ (l + x)) + y N` of the vertical projection, where `N` is the quarter turn of
the horizontal velocity at `l`: the point of offset `x = t - l` is moved to the chart point
`(x - 3 sin x · B, ε h · B)` and lifted by `μ sin x · B`, where `B` is a bump supported in the
offsets smaller than `2ε`.  The sign of `h` is the turning sense of the loop and the sign of `μ`
decides which branch passes over.  All formulas are smooth and `2π`-periodic in the parameter and
smooth in the position and the size of the kink, so kinks can be moved along a link, resized and
carried through isotopies.

## Main definitions and results

* `Diagram.kinkBump`, `Diagram.kinkBell`: the bump of a kink, on the line and on the circle.
* `Diagram.graft`: a curve in `ℝ³` with a profile grafted on in the chart at a parameter.
* `Diagram.eq_of_vertProj_graft_eq`, `Diagram.eq_of_graft_eq`: the chart is injective where the
  horizontal velocity makes an acute angle with its value at the place of the graft.
* `Diagram.kinkedCurve`: the curve with a kink inserted.
* `Diagram.exists_kink_link`: the kinked curve, with the other components, is a link as soon as
  the kink is small against a chart of the link at its place; it has no vertical velocity if the
  link has none.
* `Diagram.exists_kink_family`: kinks of small size can be inserted into a smooth family of links
  without vertical velocities, at a smoothly moving place and with a smoothly changing size, and
  give a smooth family of links without vertical velocities.
* `Diagram.exists_kinkShift_eq_zero`, `Diagram.eq_neg_of_kinkShift_eq`: in the chart a kink has
  exactly one double point, passed at the offsets `-x₀` and `x₀`.
* `Diagram.PlaneDiagram.IsKinkedAt`: a diagram is another diagram with a kink inserted on a
  parameter window.
* `Diagram.exists_kink_diagram`: the diagram of a kinked link is the diagram of the link with a
  kink inserted, of the turning sense and with the overcrossing prescribed by the signs of the
  two shape parameters.
* `Diagram.IsKinkSize`: the sizes admissible for a kink at a parameter of a link whose point is
  not a crossing of the projection; every smaller size is admissible as well.
* `Diagram.PlaneDiagram.Curled`: a knot diagram is another knot diagram with a standard kink of a
  given type (turning sense, first passage over or under) inserted somewhere, in some admissible
  size.
* `Diagram.exists_isKinkedAt`, `Diagram.PlaneDiagram.exists_curled_isKinkedAt`,
  `Diagram.PlaneDiagram.exists_curled`: at a parameter whose point is not a crossing all small
  sizes are admissible, and the kinked diagram is the diagram with a kink inserted on a window
  and in a disc as small as one likes.
* `Diagram.PlaneDiagram.IsProjectionOf.apply_kinked`, `Diagram.exists_isKinkedAt_pair`,
  `Diagram.PlaneDiagram.exists_curled_isKinkedAt_pair`: the kinked diagram is given on the window
  by a formula in the old curve near the place of the kink, so two diagrams that agree near this
  place get kinks that agree on the window.
-/

open scoped ContDiff Topology Manifold
open Set Filter

namespace Diagram

/-! ### The bump of a kink -/

/-- The bump function of a kink: `q ↦ exp (-1 / (1 - q))` for `q < 1`, and `0` for `q ≥ 1`. -/
noncomputable def kinkBump (q : ℝ) : ℝ := expNegInvGlue (1 - q)

/-- The bump of a kink is smooth. -/
theorem contDiff_kinkBump : ContDiff ℝ ∞ kinkBump :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)

/-- The bump of a kink vanishes on `[1, ∞)`. -/
theorem kinkBump_of_one_le {q : ℝ} (h : 1 ≤ q) : kinkBump q = 0 :=
  expNegInvGlue.zero_of_nonpos (by linarith)

/-- The bump of a kink is positive on `(-∞, 1)`. -/
theorem kinkBump_pos {q : ℝ} (h : q < 1) : 0 < kinkBump q :=
  expNegInvGlue.pos_of_pos (by linarith)

/-- The bump of a kink is nowhere negative. -/
theorem kinkBump_nonneg (q : ℝ) : 0 ≤ kinkBump q := expNegInvGlue.nonneg _

/-- The formula for the bump of a kink on `(-∞, 1)`. -/
theorem kinkBump_eq {q : ℝ} (h : q < 1) : kinkBump q = Real.exp (-(1 - q)⁻¹) := by
  unfold kinkBump expNegInvGlue
  rw [if_neg (by linarith)]

/-- The bump of a kink is at most `1`. -/
theorem kinkBump_le_one (q : ℝ) : kinkBump q ≤ 1 := by
  rcases lt_or_ge q 1 with h | h
  · rw [kinkBump_eq h]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (by linarith)))
  · rw [kinkBump_of_one_le h]
    exact zero_le_one

/-- The bump of a kink is strictly decreasing where it is positive. -/
theorem kinkBump_lt {q q' : ℝ} (h : q < q') (h' : q < 1) : kinkBump q' < kinkBump q := by
  rcases lt_or_ge q' 1 with h1 | h1
  · rw [kinkBump_eq h', kinkBump_eq h1]
    apply Real.exp_lt_exp.2
    rw [neg_lt_neg_iff]
    exact inv_strictAntiOn (by show (0:ℝ) < 1 - q'; linarith) (by show (0:ℝ) < 1 - q; linarith)
      (by linarith)
  · rw [kinkBump_of_one_le h1]
    exact kinkBump_pos h'

/-- The value of the bump of a kink at `0`. -/
theorem kinkBump_zero : kinkBump 0 = Real.exp (-1) := by
  rw [kinkBump_eq one_pos]
  norm_num

/-- Three times the bump of a kink at `0` exceeds `1`: the profile of a kink turns back. -/
theorem one_lt_three_mul_kinkBump_zero : 1 < 3 * kinkBump 0 := by
  rw [kinkBump_zero, Real.exp_neg]
  have h1 := Real.exp_one_lt_d9
  have h2 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  rw [← div_eq_mul_inv, lt_div_iff₀ h2]
  linarith

/-- The derivative of the bump of a kink on `(-∞, 1)`. -/
theorem hasDerivAt_kinkBump {q : ℝ} (h : q < 1) :
    HasDerivAt kinkBump (-(kinkBump q / (1 - q) ^ 2)) q := by
  have h1 : HasDerivAt (fun q : ℝ => Real.exp (-(1 - q)⁻¹)) (-(kinkBump q / (1 - q) ^ 2)) q := by
    have h2 : HasDerivAt (fun q : ℝ => 1 - q) (-1) q := by
      simpa using (hasDerivAt_id q).const_sub 1
    have h3 := ((h2.inv (by linarith)).neg).exp
    have h4 : Real.exp (-(1 - q)⁻¹) * -(- -1 / (1 - q) ^ 2) = -(kinkBump q / (1 - q) ^ 2) := by
      rw [kinkBump_eq h]
      ring
    rw [← h4]
    exact h3
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds h] with q' hq'
  exact kinkBump_eq hq'

/-- The derivative of the bump of a kink is negative on `(-∞, 1)`. -/
theorem deriv_kinkBump_neg {q : ℝ} (h : q < 1) : deriv kinkBump q < 0 := by
  rw [(hasDerivAt_kinkBump h).deriv, neg_lt_zero]
  exact div_pos (kinkBump_pos h) (pow_pos (by linarith) 2)

/-- The derivative of the bump of a kink vanishes on `[1, ∞)`. -/
theorem deriv_kinkBump_of_one_le {q : ℝ} (h : 1 ≤ q) : deriv kinkBump q = 0 := by
  have hmin : IsLocalMin kinkBump q := by
    refine Filter.Eventually.of_forall fun q' => ?_
    rw [kinkBump_of_one_le h]
    exact kinkBump_nonneg q'
  exact hmin.deriv_eq_zero

/-! ### The bell: the bump as a function on the circle -/

/-- The bell of a kink of size `ε`: the bump of the kink as a function of the offset `x` of the
parameter from the position of the kink, `kinkBump ((2 - 2 cos x) / ε²)`, a smooth `2π`-periodic
even function which vanishes at the offsets between `2ε` and `π`. -/
noncomputable def kinkBell (ε x : ℝ) : ℝ := kinkBump ((2 - 2 * Real.cos x) / ε ^ 2)

/-- The bell of a kink depends smoothly on the size, as long as it is not zero, and on the
offset. -/
theorem contDiff_kinkBell_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e x : E → ℝ} (he : ContDiff ℝ ∞ e) (hx : ContDiff ℝ ∞ x) (h0 : ∀ p, e p ≠ 0) :
    ContDiff ℝ ∞ fun p => kinkBell (e p) (x p) :=
  contDiff_kinkBump.comp ((contDiff_const.sub (contDiff_const.mul (Real.contDiff_cos.comp hx))).div
    (he.pow 2) fun p => pow_ne_zero 2 (h0 p))

/-- The bell of a kink is an even function of the offset. -/
theorem kinkBell_neg (ε x : ℝ) : kinkBell ε (-x) = kinkBell ε x := by
  unfold kinkBell
  rw [Real.cos_neg]

/-- The bell of a kink has period `2π` in the offset. -/
theorem kinkBell_add_int_mul (ε x : ℝ) (m : ℤ) :
    kinkBell ε (x + m * (2 * Real.pi)) = kinkBell ε x := by
  unfold kinkBell
  rw [Real.cos_add_int_mul_two_pi]

/-- The bell of a kink is nowhere negative. -/
theorem kinkBell_nonneg (ε x : ℝ) : 0 ≤ kinkBell ε x := kinkBump_nonneg _

/-- The bell of a kink is at most `1`. -/
theorem kinkBell_le_one (ε x : ℝ) : kinkBell ε x ≤ 1 := kinkBump_le_one _

/-- The half-angle formula `2 - 2 cos x = 4 sin² (x / 2)`. -/
theorem two_sub_two_mul_cos (x : ℝ) : 2 - 2 * Real.cos x = 4 * Real.sin (x / 2) ^ 2 := by
  have h := Real.sin_sq_eq_half_sub (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  rw [h]
  ring

/-- The bump of a kink of size `ε` vanishes at the offsets between `2ε` and `π`. -/
theorem kinkBell_eq_zero {ε x : ℝ} (hε : 0 < ε) (h1 : 2 * ε ≤ |x|) (h2 : |x| ≤ Real.pi) :
    kinkBell ε x = 0 := by
  apply kinkBump_of_one_le
  rw [le_div_iff₀ (by positivity), two_sub_two_mul_cos, one_mul]
  have h3 : 2 / Real.pi * (|x| / 2) ≤ Real.sin (|x| / 2) :=
    Real.mul_le_sin (by positivity) (by linarith)
  have h4 : Real.sin (x / 2) ^ 2 = Real.sin (|x| / 2) ^ 2 := by
    rcases abs_cases x with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]
    · rw [h, neg_div, Real.sin_neg, neg_sq]
  rw [h4]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h5 : 2 * ε / Real.pi ≤ Real.sin (|x| / 2) := by
    refine le_trans ?_ h3
    rw [div_le_iff₀ hpi]
    have : 2 / Real.pi * (|x| / 2) * Real.pi = |x| := by field_simp
    rw [this]
    exact h1
  have h6 : ε / 2 ≤ 2 * ε / Real.pi := by
    rw [le_div_iff₀ hpi]
    nlinarith [Real.pi_le_four]
  have h7 : ε / 2 ≤ Real.sin (|x| / 2) := h6.trans h5
  nlinarith

/-- Every real number differs from an integer multiple of `2π` by at most `π`. -/
theorem exists_int_abs_sub_int_mul_le_pi (y : ℝ) : ∃ m : ℤ, |y - m * (2 * Real.pi)| ≤ Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨round (y / (2 * Real.pi)), ?_⟩
  have h := abs_sub_round (y / (2 * Real.pi))
  have h1 : y - round (y / (2 * Real.pi)) * (2 * Real.pi) =
      (y / (2 * Real.pi) - round (y / (2 * Real.pi))) * (2 * Real.pi) := by
    field_simp
  rw [h1, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
  nlinarith

/-- If the bump of a kink of size `ε` does not vanish at an offset between `-π` and `π`, the
offset is smaller than `2ε`. -/
theorem abs_lt_of_kinkBell_ne_zero {ε x : ℝ} (hε : 0 < ε) (h : kinkBell ε x ≠ 0)
    (h2 : |x| ≤ Real.pi) : |x| < 2 * ε := by
  by_contra h1
  exact h (kinkBell_eq_zero hε (not_lt.1 h1) h2)

/-- Two offsets between `-π` and `π` with the same nonzero value of the bump differ at most by
their sign. -/
theorem abs_eq_abs_of_kinkBell_eq {ε x x' : ℝ} (hε : ε ≠ 0)
    (h : kinkBell ε x = kinkBell ε x') (h0 : kinkBell ε x ≠ 0) (hx : |x| ≤ Real.pi)
    (hx' : |x'| ≤ Real.pi) : |x| = |x'| := by
  unfold kinkBell at h h0
  set q := (2 - 2 * Real.cos x) / ε ^ 2 with hq
  set q' := (2 - 2 * Real.cos x') / ε ^ 2 with hq'
  have h1 : q < 1 := by
    by_contra h1
    exact h0 (kinkBump_of_one_le (not_lt.1 h1))
  have h1' : q' < 1 := by
    by_contra h1'
    rw [kinkBump_of_one_le (not_lt.1 h1')] at h
    exact h0 h
  have h2 : q = q' := by
    rcases lt_trichotomy q q' with h3 | h3 | h3
    · exact absurd h (kinkBump_lt h3 h1).ne'
    · exact h3
    · exact absurd h (kinkBump_lt h3 h1').ne
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
  have h3 : Real.cos |x| = Real.cos |x'| := by
    rw [Real.cos_abs, Real.cos_abs]
    rw [hq, hq'] at h2
    have h4 := (div_left_inj' hε2).1 h2
    linarith
  exact Real.injOn_cos ⟨abs_nonneg x, hx⟩ ⟨abs_nonneg x', hx'⟩ h3

/-- The derivative of the bell of a kink in the offset. -/
theorem hasDerivAt_kinkBell (ε x : ℝ) :
    HasDerivAt (kinkBell ε)
      (deriv kinkBump ((2 - 2 * Real.cos x) / ε ^ 2) * (2 * Real.sin x / ε ^ 2)) x := by
  have h1 : HasDerivAt (fun x : ℝ => (2 - 2 * Real.cos x) / ε ^ 2) (2 * Real.sin x / ε ^ 2) x := by
    have h2 := (((Real.hasDerivAt_cos x).const_mul 2).const_sub 2).div_const (ε ^ 2)
    have h3 : -(2 * -Real.sin x) / ε ^ 2 = 2 * Real.sin x / ε ^ 2 := by ring
    rw [← h3]
    exact h2
  exact ((contDiff_kinkBump.differentiable (by simp)).differentiableAt.hasDerivAt).comp x h1

/-! ### Grafting a profile onto a space curve -/

/-- The inner product of the horizontal parts of two vectors of `ℝ³`. -/
def horizInner (v w : EuclideanSpace ℝ (Fin 3)) : ℝ := v 0 * w 0 + v 1 * w 1

/-- The curve `γ` with a profile grafted on at the parameter `l`: the point of parameter `t` is
moved along the curve by `a t`, sideways by `b t` times the quarter turn of the horizontal part of
the velocity of `γ` at `l`, and upwards by `z t`. -/
noncomputable def graft (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (l : ℝ) (a b z : ℝ → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  γ (t + a t) + b t • leftNormal (deriv γ l) + z t • EuclideanSpace.single 2 1

variable {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {l : ℝ} {a b z : ℝ → ℝ}

/-- The first coordinate of a grafted curve. -/
theorem graft_apply_zero (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (l : ℝ) (a b z : ℝ → ℝ) (t : ℝ) :
    graft γ l a b z t 0 = γ (t + a t) 0 - b t * deriv γ l 1 := by
  simp [graft]
  ring

/-- The second coordinate of a grafted curve. -/
theorem graft_apply_one (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (l : ℝ) (a b z : ℝ → ℝ) (t : ℝ) :
    graft γ l a b z t 1 = γ (t + a t) 1 + b t * deriv γ l 0 := by
  simp [graft]

/-- The height of a grafted curve. -/
theorem graft_apply_two (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (l : ℝ) (a b z : ℝ → ℝ) (t : ℝ) :
    graft γ l a b z t 2 = γ (t + a t) 2 + z t := by
  simp [graft]

/-- Where the profile vanishes the grafted curve is the curve itself. -/
theorem graft_of_eq_zero (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (l : ℝ) {a b z : ℝ → ℝ} {t : ℝ}
    (ha : a t = 0) (hb : b t = 0) (hz : z t = 0) : graft γ l a b z t = γ t := by
  simp [graft, ha, hb, hz]

/-- The sideways and the vertical displacement of a graft do not change the inner product of the
horizontal part with the horizontal velocity at the place of the graft. -/
theorem horizInner_graft (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (l : ℝ) (a b z : ℝ → ℝ) (t : ℝ) :
    horizInner (graft γ l a b z t) (deriv γ l) = horizInner (γ (t + a t)) (deriv γ l) := by
  unfold horizInner
  rw [graft_apply_zero, graft_apply_one]
  ring

/-- The coordinates of a differentiable curve in `ℝ³` are differentiable. -/
theorem hasDerivAt_coord {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {v : EuclideanSpace ℝ (Fin 3)} {x : ℝ}
    (h : HasDerivAt γ v x) (i : Fin 3) : HasDerivAt (fun x => γ x i) (v i) x :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt x h

/-- On an interval where the horizontal part of the velocity of a curve makes an acute angle with
a fixed vector, the inner product of the horizontal part of the curve with this vector is
strictly increasing. -/
theorem strictMonoOn_horizInner (hγ : Differentiable ℝ γ) {v : EuclideanSpace ℝ (Fin 3)}
    {s : Set ℝ} (hs : Convex ℝ s) (hpos : ∀ x ∈ s, 0 < horizInner (deriv γ x) v) :
    StrictMonoOn (fun x => horizInner (γ x) v) s := by
  have hd : ∀ x, HasDerivAt (fun x => horizInner (γ x) v) (horizInner (deriv γ x) v) x := by
    intro x
    have h0 := hasDerivAt_coord (hγ x).hasDerivAt 0
    have h1 := hasDerivAt_coord (hγ x).hasDerivAt 1
    exact (h0.mul_const (v 0)).add (h1.mul_const (v 1))
  refine strictMonoOn_of_deriv_pos hs (fun x _ => (hd x).continuousAt.continuousWithinAt)
    fun x hx => ?_
  rw [(hd x).deriv]
  exact hpos x (interior_subset hx)

/-- **The chart of a graft.**  Suppose that on a parameter interval `s` about `l` the horizontal
part of the velocity of `γ` makes an acute angle with its value at `l`.  If two points of the
grafted curve whose shifted parameters lie in `s` have the same vertical projection, then their
shifted parameters agree and so do their sideways displacements. -/
theorem eq_of_vertProj_graft_eq (hγ : Differentiable ℝ γ) {s : Set ℝ} (hs : Convex ℝ s)
    (hpos : ∀ x ∈ s, 0 < horizInner (deriv γ x) (deriv γ l))
    (hv : deriv γ l 0 ≠ 0 ∨ deriv γ l 1 ≠ 0) {t t' : ℝ} (ht : t + a t ∈ s) (ht' : t' + a t' ∈ s)
    (h : vertProj (graft γ l a b z t) = vertProj (graft γ l a b z t')) :
    t + a t = t' + a t' ∧ b t = b t' := by
  have e0 : graft γ l a b z t 0 = graft γ l a b z t' 0 := by
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
    simpa [vertProj] using this
  have e1 : graft γ l a b z t 1 = graft γ l a b z t' 1 := by
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h
    simpa [vertProj] using this
  have h1 : horizInner (γ (t + a t)) (deriv γ l) = horizInner (γ (t' + a t')) (deriv γ l) := by
    rw [← horizInner_graft γ l a b z t, ← horizInner_graft γ l a b z t']
    unfold horizInner
    rw [e0, e1]
  have h2 : t + a t = t' + a t' := (strictMonoOn_horizInner hγ hs hpos).injOn ht ht' h1
  refine ⟨h2, ?_⟩
  rw [graft_apply_zero, graft_apply_zero, h2] at e0
  rw [graft_apply_one, graft_apply_one, h2] at e1
  rcases hv with hv | hv
  · have : (b t - b t') * deriv γ l 0 = 0 := by linarith
    rcases mul_eq_zero.1 this with h3 | h3
    · linarith
    · exact absurd h3 hv
  · have : (b t - b t') * deriv γ l 1 = 0 := by linarith
    rcases mul_eq_zero.1 this with h3 | h3
    · linarith
    · exact absurd h3 hv

/-- In the chart of a graft, two equal points of the grafted curve have the same shifted
parameter, the same sideways displacement and the same vertical displacement. -/
theorem eq_of_graft_eq (hγ : Differentiable ℝ γ) {s : Set ℝ} (hs : Convex ℝ s)
    (hpos : ∀ x ∈ s, 0 < horizInner (deriv γ x) (deriv γ l))
    (hv : deriv γ l 0 ≠ 0 ∨ deriv γ l 1 ≠ 0) {t t' : ℝ} (ht : t + a t ∈ s) (ht' : t' + a t' ∈ s)
    (h : graft γ l a b z t = graft γ l a b z t') :
    t + a t = t' + a t' ∧ b t = b t' ∧ z t = z t' := by
  obtain ⟨h1, h2⟩ := eq_of_vertProj_graft_eq hγ hs hpos hv ht ht' (congrArg vertProj h)
  refine ⟨h1, h2, ?_⟩
  have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  simp only [graft_apply_two, h1] at e2
  linarith

/-- The velocity of a grafted curve. -/
theorem hasDerivAt_graft (hγ : Differentiable ℝ γ) (l : ℝ) {a' b' z' t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) (hz : HasDerivAt z z' t) :
    HasDerivAt (graft γ l a b z)
      ((1 + a') • deriv γ (t + a t) + b' • leftNormal (deriv γ l) +
        z' • EuclideanSpace.single 2 1) t := by
  have h1 : HasDerivAt (fun t => t + a t) (1 + a') t := (hasDerivAt_id t).add ha
  have h2 : HasDerivAt (fun t => γ (t + a t)) ((1 + a') • deriv γ (t + a t)) t :=
    (hγ (t + a t)).hasDerivAt.scomp t h1
  exact (h2.add (hb.smul_const _)).add (hz.smul_const _)

/-- In the chart of a graft the velocity of the grafted curve is not vertical, unless the
velocity of the profile vanishes. -/
theorem vertProj_deriv_graft_ne_zero {w : EuclideanSpace ℝ (Fin 3)} {v : EuclideanSpace ℝ (Fin 3)}
    (hpos : 0 < horizInner w v) {a' b' z' : ℝ} (hab : 1 + a' ≠ 0 ∨ b' ≠ 0) :
    vertProj ((1 + a') • w + b' • leftNormal v + z' • EuclideanSpace.single 2 1) ≠ 0 := by
  intro h
  have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
  have e1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h
  simp [vertProj] at e0 e1
  unfold horizInner at hpos
  have h1 : (1 + a') * (w 0 * v 0 + w 1 * v 1) = 0 := by linear_combination v 0 * e0 + v 1 * e1
  have h2 : 1 + a' = 0 := by
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact h2
    · exact absurd h2 hpos.ne'
  have hb : b' ≠ 0 := hab.resolve_left (not_not.2 h2)
  rw [h2] at e0 e1
  have h3 : v 1 = 0 := by
    have : b' * v 1 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hb
  have h4 : v 0 = 0 := by
    have : b' * v 0 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hb
  rw [h3, h4] at hpos
  simp at hpos

/-! ### The kinked curve -/

/-- The curve `γ` with a kink of size `ε` inserted at the parameter `l`: the point of parameter
`t` is moved back along the curve by `3 sin (t - l)` times the bump of the kink, sideways by
`ε h` times the bump, and upwards by `μ sin (t - l)` times the bump.  The sign of `h` is the
turning sense of the loop and the sign of `μ` decides which branch passes over. -/
noncomputable def kinkedCurve (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (l ε h μ : ℝ) :
    ℝ → EuclideanSpace ℝ (Fin 3) :=
  graft γ l (fun t => -(3 * Real.sin (t - l) * kinkBell ε (t - l)))
    (fun t => ε * h * kinkBell ε (t - l))
    (fun t => μ * Real.sin (t - l) * kinkBell ε (t - l))

/-- The kinked curve of a closed curve is closed. -/
theorem kinkedCurve_periodic {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : Function.Periodic γ (2 * Real.pi)) (l ε h μ : ℝ) :
    Function.Periodic (kinkedCurve γ l ε h μ) (2 * Real.pi) := by
  intro t
  have h1 : t + 2 * Real.pi - l = t - l + 2 * Real.pi := by ring
  have h2 : kinkBell ε (t - l + 2 * Real.pi) = kinkBell ε (t - l) := by
    simpa using kinkBell_add_int_mul ε (t - l) 1
  simp only [kinkedCurve, graft, h1, h2, Real.sin_add_two_pi]
  rw [show t + 2 * Real.pi + -(3 * Real.sin (t - l) * kinkBell ε (t - l)) =
    t + -(3 * Real.sin (t - l) * kinkBell ε (t - l)) + 2 * Real.pi by ring, hγ]

/-- Away from the kink the kinked curve is the curve itself. -/
theorem kinkedCurve_of_eq_zero (γ : ℝ → EuclideanSpace ℝ (Fin 3)) {l ε : ℝ} (h μ : ℝ) {t : ℝ}
    (h0 : kinkBell ε (t - l) = 0) : kinkedCurve γ l ε h μ t = γ t :=
  graft_of_eq_zero γ l (by simp [h0]) (by simp [h0]) (by simp [h0])

/-- The bell of a kink vanishes exactly where the argument of its bump is at least `1`. -/
theorem kinkBell_eq_zero_iff {ε x : ℝ} :
    kinkBell ε x = 0 ↔ 1 ≤ (2 - 2 * Real.cos x) / ε ^ 2 := by
  constructor
  · intro h
    by_contra h1
    exact (kinkBump_pos (not_le.1 h1)).ne' h
  · exact kinkBump_of_one_le

/-- The derivative of the bell of a kink in the offset, as a value of `deriv`. -/
theorem deriv_kinkBell (ε x : ℝ) : deriv (kinkBell ε) x =
    deriv kinkBump ((2 - 2 * Real.cos x) / ε ^ 2) * (2 * Real.sin x / ε ^ 2) :=
  (hasDerivAt_kinkBell ε x).deriv

/-- Where the bump of a kink vanishes, so does its derivative. -/
theorem deriv_kinkBell_of_eq_zero {ε x : ℝ} (h0 : kinkBell ε x = 0) :
    deriv (kinkBell ε) x = 0 := by
  rw [deriv_kinkBell, deriv_kinkBump_of_one_le (kinkBell_eq_zero_iff.1 h0), zero_mul]

/-- The velocity of the kinked curve. -/
theorem hasDerivAt_kinkedCurve {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : Differentiable ℝ γ)
    (l ε h μ t : ℝ) :
    HasDerivAt (kinkedCurve γ l ε h μ)
      ((1 + -(3 * (Real.cos (t - l) * kinkBell ε (t - l) +
            Real.sin (t - l) * deriv (kinkBell ε) (t - l)))) •
          deriv γ (t + -(3 * Real.sin (t - l) * kinkBell ε (t - l))) +
        (ε * h * deriv (kinkBell ε) (t - l)) • leftNormal (deriv γ l) +
        (μ * (Real.cos (t - l) * kinkBell ε (t - l) +
            Real.sin (t - l) * deriv (kinkBell ε) (t - l))) • EuclideanSpace.single 2 1) t := by
  have hx : HasDerivAt (fun t : ℝ => t - l) 1 t := (hasDerivAt_id t).sub_const l
  have hP : HasDerivAt (fun t => kinkBell ε (t - l)) (deriv (kinkBell ε) (t - l)) t := by
    have h1 := (hasDerivAt_kinkBell ε (t - l)).differentiableAt.hasDerivAt.comp t hx
    rw [mul_one] at h1
    exact h1
  have hs : HasDerivAt (fun t => Real.sin (t - l)) (Real.cos (t - l)) t := by
    have h1 := (Real.hasDerivAt_sin (t - l)).comp t hx
    rw [mul_one] at h1
    exact h1
  have hsP : HasDerivAt (fun t => Real.sin (t - l) * kinkBell ε (t - l))
      (Real.cos (t - l) * kinkBell ε (t - l) +
        Real.sin (t - l) * deriv (kinkBell ε) (t - l)) t := hs.mul hP
  have ha : HasDerivAt (fun t => -(3 * Real.sin (t - l) * kinkBell ε (t - l)))
      (-(3 * (Real.cos (t - l) * kinkBell ε (t - l) +
        Real.sin (t - l) * deriv (kinkBell ε) (t - l)))) t := by
    have h1 := hsP.const_mul (-3)
    have h2 : (fun t => -(3 * Real.sin (t - l) * kinkBell ε (t - l))) =
        fun y => -3 * (Real.sin (y - l) * kinkBell ε (y - l)) := by
      funext y
      ring
    rw [h2]
    have h3 : -(3 * (Real.cos (t - l) * kinkBell ε (t - l) +
        Real.sin (t - l) * deriv (kinkBell ε) (t - l))) =
        -3 * (Real.cos (t - l) * kinkBell ε (t - l) +
        Real.sin (t - l) * deriv (kinkBell ε) (t - l)) := by ring
    rw [h3]
    exact h1
  have hb : HasDerivAt (fun t => ε * h * kinkBell ε (t - l))
      (ε * h * deriv (kinkBell ε) (t - l)) t := hP.const_mul (ε * h)
  have hz : HasDerivAt (fun t => μ * Real.sin (t - l) * kinkBell ε (t - l))
      (μ * (Real.cos (t - l) * kinkBell ε (t - l) +
        Real.sin (t - l) * deriv (kinkBell ε) (t - l))) t := by
    have h1 := hsP.const_mul μ
    have h2 : (fun t => μ * Real.sin (t - l) * kinkBell ε (t - l)) =
        fun y => μ * (Real.sin (y - l) * kinkBell ε (y - l)) := by
      funext y
      ring
    rw [h2]
    exact h1
  exact hasDerivAt_graft hγ l ha hb hz

/-- Away from the kink the kinked curve has the velocity of the curve itself. -/
theorem deriv_kinkedCurve_of_eq_zero {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : Differentiable ℝ γ)
    {l ε : ℝ} (h μ : ℝ) {t : ℝ} (h0 : kinkBell ε (t - l) = 0) :
    deriv (kinkedCurve γ l ε h μ) t = deriv γ t := by
  rw [(hasDerivAt_kinkedCurve hγ l ε h μ t).deriv, h0, deriv_kinkBell_of_eq_zero h0]
  simp

/-- The velocity of the profile of a kink does not vanish. -/
theorem kink_velocity_ne_zero {ε h : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) (hh : h ≠ 0) (x : ℝ) :
    1 + -(3 * (Real.cos x * kinkBell ε x + Real.sin x * deriv (kinkBell ε) x)) ≠ 0 ∨
      ε * h * deriv (kinkBell ε) x ≠ 0 := by
  by_cases h0 : kinkBell ε x = 0
  · left
    rw [h0, deriv_kinkBell_of_eq_zero h0]
    simp
  have hq : (2 - 2 * Real.cos x) / ε ^ 2 < 1 := by
    by_contra h1
    exact h0 (kinkBump_of_one_le (not_lt.1 h1))
  by_cases hs : Real.sin x = 0
  · left
    have hc : Real.cos x = 1 := by
      have h1 := Real.sin_sq_add_cos_sq x
      rw [hs] at h1
      have h2 : Real.cos x = 1 ∨ Real.cos x = -1 := by
        have : (Real.cos x - 1) * (Real.cos x + 1) = 0 := by nlinarith
        rcases mul_eq_zero.1 this with h3 | h3
        · left; linarith
        · right; linarith
      rcases h2 with h2 | h2
      · exact h2
      · exfalso
        rw [h2, div_lt_one (by positivity)] at hq
        nlinarith
    have hP : kinkBell ε x = kinkBump 0 := by
      unfold kinkBell
      rw [hc]
      norm_num
    rw [hs, hc, hP]
    have := one_lt_three_mul_kinkBump_zero
    intro h1
    linarith
  · right
    rw [deriv_kinkBell]
    refine mul_ne_zero (mul_ne_zero hε.ne' hh) (mul_ne_zero (deriv_kinkBump_neg hq).ne ?_)
    exact div_ne_zero (mul_ne_zero two_ne_zero hs) (pow_ne_zero 2 hε.ne')

/-- The quarter turn of a vector is not longer than the vector. -/
theorem norm_leftNormal_le (v : EuclideanSpace ℝ (Fin 3)) : ‖leftNormal v‖ ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  simp only [Fin.sum_univ_three, leftNormal_apply_zero, leftNormal_apply_one,
    leftNormal_apply_two, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (v 2)]

/-- The shifted parameter of a point of a kink lies in the chart. -/
theorem abs_kink_shift_le {ε r₀ x : ℝ} (hε : 0 < ε) (hr₀ : r₀ ≤ Real.pi / 2) (hε₁ : 8 * ε ≤ r₀)
    (hx : |x| ≤ r₀) : |x + -(3 * Real.sin x * kinkBell ε x)| ≤ r₀ := by
  by_cases h0 : kinkBell ε x = 0
  · rw [h0]
    simpa using hx
  · have hpi : 0 < Real.pi := Real.pi_pos
    have h1 : |x| < 2 * ε := abs_lt_of_kinkBell_ne_zero hε h0 (by linarith)
    have h2 : |3 * Real.sin x * kinkBell ε x| ≤ 3 * |x| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (kinkBell_nonneg ε x)]
      have h3 := Real.abs_sin_le_abs (x := x)
      have h4 := kinkBell_le_one ε x
      have h5 := kinkBell_nonneg ε x
      have h6 : |(3 : ℝ)| = 3 := abs_of_pos (by norm_num)
      rw [h6]
      have h7 : |Real.sin x| * kinkBell ε x ≤ |x| * 1 :=
        mul_le_mul h3 h4 h5 (abs_nonneg x)
      linarith
    calc |x + -(3 * Real.sin x * kinkBell ε x)|
        ≤ |x| + |-(3 * Real.sin x * kinkBell ε x)| := abs_add_le _ _
      _ = |x| + |3 * Real.sin x * kinkBell ε x| := by rw [abs_neg]
      _ ≤ r₀ := by linarith

/-- **A kinked arc is embedded.**  In a chart of the curve `γ` about `l`, two parameters of the
kinked curve with the same image are equal. -/
theorem eq_of_kinkedCurve_eq {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : Differentiable ℝ γ)
    {l r₀ ε h μ : ℝ} (hr₀ : r₀ ≤ Real.pi / 2)
    (hchart : ∀ x ∈ Icc (l - r₀) (l + r₀), 0 < horizInner (deriv γ x) (deriv γ l))
    (hv : deriv γ l 0 ≠ 0 ∨ deriv γ l 1 ≠ 0)
    (hε : 0 < ε) (hε₁ : 8 * ε ≤ r₀) (hh : h ≠ 0) (hμ : μ ≠ 0) {x x' : ℝ} (hx : |x| ≤ r₀)
    (hx' : |x'| ≤ r₀) (heq : kinkedCurve γ l ε h μ (l + x) = kinkedCurve γ l ε h μ (l + x')) :
    x = x' := by
  have hmem : ∀ y : ℝ, |y| ≤ r₀ →
      l + y + -(3 * Real.sin (l + y - l) * kinkBell ε (l + y - l)) ∈ Icc (l - r₀) (l + r₀) := by
    intro y hy
    rw [add_sub_cancel_left]
    have := abs_le.1 (abs_kink_shift_le hε hr₀ hε₁ hy)
    constructor <;> linarith [this.1, this.2]
  obtain ⟨h1, h2, h3⟩ := eq_of_graft_eq hγ (convex_Icc _ _) hchart hv (hmem x hx) (hmem x' hx') heq
  simp only [add_sub_cancel_left] at h1 h2 h3
  have h4 : kinkBell ε x = kinkBell ε x' :=
    mul_left_cancel₀ (mul_ne_zero hε.ne' hh) h2
  by_cases h0 : kinkBell ε x = 0
  · rw [← h4, h0] at h1
    simpa using h1
  · rw [← h4] at h3
    have h5 : Real.sin x = Real.sin x' := by
      have h6 : μ * Real.sin x = μ * Real.sin x' := mul_right_cancel₀ h0 h3
      exact mul_left_cancel₀ hμ h6
    have hxx : ∀ y : ℝ, |y| ≤ r₀ → y ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      intro y hy
      have := abs_le.1 hy
      constructor <;> linarith [this.1, this.2]
    exact Real.injOn_sin (hxx x hx) (hxx x' hx') h5

/-- **A kink is small.**  The points of a kink of size `ε` at the parameter `l` lie within a
distance proportional to `ε` of the point `γ l`. -/
theorem dist_kinkedCurve_le {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : Differentiable ℝ γ)
    {l r₀ M ε : ℝ} (h μ : ℝ) (hM : ∀ x ∈ Icc (l - r₀) (l + r₀), ‖deriv γ x‖ ≤ M) (hε : 0 < ε)
    (hε₁ : 8 * ε ≤ r₀) {x : ℝ} (hx : |x| ≤ 2 * ε) :
    dist (kinkedCurve γ l ε h μ (l + x)) (γ l) ≤ (8 * M + |h| * M + 2 * |μ|) * ε := by
  have hr₀ : 0 ≤ r₀ := by linarith
  have hl : l ∈ Icc (l - r₀) (l + r₀) := ⟨by linarith, by linarith⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM l hl)
  have hP0 := kinkBell_nonneg ε x
  have hP1 := kinkBell_le_one ε x
  have hs : |Real.sin x| ≤ |x| := Real.abs_sin_le_abs
  -- the shifted parameter
  have hX : |x + -(3 * Real.sin x * kinkBell ε x)| ≤ 8 * ε := by
    have h2 : |3 * Real.sin x * kinkBell ε x| ≤ 3 * |x| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hP0, abs_of_pos (by norm_num : (0:ℝ) < 3)]
      have h7 : |Real.sin x| * kinkBell ε x ≤ |x| * 1 := mul_le_mul hs hP1 hP0 (abs_nonneg x)
      linarith
    calc |x + -(3 * Real.sin x * kinkBell ε x)|
        ≤ |x| + |-(3 * Real.sin x * kinkBell ε x)| := abs_add_le _ _
      _ = |x| + |3 * Real.sin x * kinkBell ε x| := by rw [abs_neg]
      _ ≤ 8 * ε := by linarith
  have hXmem : l + (x + -(3 * Real.sin x * kinkBell ε x)) ∈ Icc (l - r₀) (l + r₀) := by
    have := abs_le.1 hX
    constructor <;> linarith [this.1, this.2]
  have h1 : ‖γ (l + (x + -(3 * Real.sin x * kinkBell ε x))) - γ l‖ ≤ M * (8 * ε) := by
    have h2 := Convex.norm_image_sub_le_of_norm_deriv_le (f := γ) (s := Icc (l - r₀) (l + r₀))
      (fun y _ => hγ y) hM (convex_Icc _ _) hl hXmem
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hM0)
    rw [Real.norm_eq_abs, add_sub_cancel_left]
    exact hX
  have h2 : ‖(ε * h * kinkBell ε x) • leftNormal (deriv γ l)‖ ≤ ε * |h| * M := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hε, abs_of_nonneg hP0]
    have h3 : ‖leftNormal (deriv γ l)‖ ≤ M := (norm_leftNormal_le _).trans (hM l hl)
    have h4 : ε * |h| * kinkBell ε x ≤ ε * |h| * 1 :=
      mul_le_mul_of_nonneg_left hP1 (by positivity)
    calc ε * |h| * kinkBell ε x * ‖leftNormal (deriv γ l)‖
        ≤ ε * |h| * 1 * M := mul_le_mul h4 h3 (norm_nonneg _) (by positivity)
      _ = ε * |h| * M := by ring
  have h3 : ‖(μ * Real.sin x * kinkBell ε x) •
      (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))‖ ≤ |μ| * (2 * ε) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hP0]
    have h4 : ‖(EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
    rw [h4, mul_one]
    have h5 : |Real.sin x| * kinkBell ε x ≤ 2 * ε * 1 :=
      mul_le_mul (hs.trans hx) hP1 hP0 (by positivity)
    calc |μ| * |Real.sin x| * kinkBell ε x = |μ| * (|Real.sin x| * kinkBell ε x) := by ring
      _ ≤ |μ| * (2 * ε) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg μ)
  rw [dist_eq_norm]
  have h4 : kinkedCurve γ l ε h μ (l + x) - γ l =
      (γ (l + (x + -(3 * Real.sin x * kinkBell ε x))) - γ l) +
        (ε * h * kinkBell ε x) • leftNormal (deriv γ l) +
        (μ * Real.sin x * kinkBell ε x) • EuclideanSpace.single 2 1 := by
    simp only [kinkedCurve, graft, add_sub_cancel_left, add_assoc]
    abel
  rw [h4]
  calc ‖(γ (l + (x + -(3 * Real.sin x * kinkBell ε x))) - γ l) +
        (ε * h * kinkBell ε x) • leftNormal (deriv γ l) +
        (μ * Real.sin x * kinkBell ε x) • EuclideanSpace.single 2 1‖
      ≤ ‖γ (l + (x + -(3 * Real.sin x * kinkBell ε x))) - γ l‖ +
        ‖(ε * h * kinkBell ε x) • leftNormal (deriv γ l)‖ +
        ‖(μ * Real.sin x * kinkBell ε x) •
          (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))‖ := norm_add₃_le
    _ ≤ (8 * M + |h| * M + 2 * |μ|) * ε := by nlinarith

/-! ### Kinked links -/

/-- The kinked curves of a smooth family of curves, with smoothly varying position and size of the
kink, form a smooth family. -/
theorem contDiff_kinkedCurve_family {Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hΓ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 p.2) {l e : ℝ → ℝ} (hl : ContDiff ℝ ∞ l)
    (he : ContDiff ℝ ∞ e) (he0 : ∀ u, e u ≠ 0) (h μ : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => kinkedCurve (Γ p.1) (l p.1) (e p.1) h μ p.2 := by
  have hx : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 - l p.1 := contDiff_snd.sub (hl.comp contDiff_fst)
  have hP : ContDiff ℝ ∞ fun p : ℝ × ℝ => kinkBell (e p.1) (p.2 - l p.1) :=
    contDiff_kinkBell_comp (he.comp contDiff_fst) hx fun p => he0 p.1
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.sin (p.2 - l p.1) := Real.contDiff_sin.comp hx
  have hN : ContDiff ℝ ∞ fun p : ℝ × ℝ => leftNormal (deriv (Γ p.1) (l p.1)) :=
    contDiff_leftNormal ((Reidemeister.Smooth.contDiff_deriv_snd hΓ).comp
      (contDiff_fst.prodMk (hl.comp contDiff_fst)))
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      Γ p.1 (p.2 + -(3 * Real.sin (p.2 - l p.1) * kinkBell (e p.1) (p.2 - l p.1))) :=
    hΓ.comp (contDiff_fst.prodMk (contDiff_snd.add ((contDiff_const.mul hs).mul hP).neg))
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (e p.1 * h * kinkBell (e p.1) (p.2 - l p.1)) • leftNormal (deriv (Γ p.1) (l p.1)) :=
    ((((he.comp contDiff_fst).mul contDiff_const).mul hP)).smul hN
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (μ * Real.sin (p.2 - l p.1) * kinkBell (e p.1) (p.2 - l p.1)) •
        (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) :=
    ((contDiff_const.mul hs).mul hP).smul contDiff_const
  exact (h1.add h2).add h3

/-- The kinked curve of a smooth curve is smooth. -/
theorem contDiff_kinkedCurve {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ) (l : ℝ)
    {ε : ℝ} (hε : ε ≠ 0) (h μ : ℝ) : ContDiff ℝ ∞ (kinkedCurve γ l ε h μ) := by
  have h1 := contDiff_kinkedCurve_family (Γ := fun _ => γ) (hγ.comp contDiff_snd)
    (l := fun _ => l) (e := fun _ => ε) contDiff_const contDiff_const (fun _ => hε) h μ
  exact h1.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)

variable {n : ℕ}

/-- **Existence of the kinked link.**  Let `K` be a link in `ℝ³` and `l` a parameter of its `i`-th
component with a chart of radius `r₀`: on `[l - r₀, l + r₀]` the horizontal part of the velocity
makes an acute angle with its value at `l` and the speed is at most `M`.  Suppose that the points
of the link outside the chart keep a distance greater than `ρ` from the point of parameter `l`.
Then for every size `ε` that is small against `r₀` and `ρ` the `i`-th component with a kink of
size `ε` inserted at `l`, together with the other components, is again a link; its velocity is
nowhere vertical if that of `K` is nowhere vertical. -/
theorem exists_kink_link
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    {l r₀ ρ M ε h μ : ℝ} (hr₀ : r₀ ≤ Real.pi / 2)
    (hchart : ∀ x ∈ Icc (l - r₀) (l + r₀), 0 < horizInner (deriv (K i) x) (deriv (K i) l))
    (hM : ∀ x ∈ Icc (l - r₀) (l + r₀), ‖deriv (K i) x‖ ≤ M)
    (hfar : ∀ j t, (j ≠ i ∨ ∀ m : ℤ, r₀ ≤ |t - l - m * (2 * Real.pi)|) →
      ρ < dist (K j t) (K i l))
    (hε : 0 < ε) (hε₁ : 8 * ε ≤ r₀) (hε₂ : (8 * M + |h| * M + 2 * |μ|) * ε ≤ ρ) (hh : h ≠ 0)
    (hμ : μ ≠ 0) :
    ∃ K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ t, K' i t = kinkedCurve (K i) l ε h μ t) ∧ (∀ j, j ≠ i → ∀ t, K' j t = K j t) ∧
      ((∀ j t, vertProj (deriv (K j) t) ≠ 0) → ∀ j t, vertProj (deriv (K' j) t) ≠ 0) := by
  classical
  have hpi : 0 < Real.pi := Real.pi_pos
  have hr₀0 : 0 < r₀ := by linarith
  have hl : l ∈ Icc (l - r₀) (l + r₀) := ⟨by linarith, by linarith⟩
  have hγ : Differentiable ℝ (K i) := (K.contDiff i).differentiable (by simp)
  have hv : deriv (K i) l 0 ≠ 0 ∨ deriv (K i) l 1 ≠ 0 := by
    have h1 := hchart l hl
    unfold horizInner at h1
    by_contra h2
    obtain ⟨h3, h4⟩ := not_or.1 h2
    rw [not_not.1 h3, not_not.1 h4] at h1
    simp at h1
  have hε2 : ε ≤ 2 := by linarith [Real.pi_le_four]
  set c : Fin n → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun j => if j = i then kinkedCurve (K i) l ε h μ else K j with hc
  have hci : c i = kinkedCurve (K i) l ε h μ := by simp [hc]
  have hcj : ∀ j, j ≠ i → c j = K j := fun j hj => by simp [hc, hj]
  have hsm : ∀ j, ContDiff ℝ ∞ (c j) := by
    intro j
    by_cases hj : j = i
    · subst hj
      rw [hci]
      exact contDiff_kinkedCurve (K.contDiff j) l hε.ne' h μ
    · rw [hcj j hj]
      exact K.contDiff j
  have hper : ∀ j, Function.Periodic (c j) (2 * Real.pi) := by
    intro j
    by_cases hj : j = i
    · subst hj
      rw [hci]
      exact kinkedCurve_periodic (K.periodic j) l ε h μ
    · rw [hcj j hj]
      exact K.periodic j
  -- the reduced offset of a parameter
  have hred : ∀ t : ℝ, ∃ (m : ℤ) (x : ℝ), |x| ≤ Real.pi ∧ t = l + x + m * (2 * Real.pi) := by
    intro t
    obtain ⟨m, hm⟩ := exists_int_abs_sub_int_mul_le_pi (t - l)
    exact ⟨m, t - l - m * (2 * Real.pi), hm, by ring⟩
  have hshift : ∀ (x : ℝ) (m : ℤ), kinkedCurve (K i) l ε h μ (l + x + m * (2 * Real.pi)) =
      kinkedCurve (K i) l ε h μ (l + x) := fun x m =>
    (kinkedCurve_periodic (K.periodic i) l ε h μ).int_mul m (l + x)
  have hprof : ∀ (x : ℝ) (m : ℤ), kinkBell ε (l + x + m * (2 * Real.pi) - l) =
      kinkBell ε x := by
    intro x m
    rw [show l + x + m * (2 * Real.pi) - l = x + m * (2 * Real.pi) by ring,
      kinkBell_add_int_mul]
  -- a point of the kink is close to the point of parameter `l`
  have hclose : ∀ t, kinkBell ε (t - l) ≠ 0 → dist (kinkedCurve (K i) l ε h μ t) (K i l) ≤ ρ := by
    intro t ht
    obtain ⟨m, x, hx, rfl⟩ := hred t
    rw [hprof] at ht
    rw [hshift]
    exact (dist_kinkedCurve_le hγ h μ hM hε hε₁
      (abs_lt_of_kinkBell_ne_zero hε ht hx).le).trans hε₂
  -- the velocity
  have hderiv : ∀ j t, deriv (c j) t ≠ 0 ∧
      (vertProj (deriv (K j) t) ≠ 0 ∨ j = i → (∀ t', vertProj (deriv (K i) t') ≠ 0) →
        vertProj (deriv (c j) t) ≠ 0) := by
    intro j t
    by_cases hj : j = i
    · subst hj
      rw [hci]
      by_cases h0 : kinkBell ε (t - l) = 0
      · rw [deriv_kinkedCurve_of_eq_zero hγ h μ h0]
        exact ⟨K.deriv_ne_zero j t, fun _ hall => hall t⟩
      · have hd := (hasDerivAt_kinkedCurve hγ l ε h μ t).deriv
        obtain ⟨m, x, hx, rfl⟩ := hred t
        rw [hprof] at h0
        have hx2 : |x| < 2 * ε := abs_lt_of_kinkBell_ne_zero hε h0 hx
        have hmem : l + x + m * (2 * Real.pi) +
            -(3 * Real.sin (l + x + m * (2 * Real.pi) - l) *
              kinkBell ε (l + x + m * (2 * Real.pi) - l)) - m * (2 * Real.pi) ∈
            Icc (l - r₀) (l + r₀) := by
          rw [hprof, show l + x + m * (2 * Real.pi) - l = x + m * (2 * Real.pi) by ring,
            Real.sin_add_int_mul_two_pi]
          have h3 := abs_le.1 (abs_kink_shift_le hε hr₀ hε₁ (x := x) (by linarith))
          constructor <;> linarith [h3.1, h3.2]
        have hper' : ∀ y : ℝ, deriv (K j) y = deriv (K j) (y - m * (2 * Real.pi)) := by
          intro y
          have h4 : (K j) = fun y => K j (y - m * (2 * Real.pi)) := by
            funext y
            exact ((K.periodic j).sub_int_mul_eq m).symm
          conv_lhs => rw [h4]
          rw [deriv_comp_sub_const]
        have hpos := hchart _ hmem
        rw [← hper'] at hpos
        have hne := vertProj_deriv_graft_ne_zero hpos
          (kink_velocity_ne_zero hε hε2 hh (l + x + m * (2 * Real.pi) - l))
          (z' := μ * (Real.cos (l + x + m * (2 * Real.pi) - l) *
            kinkBell ε (l + x + m * (2 * Real.pi) - l) +
            Real.sin (l + x + m * (2 * Real.pi) - l) *
              deriv (kinkBell ε) (l + x + m * (2 * Real.pi) - l)))
        rw [← hd] at hne
        refine ⟨fun h0' => hne (by rw [h0']; simp [vertProj]), fun _ _ => hne⟩
    · rw [hcj j hj]
      exact ⟨K.deriv_ne_zero j t, fun h1 _ => h1.resolve_right hj⟩
  -- injectivity
  have hinj : ∀ j j' s t, c j s = c j' t → j = j' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    -- a point of the kink against a point of the link away from the chart
    have key : ∀ s, kinkBell ε (s - l) ≠ 0 → ∀ j t,
        (j ≠ i ∨ ∀ m : ℤ, r₀ ≤ |t - l - m * (2 * Real.pi)|) →
        kinkedCurve (K i) l ε h μ s ≠ K j t := by
      intro s hs j t hjt heq
      have h1 := hclose s hs
      rw [heq] at h1
      exact absurd (hfar j t hjt) (not_lt.2 h1)
    -- two points of the kinked component, the first one on the kink
    have key2 : ∀ s t, kinkBell ε (s - l) ≠ 0 →
        kinkedCurve (K i) l ε h μ s = kinkedCurve (K i) l ε h μ t →
        ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
      intro s t hs heq
      obtain ⟨m, x, hx, rfl⟩ := hred s
      obtain ⟨m', x', hx', rfl⟩ := hred t
      rw [hprof] at hs
      have hx2 : |x| < 2 * ε := abs_lt_of_kinkBell_ne_zero hε hs hx
      by_cases hx'r : |x'| ≤ r₀
      · rw [hshift, hshift] at heq
        have h1 := eq_of_kinkedCurve_eq hγ hr₀ hchart hv hε hε₁ hh hμ (x := x) (x' := x')
          (by linarith) hx'r heq
        exact ⟨m - m', by rw [h1]; push_cast; ring⟩
      · exfalso
        have h0 : kinkBell ε (l + x' + m' * (2 * Real.pi) - l) = 0 := by
          rw [hprof]
          exact kinkBell_eq_zero hε (by linarith [not_le.1 hx'r]) hx'
        rw [kinkedCurve_of_eq_zero (K i) h μ h0] at heq
        refine key (l + x + m * (2 * Real.pi)) (by rwa [hprof]) i (l + x' + m' * (2 * Real.pi))
          (Or.inr fun k => ?_) heq
        have h2 : l + x' + m' * (2 * Real.pi) - l - k * (2 * Real.pi) =
            x' + ((m' - k : ℤ) : ℝ) * (2 * Real.pi) := by
          push_cast
          ring
        rw [h2]
        by_cases hk : m' - k = 0
        · rw [hk]
          simp only [Int.cast_zero, zero_mul, add_zero]
          exact (not_le.1 hx'r).le
        · have h3 : (1 : ℝ) ≤ |((m' - k : ℤ) : ℝ)| := by
            rw [← Int.cast_abs]
            exact_mod_cast Int.one_le_abs hk
          have h4 : |((m' - k : ℤ) : ℝ) * (2 * Real.pi)| ≤
              |x' + ((m' - k : ℤ) : ℝ) * (2 * Real.pi)| + |x'| := by
            have := abs_sub (x' + ((m' - k : ℤ) : ℝ) * (2 * Real.pi)) x'
            simpa using this
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h4
          nlinarith
    intro j j' s t heq
    by_cases hj : j = i
    · by_cases hj' : j' = i
      · subst hj
        subst hj'
        refine ⟨rfl, ?_⟩
        rw [hci] at heq
        by_cases hs : kinkBell ε (s - l) = 0
        · by_cases ht : kinkBell ε (t - l) = 0
          · rw [kinkedCurve_of_eq_zero (K j') h μ hs, kinkedCurve_of_eq_zero (K j') h μ ht] at heq
            exact (K.injective heq).2
          · obtain ⟨k, hk⟩ := key2 t s ht heq.symm
            exact ⟨-k, by push_cast; linarith⟩
        · exact key2 s t hs heq
      · subst hj
        exfalso
        rw [hci, hcj j' hj'] at heq
        by_cases hs : kinkBell ε (s - l) = 0
        · rw [kinkedCurve_of_eq_zero (K j) h μ hs] at heq
          exact hj' (K.injective heq).1.symm
        · exact key s hs j' t (Or.inl hj') heq
    · by_cases hj' : j' = i
      · subst hj'
        exfalso
        rw [hci, hcj j hj] at heq
        by_cases ht : kinkBell ε (t - l) = 0
        · rw [kinkedCurve_of_eq_zero (K j') h μ ht] at heq
          exact hj (K.injective heq).1
        · exact key t ht j s (Or.inl hj) heq.symm
      · rw [hcj j hj, hcj j' hj'] at heq
        exact K.injective heq
  refine ⟨Knot.Link.ofContDiff c hsm hper (fun j t => (hderiv j t).1) hinj,
    fun t => by rw [Knot.Link.ofContDiff_apply, hci], fun j hj t => by
      rw [Knot.Link.ofContDiff_apply, hcj j hj], fun hall j t => ?_⟩
  have h1 : (Knot.Link.ofContDiff c hsm hper (fun j t => (hderiv j t).1) hinj) j = c j := by
    funext t
    rw [Knot.Link.ofContDiff_apply]
  rw [h1]
  exact (hderiv j t).2 (Or.inl (hall j t)) (hall i)

/-! ### Kinks in families -/

/-- **Uniform charts.**  Let `Φ u` be a smooth family of links, `l u` a continuous family of
parameters of the `i`-th component such that the velocity of `Φ u` at `l u` is not vertical for
`u ∈ [0, 1]`, and `g` a continuous map on `ℝ³` that, for `u ∈ [0, 1]`, takes no other point of
`Φ u` to the image of its point of parameter `l u`.  Then there are a radius `r₀`, a bound `M` and
a distance `ρ` that serve for all `u ∈ [0, 1]` as the data of a chart of `Φ u` about `l u`, the
distance from the point of parameter `l u` being measured after `g`. -/
theorem exists_uniform_chart_of_map {F : Type*} [MetricSpace F]
    {g : EuclideanSpace ℝ (Fin 3) → F} (hg : Continuous g)
    (Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hΦ : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 j p.2) (i : Fin n) {l : ℝ → ℝ}
    (hl : Continuous l) (hcusp : ∀ u ∈ Icc (0 : ℝ) 1, vertProj (deriv (Φ u i) (l u)) ≠ 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j t, g (Φ u j t) = g (Φ u i (l u)) →
      j = i ∧ ∃ k : ℤ, t - l u = k * (2 * Real.pi)) :
    ∃ r₀ > 0, r₀ ≤ Real.pi / 2 ∧ ∃ M ρ, 0 < ρ ∧ ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ x ∈ Icc (l u - r₀) (l u + r₀),
        0 < horizInner (deriv (Φ u i) x) (deriv (Φ u i) (l u))) ∧
      (∀ x ∈ Icc (l u - r₀) (l u + r₀), ‖deriv (Φ u i) x‖ ≤ M) ∧
      ∀ j t, (j ≠ i ∨ ∀ m : ℤ, r₀ ≤ |t - l u - m * (2 * Real.pi)|) →
        ρ < dist (g (Φ u j t)) (g (Φ u i (l u))) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hd : Continuous fun p : ℝ × ℝ => deriv (Φ p.1 i) p.2 :=
    (Reidemeister.Smooth.contDiff_deriv_snd (c := fun u t => Φ u i t) (hΦ i)).continuous
  have hc : ∀ j, Continuous fun p : ℝ × ℝ => Φ p.1 j p.2 := fun j => (hΦ j).continuous
  have hfst : Continuous fun p : ℝ × ℝ => l p.1 := hl.comp continuous_fst
  -- the chart
  have hd1 : Continuous fun p : ℝ × ℝ => deriv (Φ p.1 i) (l p.1 + p.2) :=
    hd.comp (continuous_fst.prodMk (hfst.add continuous_snd))
  have hd2 : Continuous fun p : ℝ × ℝ => deriv (Φ p.1 i) (l p.1) :=
    hd.comp (continuous_fst.prodMk hfst)
  have hproj : ∀ k : Fin 3, Continuous fun v : EuclideanSpace ℝ (Fin 3) => v k := fun k =>
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
  have hG : Continuous fun p : ℝ × ℝ =>
      horizInner (deriv (Φ p.1 i) (l p.1 + p.2)) (deriv (Φ p.1 i) (l p.1)) := by
    unfold horizInner
    exact (((hproj 0).comp hd1).mul ((hproj 0).comp hd2)).add
      (((hproj 1).comp hd1).mul ((hproj 1).comp hd2))
  have hopen : IsOpen {p : ℝ × ℝ |
      0 < horizInner (deriv (Φ p.1 i) (l p.1 + p.2)) (deriv (Φ p.1 i) (l p.1))} :=
    isOpen_lt continuous_const hG
  have hsub : Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) ⊆ {p : ℝ × ℝ |
      0 < horizInner (deriv (Φ p.1 i) (l p.1 + p.2)) (deriv (Φ p.1 i) (l p.1))} := by
    rintro ⟨u, y⟩ ⟨hu, hy⟩
    rw [mem_singleton_iff] at hy
    subst hy
    show 0 < horizInner (deriv (Φ u i) (l u + 0)) (deriv (Φ u i) (l u))
    rw [add_zero]
    have h1 := hcusp u hu
    unfold horizInner
    by_contra h2
    have h3 : deriv (Φ u i) (l u) 0 = 0 ∧ deriv (Φ u i) (l u) 1 = 0 := by
      constructor <;> nlinarith [sq_nonneg (deriv (Φ u i) (l u) 0),
        sq_nonneg (deriv (Φ u i) (l u) 1)]
    apply h1
    ext k
    fin_cases k
    · simpa [vertProj] using h3.1
    · simpa [vertProj] using h3.2
  obtain ⟨U, V, -, hV, hU, h0V, hUV⟩ := generalized_tube_lemma isCompact_Icc
    (isCompact_singleton (x := (0 : ℝ))) hopen hsub
  obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.1 hV 0 (h0V rfl)
  set r₀ := min (r₁ / 2) (Real.pi / 2) with hr₀def
  have hr₀ : 0 < r₀ := lt_min (by positivity) (by positivity)
  have hr₀r₁ : r₀ < r₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hchart : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (l u - r₀) (l u + r₀),
      0 < horizInner (deriv (Φ u i) x) (deriv (Φ u i) (l u)) := by
    intro u hu x hx
    have h1 : ((u, x - l u) : ℝ × ℝ) ∈ U ×ˢ V := by
      refine ⟨hU hu, hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    have h2 : 0 < horizInner (deriv (Φ u i) (l u + (x - l u))) (deriv (Φ u i) (l u)) := hUV h1
    rwa [show l u + (x - l u) = x by ring] at h2
  -- the bound of the speed
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1 ×ˢ Icc (-r₀) r₀) hd1.continuousOn
  have hM' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (l u - r₀) (l u + r₀), ‖deriv (Φ u i) x‖ ≤ M := by
    intro u hu x hx
    have h1 := hM (u, x - l u) ⟨hu, by constructor <;> simp <;> linarith [hx.1, hx.2]⟩
    simp only at h1
    rwa [show l u + (x - l u) = x by ring] at h1
  -- the distance to the rest of the link
  have hρ : ∀ j, ∃ ρ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-Real.pi) Real.pi,
      (j ≠ i ∨ r₀ ≤ |y|) → ρ ≤ dist (g (Φ u j (l u + y))) (g (Φ u i (l u))) := by
    intro j
    set S : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi) ∩
      {p | j ≠ i ∨ r₀ ≤ |p.2|} with hS
    have hScomp : IsCompact S := by
      refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
      by_cases hj : j = i
      · have : {p : ℝ × ℝ | j ≠ i ∨ r₀ ≤ |p.2|} = {p : ℝ × ℝ | r₀ ≤ |p.2|} := by
          ext p
          simp [hj]
        rw [this]
        exact isClosed_le continuous_const (continuous_abs.comp continuous_snd)
      · have : {p : ℝ × ℝ | j ≠ i ∨ r₀ ≤ |p.2|} = univ := by
          ext p
          simp [hj]
        rw [this]
        exact isClosed_univ
    have hf : Continuous fun p : ℝ × ℝ =>
        dist (g (Φ p.1 j (l p.1 + p.2))) (g (Φ p.1 i (l p.1))) :=
      (hg.comp ((hc j).comp (continuous_fst.prodMk (hfst.add continuous_snd)))).dist
        (hg.comp ((hc i).comp (continuous_fst.prodMk hfst)))
    rcases S.eq_empty_or_nonempty with hSe | hSne
    · refine ⟨1, one_pos, fun u hu y hy hjy => ?_⟩
      have : ((u, y) : ℝ × ℝ) ∈ S := ⟨⟨hu, hy⟩, hjy⟩
      rw [hSe] at this
      exact absurd this (notMem_empty _)
    · obtain ⟨p₀, hp₀, hmin⟩ := hScomp.exists_isMinOn hSne hf.continuousOn
      refine ⟨dist (g (Φ p₀.1 j (l p₀.1 + p₀.2))) (g (Φ p₀.1 i (l p₀.1))), ?_, fun u hu y hy hjy =>
        hmin (a := (u, y)) ⟨⟨hu, hy⟩, hjy⟩⟩
      refine dist_pos.2 fun heq => ?_
      obtain ⟨hji, k, hk⟩ := hinj p₀.1 hp₀.1.1 j _ heq
      rcases hp₀.2 with h1 | h1
      · exact h1 hji
      · have h2 : p₀.2 = k * (2 * Real.pi) := by linarith
        have h3 : |p₀.2| ≤ Real.pi := abs_le.2 hp₀.1.2
        have hk0 : k = 0 := by
          by_contra hk0
          have h4 : (1 : ℝ) ≤ |(k : ℝ)| := by
            rw [← Int.cast_abs]
            exact_mod_cast Int.one_le_abs hk0
          rw [h2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h3
          nlinarith
        rw [hk0] at h2
        simp only [Int.cast_zero, zero_mul] at h2
        rw [h2, abs_zero] at h1
        linarith
  choose ρj hρj hρj' using hρ
  obtain ⟨ρ, hρpos, hρle⟩ : ∃ ρ > 0, ∀ j, ρ ≤ ρj j := by
    rcases isEmpty_or_nonempty (Fin n) with hn | hn
    · exact ⟨1, one_pos, fun j => isEmptyElim j⟩
    · obtain ⟨j₀, hj₀⟩ := Finite.exists_min ρj
      exact ⟨ρj j₀, hρj j₀, hj₀⟩
  refine ⟨r₀, hr₀, min_le_right _ _, M, ρ / 2, by positivity, fun u hu =>
    ⟨hchart u hu, hM' u hu, fun j t hjt => ?_⟩⟩
  obtain ⟨m, hm⟩ := exists_int_abs_sub_int_mul_le_pi (t - l u)
  have h1 : Φ u j t = Φ u j (l u + (t - l u - m * (2 * Real.pi))) := by
    rw [show l u + (t - l u - m * (2 * Real.pi)) = t - m * (2 * Real.pi) by ring]
    exact (((Φ u).periodic j).sub_int_mul_eq m).symm
  rw [h1]
  have h2 := hρj' j u hu (t - l u - m * (2 * Real.pi)) (abs_le.1 hm)
    (hjt.imp id fun h => h m)
  linarith [hρle j]

/-- **Uniform charts in space.**  Let `Φ u` be a smooth family of links and `l u` a continuous
family of parameters of the `i`-th component such that the velocity of `Φ u` at `l u` is not
vertical for `u ∈ [0, 1]`.  Then there are a radius `r₀`, a bound `M` and a distance `ρ` that
serve for all `u ∈ [0, 1]` as the data of a chart of `Φ u` about `l u` in `exists_kink_link`. -/
theorem exists_uniform_chart
    (Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hΦ : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 j p.2) (i : Fin n) {l : ℝ → ℝ}
    (hl : Continuous l) (hcusp : ∀ u ∈ Icc (0 : ℝ) 1, vertProj (deriv (Φ u i) (l u)) ≠ 0) :
    ∃ r₀ > 0, r₀ ≤ Real.pi / 2 ∧ ∃ M ρ, 0 < ρ ∧ ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ x ∈ Icc (l u - r₀) (l u + r₀),
        0 < horizInner (deriv (Φ u i) x) (deriv (Φ u i) (l u))) ∧
      (∀ x ∈ Icc (l u - r₀) (l u + r₀), ‖deriv (Φ u i) x‖ ≤ M) ∧
      ∀ j t, (j ≠ i ∨ ∀ m : ℤ, r₀ ≤ |t - l u - m * (2 * Real.pi)|) →
        ρ < dist (Φ u j t) (Φ u i (l u)) :=
  exists_uniform_chart_of_map (g := id) continuous_id Φ hΦ i hl hcusp
    fun u _ _ _ h => (Φ u).injective h

/-- **Kinks in families.**  Let `Φ u` be a smooth family of links in `ℝ³` whose velocities are
not vertical for `u ∈ [0, 1]`, and `l u` a smooth family of parameters of the `i`-th component.
Then for all small sizes, constant or varying smoothly with `u`, there is a smooth family of
links, again with no vertical velocities for `u ∈ [0, 1]`, which at the times `0` and `1` is the
link `Φ u` with a kink of the given size inserted at `l u`. -/
theorem exists_kink_family
    (Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hΦ : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 j p.2) (i : Fin n) {l : ℝ → ℝ}
    (hl : ContDiff ℝ ∞ l)
    (hcusp : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j t, vertProj (deriv (Φ u j) t) ≠ 0) {h μ : ℝ} (hh : h ≠ 0)
    (hμ : μ ≠ 0) :
    ∃ ε₀ > 0, ∀ e : ℝ → ℝ, ContDiff ℝ ∞ e → (∀ u ∈ Icc (0 : ℝ) 1, 0 < e u ∧ e u ≤ ε₀) →
      ∃ Ψ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
        (∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => Ψ p.1 j p.2) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, ∀ j t, vertProj (deriv (Ψ u j) t) ≠ 0) ∧
        (∀ t, Ψ 0 i t = kinkedCurve (Φ 0 i) (l 0) (e 0) h μ t) ∧
        (∀ j, j ≠ i → ∀ t, Ψ 0 j t = Φ 0 j t) ∧
        (∀ t, Ψ 1 i t = kinkedCurve (Φ 1 i) (l 1) (e 1) h μ t) ∧
        ∀ j, j ≠ i → ∀ t, Ψ 1 j t = Φ 1 j t := by
  obtain ⟨r₀, hr₀, hr₀pi, M, ρ, hρ, hun⟩ := exists_uniform_chart Φ hΦ i hl.continuous
    fun u hu => hcusp u hu i (l u)
  have hM0 : 0 ≤ M := by
    have h1 := (hun 0 ⟨le_rfl, zero_le_one⟩).2.1 (l 0) ⟨by linarith, by linarith⟩
    exact (norm_nonneg _).trans h1
  set C := 8 * M + |h| * M + 2 * |μ| with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨min (r₀ / 8) (ρ / (C + 1)), lt_min (by positivity) (by positivity), fun e he hepos => ?_⟩
  set σ : ℝ → ℝ := Real.smoothTransition with hσ
  have hσmem : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hσs : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hsize : ∀ u, 0 < e (σ u) ∧ 8 * e (σ u) ≤ r₀ ∧ C * e (σ u) ≤ ρ := by
    intro u
    obtain ⟨h1, h2⟩ := hepos (σ u) (hσmem u)
    refine ⟨h1, ?_, ?_⟩
    · have := h2.trans (min_le_left _ _)
      linarith
    · have h3 := h2.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h3
      nlinarith
  have hex : ∀ u, ∃ K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ t, K' i t = kinkedCurve (Φ (σ u) i) (l (σ u)) (e (σ u)) h μ t) ∧
      (∀ j, j ≠ i → ∀ t, K' j t = Φ (σ u) j t) ∧
      ((∀ j t, vertProj (deriv (Φ (σ u) j) t) ≠ 0) → ∀ j t, vertProj (deriv (K' j) t) ≠ 0) :=
    fun u => exists_kink_link (Φ (σ u)) i hr₀pi (hun (σ u) (hσmem u)).1 (hun (σ u) (hσmem u)).2.1
      (hun (σ u) (hσmem u)).2.2 (hsize u).1 (hsize u).2.1 (hsize u).2.2 hh hμ
  choose Ψ hΨi hΨj hΨc using hex
  have hσ0 : σ 0 = 0 := Real.smoothTransition.zero
  have hσ1 : σ 1 = 1 := Real.smoothTransition.one
  refine ⟨Ψ, fun j => ?_, fun u _ => hΨc u (hcusp (σ u) (hσmem u)), ?_, ?_, ?_, ?_⟩
  · have hΦσ : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ (σ p.1) j p.2 := fun j =>
      (hΦ j).comp ((hσs.comp contDiff_fst).prodMk contDiff_snd)
    by_cases hj : j = i
    · subst hj
      have h1 := contDiff_kinkedCurve_family (Γ := fun u t => Φ (σ u) j t) (hΦσ j)
        (l := fun u => l (σ u)) (e := fun u => e (σ u)) (hl.comp hσs) (he.comp hσs)
        (fun u => (hsize u).1.ne') h μ
      have h2 : (fun p : ℝ × ℝ => Ψ p.1 j p.2) = fun p : ℝ × ℝ =>
          kinkedCurve (Φ (σ p.1) j) (l (σ p.1)) (e (σ p.1)) h μ p.2 :=
        funext fun p => hΨi p.1 p.2
      rw [h2]
      exact h1
    · have h2 : (fun p : ℝ × ℝ => Ψ p.1 j p.2) = fun p : ℝ × ℝ => Φ (σ p.1) j p.2 :=
        funext fun p => hΨj p.1 j hj p.2
      rw [h2]
      exact hΦσ j
  · intro t
    rw [hΨi 0 t, hσ0]
  · intro j hj t
    rw [hΨj 0 j hj t, hσ0]
  · intro t
    rw [hΨi 1 t, hσ1]
  · intro j hj t
    rw [hΨj 1 j hj t, hσ1]

/-! ### The profile of a kink in the chart -/

/-- The abscissa in the chart of the point of offset `x` of a kink of size `ε`. -/
noncomputable def kinkShift (ε x : ℝ) : ℝ := x + -(3 * Real.sin x * kinkBell ε x)

/-- The abscissa of a kink is an odd function of the offset. -/
theorem kinkShift_neg (ε x : ℝ) : kinkShift ε (-x) = -kinkShift ε x := by
  unfold kinkShift
  rw [Real.sin_neg, kinkBell_neg]
  ring

/-- Where the bell vanishes the abscissa of a kink is the offset. -/
theorem kinkShift_of_eq_zero {ε x : ℝ} (h : kinkBell ε x = 0) : kinkShift ε x = x := by
  unfold kinkShift
  rw [h]
  ring

/-- The derivative of the abscissa of a kink. -/
theorem hasDerivAt_kinkShift (ε x : ℝ) :
    HasDerivAt (kinkShift ε)
      (1 + -(3 * (Real.cos x * kinkBell ε x + Real.sin x * deriv (kinkBell ε) x))) x := by
  have hP : HasDerivAt (kinkBell ε) (deriv (kinkBell ε) x) x :=
    (hasDerivAt_kinkBell ε x).differentiableAt.hasDerivAt
  have h1 := ((Real.hasDerivAt_sin x).mul hP).const_mul (-3)
  have h2 := (hasDerivAt_id x).add h1
  have h3 : kinkShift ε = fun y => id y + -3 * (Real.sin y * kinkBell ε y) := by
    funext y
    unfold kinkShift
    simp only [id]
    ring
  rw [h3]
  have h4 : 1 + -(3 * (Real.cos x * kinkBell ε x + Real.sin x * deriv (kinkBell ε) x)) =
      1 + -3 * (Real.cos x * kinkBell ε x + Real.sin x * deriv (kinkBell ε) x) := by ring
  rw [h4]
  exact h2

/-- The bell of a kink at the offset `0`. -/
theorem kinkBell_zero (ε : ℝ) : kinkBell ε 0 = kinkBump 0 := by
  unfold kinkBell
  simp

/-- The bell of a kink is strictly decreasing in the offset on `[0, π]` where it is positive. -/
theorem kinkBell_lt {ε x x' : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) (hxx' : x < x') (hx' : x' ≤ Real.pi)
    (h0 : kinkBell ε x ≠ 0) : kinkBell ε x' < kinkBell ε x := by
  have hq : (2 - 2 * Real.cos x) / ε ^ 2 < 1 := by
    by_contra h1
    exact h0 (kinkBump_of_one_le (not_lt.1 h1))
  refine kinkBump_lt ?_ hq
  have hcos : Real.cos x' < Real.cos x := Real.cos_lt_cos_of_nonneg_of_le_pi hx hx' hxx'
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- The derivative of the bell of a kink is negative at the positive offsets where the bell is
positive. -/
theorem deriv_kinkBell_neg {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) (hx' : x < Real.pi)
    (h0 : kinkBell ε x ≠ 0) : deriv (kinkBell ε) x < 0 := by
  have hq : (2 - 2 * Real.cos x) / ε ^ 2 < 1 := by
    by_contra h1
    exact h0 (kinkBump_of_one_le (not_lt.1 h1))
  rw [deriv_kinkBell]
  exact mul_neg_of_neg_of_pos (deriv_kinkBump_neg hq)
    (div_pos (mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi hx hx')) (by positivity))

/-- The derivative of the bell of a kink is an odd function of the offset. -/
theorem deriv_kinkBell_neg_offset (ε x : ℝ) :
    deriv (kinkBell ε) (-x) = -deriv (kinkBell ε) x := by
  rw [deriv_kinkBell, deriv_kinkBell, Real.cos_neg, Real.sin_neg]
  ring

/-- The sine of a number of `(0, π]` divided by the number is strictly decreasing. -/
theorem mul_sin_lt_mul_sin {x x' : ℝ} (hx : 0 < x) (hxx' : x < x') (hx' : x' ≤ Real.pi) :
    x * Real.sin x' < x' * Real.sin x := by
  have hx'0 : 0 < x' := hx.trans hxx'
  have hc := strictConcaveOn_sin_Icc.2 (show (0 : ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
    (show x' ∈ Icc 0 Real.pi from ⟨hx'0.le, hx'⟩) hx'0.ne
    (show 0 < 1 - x / x' by rw [sub_pos, div_lt_one hx'0]; exact hxx') (div_pos hx hx'0)
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero] at hc
  rw [div_mul_cancel₀ x hx'0.ne'] at hc
  have h1 : x / x' * Real.sin x' * x' = x * Real.sin x' := by field_simp
  nlinarith [mul_lt_mul_of_pos_right hc hx'0]

/-- **The double point of a kink.**  The abscissa of a kink of size `ε` vanishes at exactly one
positive offset `x₀` where the bell is positive; it is smaller than `2ε`. -/
theorem exists_kinkShift_eq_zero {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ Real.pi / 4) :
    ∃ x₀, 0 < x₀ ∧ x₀ < 2 * ε ∧ kinkBell ε x₀ ≠ 0 ∧ kinkShift ε x₀ = 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcont : Continuous (kinkShift ε) := by
    unfold kinkShift
    have hB : Continuous (kinkBell ε) :=
      (contDiff_kinkBell_comp (e := fun _ : ℝ => ε) (x := fun x : ℝ => x) contDiff_const
        contDiff_id fun _ => hε.ne').continuous
    exact continuous_id.add ((continuous_const.mul Real.continuous_sin).mul hB).neg
  -- the abscissa is negative shortly after `0`
  have hd := hasDerivAt_kinkShift ε 0
  rw [Real.cos_zero, Real.sin_zero, kinkBell_zero, one_mul, zero_mul, add_zero] at hd
  have hneg : 1 + -(3 * kinkBump 0) < 0 := by linarith [one_lt_three_mul_kinkBump_zero]
  have hev : ∀ᶠ y in 𝓝[>] (0 : ℝ), slope (kinkShift ε) 0 y < 0 :=
    ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono _ fun y hy => ne_of_gt hy))
      (Iio_mem_nhds hneg)
  have hev2 : ∀ᶠ y in 𝓝[>] (0 : ℝ), y < 2 * ε :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
  obtain ⟨x₁, ⟨hx₁s, hx₁ε⟩, hx₁0⟩ := ((hev.and hev2).and self_mem_nhdsWithin).exists
  have hx₁0' : 0 < x₁ := hx₁0
  have hs0 : kinkShift ε 0 = 0 := by simp [kinkShift]
  have hx₁neg : kinkShift ε x₁ < 0 := by
    rw [slope_def_field, hs0, sub_zero, sub_zero, div_neg_iff] at hx₁s
    rcases hx₁s with h | h
    · linarith [h.2]
    · exact h.1
  -- the abscissa is positive at `2ε`
  have h2ε : kinkShift ε (2 * ε) = 2 * ε :=
    kinkShift_of_eq_zero (kinkBell_eq_zero hε (by rw [abs_of_pos (by linarith)])
      (by rw [abs_of_pos (by linarith)]; linarith))
  obtain ⟨x₀, hx₀, hx₀z⟩ := intermediate_value_Ioo hx₁ε.le hcont.continuousOn
    (show (0 : ℝ) ∈ Ioo (kinkShift ε x₁) (kinkShift ε (2 * ε)) from
      ⟨hx₁neg, by rw [h2ε]; linarith⟩)
  refine ⟨x₀, hx₁0'.trans hx₀.1, hx₀.2, fun h0 => ?_, hx₀z⟩
  rw [kinkShift_of_eq_zero h0] at hx₀z
  linarith [hx₁0'.trans hx₀.1]

/-- The positive offset of the double point of a kink is unique. -/
theorem eq_of_kinkShift_eq_zero {ε x x' : ℝ} (hε : 0 < ε) (hx : 0 < x) (hxpi : x ≤ Real.pi)
    (hx' : 0 < x') (hx'pi : x' ≤ Real.pi) (h0 : kinkBell ε x ≠ 0) (h0' : kinkBell ε x' ≠ 0)
    (hz : kinkShift ε x = 0) (hz' : kinkShift ε x' = 0) : x = x' := by
  have key : ∀ {y y' : ℝ}, 0 < y → y < y' → y' ≤ Real.pi → kinkBell ε y ≠ 0 →
      kinkShift ε y = 0 → kinkShift ε y' = 0 → False := by
    intro y y' hy hyy' hy' hB hs hs'
    unfold kinkShift at hs hs'
    have h1 := mul_sin_lt_mul_sin hy hyy' hy'
    have h2 := kinkBell_lt hε hy.le hyy' hy' hB
    have h3 : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy (by linarith)
    have h4 : 0 ≤ Real.sin y' := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hy'
    have e1 : y * Real.sin y' = 3 * Real.sin y * Real.sin y' * kinkBell ε y := by
      have : y = 3 * Real.sin y * kinkBell ε y := by linarith
      calc y * Real.sin y' = 3 * Real.sin y * kinkBell ε y * Real.sin y' := by rw [← this]
        _ = _ := by ring
    have e2 : y' * Real.sin y = 3 * Real.sin y * Real.sin y' * kinkBell ε y' := by
      have : y' = 3 * Real.sin y' * kinkBell ε y' := by linarith
      calc y' * Real.sin y = 3 * Real.sin y' * kinkBell ε y' * Real.sin y := by rw [← this]
        _ = _ := by ring
    have h5 : 3 * Real.sin y * Real.sin y' * kinkBell ε y' ≤
        3 * Real.sin y * Real.sin y' * kinkBell ε y :=
      mul_le_mul_of_nonneg_left h2.le (by positivity)
    linarith
  rcases lt_trichotomy x x' with h | h | h
  · exact (key hx h hx'pi h0 hz hz').elim
  · exact h
  · exact (key hx' h hxpi h0' hz' hz).elim

/-- **The double point of a kink is the only one.**  Two different offsets between `-π` and `π`
with the same abscissa and the same value of the bell are the offsets `-x₀` and `x₀` of the double
point. -/
theorem eq_neg_of_kinkShift_eq {ε x x' x₀ : ℝ} (hε : 0 < ε) (hx : |x| ≤ Real.pi)
    (hx' : |x'| ≤ Real.pi) (hx₀ : 0 < x₀) (hx₀pi : x₀ ≤ Real.pi) (h0 : kinkBell ε x₀ ≠ 0)
    (hz : kinkShift ε x₀ = 0) (hne : x ≠ x') (hs : kinkShift ε x = kinkShift ε x')
    (hb : kinkBell ε x = kinkBell ε x') : |x| = x₀ ∧ x' = -x := by
  have hB : kinkBell ε x ≠ 0 := by
    intro hB
    rw [kinkShift_of_eq_zero hB, kinkShift_of_eq_zero (hb ▸ hB)] at hs
    exact hne hs
  have habs : |x| = |x'| := abs_eq_abs_of_kinkBell_eq hε.ne' hb hB hx hx'
  have hx'x : x' = -x := by
    rcases abs_eq_abs.1 habs with h | h
    · exact absurd h hne
    · rw [h, neg_neg]
  refine ⟨?_, hx'x⟩
  rw [hx'x, kinkShift_neg] at hs
  have hsx : kinkShift ε x = 0 := by linarith
  have hxne : x ≠ 0 := by
    intro h
    rw [h, neg_zero] at hx'x
    exact hne (by rw [h, hx'x])
  have hsabs : kinkShift ε |x| = 0 := by
    rcases abs_cases x with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h, hsx]
    · rw [h, kinkShift_neg, hsx, neg_zero]
  have hBabs : kinkBell ε |x| ≠ 0 := by
    rcases abs_cases x with ⟨h, -⟩ | ⟨h, -⟩
    · rwa [h]
    · rwa [h, kinkBell_neg]
  exact eq_of_kinkShift_eq_zero hε (abs_pos.2 hxne) hx hx₀ hx₀pi hBabs h0 hsabs hz

/-- At the double point of a kink the abscissa increases. -/
theorem kinkShift_deriv_pos {ε x₀ : ℝ} (hε : 0 < ε) (hx₀ : 0 < x₀) (hx₀' : x₀ < Real.pi / 2)
    (h0 : kinkBell ε x₀ ≠ 0) (hz : kinkShift ε x₀ = 0) :
    0 < 1 + -(3 * (Real.cos x₀ * kinkBell ε x₀ + Real.sin x₀ * deriv (kinkBell ε) x₀)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin : 0 < Real.sin x₀ := Real.sin_pos_of_pos_of_lt_pi hx₀ (by linarith)
  have hcos : 0 < Real.cos x₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hx₀'⟩
  have hd : deriv (kinkBell ε) x₀ < 0 := deriv_kinkBell_neg hε hx₀ (by linarith) h0
  have htan : x₀ < Real.tan x₀ := Real.lt_tan hx₀ hx₀'
  rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos] at htan
  unfold kinkShift at hz
  have h1 : 3 * Real.sin x₀ * kinkBell ε x₀ = x₀ := by linarith
  have h2 : 3 * (Real.cos x₀ * kinkBell ε x₀) * Real.sin x₀ = x₀ * Real.cos x₀ := by
    calc 3 * (Real.cos x₀ * kinkBell ε x₀) * Real.sin x₀
        = 3 * Real.sin x₀ * kinkBell ε x₀ * Real.cos x₀ := by ring
      _ = x₀ * Real.cos x₀ := by rw [h1]
  have h3 : 3 * (Real.cos x₀ * kinkBell ε x₀) < 1 := by
    by_contra h4
    have h5 : 1 * Real.sin x₀ ≤ 3 * (Real.cos x₀ * kinkBell ε x₀) * Real.sin x₀ :=
      mul_le_mul_of_nonneg_right (not_lt.1 h4) hsin.le
    linarith
  nlinarith [mul_pos hsin (neg_pos.2 hd)]

/-! ### The diagram of a kinked link -/

/-- The vertical projection does not increase distances. -/
theorem dist_vertProj_le (p q : EuclideanSpace ℝ (Fin 3)) :
    dist (vertProj p) (vertProj q) ≤ dist p q := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  apply Real.sqrt_le_sqrt
  simp only [Fin.sum_univ_two, Fin.sum_univ_three]
  have h0 : vertProj p 0 = p 0 := rfl
  have h1 : vertProj p 1 = p 1 := rfl
  have h0' : vertProj q 0 = q 0 := rfl
  have h1' : vertProj q 1 = q 1 := rfl
  rw [h0, h1, h0', h1']
  nlinarith [sq_nonneg (dist (p 2) (q 2))]

/-- The kinked curve at the parameter of offset `x`, in the chart. -/
theorem kinkedCurve_add (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (l ε h μ x : ℝ) :
    kinkedCurve γ l ε h μ (l + x) = γ (l + kinkShift ε x) +
      (ε * h * kinkBell ε x) • leftNormal (deriv γ l) +
      (μ * Real.sin x * kinkBell ε x) • EuclideanSpace.single 2 1 := by
  simp only [kinkedCurve, graft, kinkShift, add_sub_cancel_left, add_assoc]

/-- The vertical projection of a point displaced along the quarter turn of a vector and along the
vertical. -/
theorem vertProj_add_leftNormal_add (p v : EuclideanSpace ℝ (Fin 3)) (B Z : ℝ) :
    vertProj (p + B • leftNormal v + Z • EuclideanSpace.single 2 1) =
      vertProj p + B • vertProj (leftNormal v) := by
  ext k
  fin_cases k <;> simp [vertProj]

/-- The vertical projection of a multiple of a vector. -/
theorem vertProj_smul (A : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    vertProj (A • w) = A • vertProj w := by
  ext k
  fin_cases k <;> simp [vertProj]

/-- The horizontal velocity of the kinked curve at the second passage through its double
point. -/
theorem vertProj_deriv_kinkedCurve_add {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : Differentiable ℝ γ) (l ε h μ : ℝ) {x₀ : ℝ} (hz : kinkShift ε x₀ = 0) :
    vertProj (deriv (kinkedCurve γ l ε h μ) (l + x₀)) =
      (1 + -(3 * (Real.cos x₀ * kinkBell ε x₀ + Real.sin x₀ * deriv (kinkBell ε) x₀))) •
          vertProj (deriv γ l) +
        (ε * h * deriv (kinkBell ε) x₀) • vertProj (leftNormal (deriv γ l)) := by
  rw [(hasDerivAt_kinkedCurve hγ l ε h μ (l + x₀)).deriv]
  simp only [add_sub_cancel_left]
  have h1 : l + x₀ + -(3 * Real.sin x₀ * kinkBell ε x₀) = l := by
    unfold kinkShift at hz
    linarith
  rw [h1, vertProj_add_leftNormal_add, vertProj_smul]

/-- The horizontal velocity of the kinked curve at the first passage through its double point. -/
theorem vertProj_deriv_kinkedCurve_sub {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : Differentiable ℝ γ) (l ε h μ : ℝ) {x₀ : ℝ} (hz : kinkShift ε x₀ = 0) :
    vertProj (deriv (kinkedCurve γ l ε h μ) (l - x₀)) =
      (1 + -(3 * (Real.cos x₀ * kinkBell ε x₀ + Real.sin x₀ * deriv (kinkBell ε) x₀))) •
          vertProj (deriv γ l) +
        (-(ε * h * deriv (kinkBell ε) x₀)) • vertProj (leftNormal (deriv γ l)) := by
  have hz' : kinkShift ε (-x₀) = 0 := by rw [kinkShift_neg, hz, neg_zero]
  have h1 := vertProj_deriv_kinkedCurve_add hγ l ε h μ hz'
  rw [Real.cos_neg, Real.sin_neg, kinkBell_neg, deriv_kinkBell_neg_offset] at h1
  rw [sub_eq_add_neg, h1]
  congr 2
  · ring
  · ring

/-- The determinant of the horizontal velocities at the two passages through the double point of
a kink. -/
theorem planeDet_kink (v : EuclideanSpace ℝ (Fin 3)) (A B : ℝ) :
    planeDet (A • vertProj v + (-B) • vertProj (leftNormal v))
      (A • vertProj v + B • vertProj (leftNormal v)) = 2 * A * B * (v 0 ^ 2 + v 1 ^ 2) := by
  simp [planeDet, vertProj]
  ring

namespace PlaneDiagram

/-- The diagram `D'` is the diagram `D` with a kink inserted at the parameter `l` of the `i`-th
component, inside the parameter window `(l - w, l + w)`: off the window the two diagrams have the
same curves and the same overcrossings; on the window both stay in the disc of radius `ρ` about
the point of parameter `l`; the window of `D'` has exactly one double point, passed at the
parameters `s < t`, and meets no other point of `D'`. -/
structure IsKinkedAt (D D' : PlaneDiagram n) (i : Fin n) (l w ρ s t : ℝ) : Prop where
  /-- The window is not empty. -/
  pos : 0 < w
  /-- The window is shorter than the circle. -/
  lt_pi : w < Real.pi
  /-- Off the window the curves and the overcrossings are the same. -/
  eq_off : ∀ j u, ¬ InArc i (l - w) (l + w) j u →
    D' j u = D j u ∧ (D'.IsOver j u ↔ D.IsOver j u)
  /-- On the window both diagrams stay near the point of parameter `l`. -/
  mem_ball : ∀ u ∈ Icc (l - w) (l + w),
    D' i u ∈ Metric.ball (D i l) ρ ∧ D i u ∈ Metric.ball (D i l) ρ
  /-- The window of the new diagram has exactly one double point. -/
  selfMeet : D'.arcSelfMeet i (l - w) (l + w) = {(s, t)}
  /-- The window of the new diagram does not meet the rest of the diagram. -/
  disjoint : ∀ u ∈ Ioo (l - w) (l + w), ∀ j v, ¬ InArc i (l - w) (l + w) j v → D' i u ≠ D' j v

end PlaneDiagram

open PlaneDiagram in
/-- **The diagram of a kinked link.**  Let `D` be the diagram of the link `K`, and `l` a parameter
of the `i`-th component with a chart of radius `r₀` such that the points of the diagram outside
the chart keep a distance greater than `ρ` from the point of parameter `l`.  Then for every size
`ε` that is small against `r₀` and `ρ`, the link with a kink of size `ε` inserted at `l` has a
diagram `D'`, and `D'` is the diagram `D` with a kink inserted on the window `(l - 2ε, l + 2ε)`:
its double point is passed at the parameters `l - x₀` and `l + x₀`, the loop turns
counterclockwise exactly if `h > 0`, and the first passage is the overcrossing exactly if
`μ < 0`. -/
theorem exists_kink_diagram {D : PlaneDiagram n}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsProjectionOf K) (i : Fin n) {l r₀ ρ M ε h μ ρ' : ℝ} (hr₀ : r₀ ≤ Real.pi / 2)
    (hchart : ∀ x ∈ Icc (l - r₀) (l + r₀), 0 < horizInner (deriv (K i) x) (deriv (K i) l))
    (hM : ∀ x ∈ Icc (l - r₀) (l + r₀), ‖deriv (K i) x‖ ≤ M)
    (hfar : ∀ j t, (j ≠ i ∨ ∀ m : ℤ, r₀ ≤ |t - l - m * (2 * Real.pi)|) →
      ρ < dist (vertProj (K j t)) (vertProj (K i l)))
    (hε : 0 < ε) (hε₁ : 8 * ε ≤ r₀) (hε₂ : (8 * M + |h| * M + 2 * |μ|) * ε ≤ ρ)
    (hρ' : (8 * M + |h| * M + 2 * |μ|) * ε < ρ') (hh : h ≠ 0) (hμ : μ ≠ 0) :
    ∃ (K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (D' : PlaneDiagram n) (x₀ : ℝ),
      (∀ t, K' i t = kinkedCurve (K i) l ε h μ t) ∧ (∀ j, j ≠ i → ∀ t, K' j t = K j t) ∧
      D'.IsProjectionOf K' ∧ 0 < x₀ ∧ x₀ < 2 * ε ∧
      D.IsKinkedAt D' i l (2 * ε) ρ' (l - x₀) (l + x₀) ∧
      (planeDet (deriv (D' i) (l - x₀)) (deriv (D' i) (l + x₀)) < 0 ↔ 0 < h) ∧
      (D'.IsOver i (l - x₀) ↔ μ < 0) := by
  classical
  have hpi : 0 < Real.pi := Real.pi_pos
  have hγ : Differentiable ℝ (K i) := (K.contDiff i).differentiable (by simp)
  have hl : l ∈ Icc (l - r₀) (l + r₀) := ⟨by linarith, by linarith⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM l hl)
  set C := 8 * M + |h| * M + 2 * |μ| with hC
  have hv : deriv (K i) l 0 ≠ 0 ∨ deriv (K i) l 1 ≠ 0 := by
    have h1 := hchart l hl
    unfold horizInner at h1
    by_contra h2
    obtain ⟨h3, h4⟩ := not_or.1 h2
    rw [not_not.1 h3, not_not.1 h4] at h1
    simp at h1
  have hDd : ∀ j t, deriv (D j) t = vertProj (deriv (K j) t) := by
    intro j t
    rw [← deriv_vertProj_comp ((K.contDiff j).differentiable (by simp) t)]
    have h1 : (fun s => vertProj (K j s)) = D j := funext fun s => (hD.1 j s).symm
    rw [h1]
  have hKc : ∀ j t, vertProj (deriv (K j) t) ≠ 0 := fun j t => by
    rw [← hDd]
    exact D.deriv_ne_zero j t
  obtain ⟨K', hK'i, hK'j, hK'c⟩ := exists_kink_link K i hr₀ hchart hM
    (fun j t hjt => lt_of_lt_of_le (hfar j t hjt) (dist_vertProj_le _ _)) hε hε₁ hε₂ hh hμ
  have hK'c := hK'c hKc
  obtain ⟨x₀, hx₀, hx₀ε, hx₀B, hx₀z⟩ := exists_kinkShift_eq_zero hε (by linarith)
  have hx₀pi : x₀ < Real.pi / 2 := by linarith
  have hfun : K' i = kinkedCurve (K i) l ε h μ := funext hK'i
  -- off the kink nothing changes
  have hoff : ∀ j t, ¬ (j = i ∧ kinkBell ε (t - l) ≠ 0) →
      K' j t = K j t ∧ deriv (K' j) t = deriv (K j) t := by
    intro j t hjt
    by_cases hj : j = i
    · subst hj
      have h0 : kinkBell ε (t - l) = 0 := by
        by_contra h0
        exact hjt ⟨rfl, h0⟩
      rw [hfun]
      exact ⟨kinkedCurve_of_eq_zero (K j) h μ h0, deriv_kinkedCurve_of_eq_zero hγ h μ h0⟩
    · have h1 : K' j = K j := funext (hK'j j hj)
      rw [h1]
      exact ⟨rfl, rfl⟩
  -- reduced offsets
  have hredu : ∀ t, kinkBell ε (t - l) ≠ 0 → ∃ (m : ℤ) (x : ℝ), |x| < 2 * ε ∧
      t = l + x + m * (2 * Real.pi) ∧ kinkBell ε x ≠ 0 := by
    intro t ht
    obtain ⟨m, hm⟩ := exists_int_abs_sub_int_mul_le_pi (t - l)
    have h1 : kinkBell ε (t - l - m * (2 * Real.pi)) ≠ 0 := by
      rw [← kinkBell_add_int_mul ε (t - l - m * (2 * Real.pi)) m]
      rwa [show t - l - m * (2 * Real.pi) + m * (2 * Real.pi) = t - l by ring]
    exact ⟨m, t - l - m * (2 * Real.pi), abs_lt_of_kinkBell_ne_zero hε h1 hm, by ring, h1⟩
  have hperK' : ∀ (y : ℝ) (m : ℤ), K' i (y + m * (2 * Real.pi)) = K' i y := fun y m =>
    (K'.periodic i).int_mul m y
  have hperK : ∀ (j : Fin n) (y : ℝ) (m : ℤ), K j (y + m * (2 * Real.pi)) = K j y := fun j y m =>
    (K.periodic j).int_mul m y
  -- the chart
  have hmem : ∀ y : ℝ, |y| ≤ r₀ →
      l + y + -(3 * Real.sin (l + y - l) * kinkBell ε (l + y - l)) ∈ Icc (l - r₀) (l + r₀) := by
    intro y hy
    rw [add_sub_cancel_left]
    have := abs_le.1 (abs_kink_shift_le hε hr₀ hε₁ hy)
    constructor <;> linarith [this.1, this.2]
  have hplane : ∀ x x' : ℝ, |x| ≤ r₀ → |x'| ≤ r₀ →
      vertProj (kinkedCurve (K i) l ε h μ (l + x)) =
        vertProj (kinkedCurve (K i) l ε h μ (l + x')) →
      kinkShift ε x = kinkShift ε x' ∧ kinkBell ε x = kinkBell ε x' := by
    intro x x' hx hx' heq
    obtain ⟨h1, h2⟩ := eq_of_vertProj_graft_eq hγ (convex_Icc _ _) hchart hv (hmem x hx)
      (hmem x' hx') heq
    simp only [add_sub_cancel_left] at h1 h2
    refine ⟨?_, mul_left_cancel₀ (mul_ne_zero hε.ne' hh) h2⟩
    unfold kinkShift
    linarith
  have hclose : ∀ x : ℝ, |x| ≤ 2 * ε →
      dist (vertProj (kinkedCurve (K i) l ε h μ (l + x))) (vertProj (K i l)) ≤ C * ε :=
    fun x hx => (dist_vertProj_le _ _).trans (dist_kinkedCurve_le hγ h μ hM hε hε₁ hx)
  have hcloseK : ∀ x : ℝ, |x| ≤ 2 * ε →
      dist (vertProj (K i (l + x))) (vertProj (K i l)) ≤ C * ε := by
    intro x hx
    refine (dist_vertProj_le _ _).trans ?_
    rw [dist_eq_norm]
    have hxmem : l + x ∈ Icc (l - r₀) (l + r₀) := by
      have := abs_le.1 hx
      constructor <;> linarith [this.1, this.2]
    have h2 := Convex.norm_image_sub_le_of_norm_deriv_le (f := K i) (s := Icc (l - r₀) (l + r₀))
      (fun y _ => hγ y) hM (convex_Icc _ _) hl hxmem
    rw [add_sub_cancel_left, Real.norm_eq_abs] at h2
    have h3 : M * |x| ≤ M * (2 * ε) := mul_le_mul_of_nonneg_left hx hM0
    have h4 : 0 ≤ |h| * M := by positivity
    have h5 : 0 ≤ |μ| := abs_nonneg μ
    nlinarith
  -- the plain arc over the window has no double point
  have hplain : ∀ x : ℝ, |x| ≤ 2 * ε → ∀ j t', vertProj (K i (l + x)) = vertProj (K j t') →
      SameParam i j (l + x) t' := by
    intro x hx j t' heq
    by_cases hfar' : j ≠ i ∨ ∀ m : ℤ, r₀ ≤ |t' - l - m * (2 * Real.pi)|
    · have h1 := hfar j t' hfar'
      rw [← heq] at h1
      linarith [hcloseK x hx]
    · obtain ⟨hji, hnear⟩ := not_or.1 hfar'
      have hji : j = i := not_not.1 hji
      subst hji
      obtain ⟨m', hm'⟩ := not_forall.1 hnear
      have hm' : |t' - l - m' * (2 * Real.pi)| < r₀ := not_le.1 hm'
      refine ⟨rfl, -m', ?_⟩
      have h1 : K j t' = K j (t' - m' * (2 * Real.pi)) := by
        rw [← hperK j (t' - m' * (2 * Real.pi)) m']
        congr 1
        ring
      rw [h1] at heq
      have h2 : horizInner (K j (l + x)) (deriv (K j) l) =
          horizInner (K j (t' - m' * (2 * Real.pi))) (deriv (K j) l) := by
        have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) heq
        have e1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) heq
        simp only [vertProj] at e0 e1
        unfold horizInner
        have e0' : K j (l + x) 0 = K j (t' - m' * (2 * Real.pi)) 0 := e0
        have e1' : K j (l + x) 1 = K j (t' - m' * (2 * Real.pi)) 1 := e1
        rw [e0', e1']
      have hxmem : l + x ∈ Icc (l - r₀) (l + r₀) := by
        have := abs_le.1 hx
        constructor <;> linarith [this.1, this.2]
      have hymem : t' - m' * (2 * Real.pi) ∈ Icc (l - r₀) (l + r₀) := by
        have := abs_lt.1 hm'
        constructor <;> linarith [this.1, this.2]
      have h3 := (strictMonoOn_horizInner hγ (convex_Icc _ _) hchart).injOn hxmem hymem h2
      push_cast
      linarith
  -- a point of the kink against a point off the kink
  have hG1 : ∀ t, kinkBell ε (t - l) ≠ 0 → ∀ j t', ¬ (j = i ∧ kinkBell ε (t' - l) ≠ 0) →
      vertProj (K' i t) ≠ vertProj (K' j t') := by
    intro t ht j t' hjt' heq
    obtain ⟨m, x, hx, rfl, hBx⟩ := hredu t ht
    rw [hperK', hK'i, (hoff j t' hjt').1] at heq
    by_cases hfar' : j ≠ i ∨ ∀ m : ℤ, r₀ ≤ |t' - l - m * (2 * Real.pi)|
    · have h1 := hfar j t' hfar'
      rw [← heq] at h1
      linarith [hclose x hx.le]
    · obtain ⟨hji, hnear⟩ := not_or.1 hfar'
      have hji : j = i := not_not.1 hji
      subst hji
      obtain ⟨m', hm'⟩ := not_forall.1 hnear
      have hm' : |t' - l - m' * (2 * Real.pi)| < r₀ := not_le.1 hm'
      have hB' : kinkBell ε (t' - l - m' * (2 * Real.pi)) = 0 := by
        rw [← kinkBell_add_int_mul ε (t' - l - m' * (2 * Real.pi)) m',
          show t' - l - m' * (2 * Real.pi) + m' * (2 * Real.pi) = t' - l by ring]
        by_contra h0
        exact hjt' ⟨rfl, h0⟩
      have e1 : K j t' = kinkedCurve (K j) l ε h μ (l + (t' - l - m' * (2 * Real.pi))) := by
        rw [kinkedCurve_of_eq_zero (K j) h μ (by rwa [add_sub_cancel_left]),
          ← hperK j (l + (t' - l - m' * (2 * Real.pi))) m']
        congr 1
        ring
      rw [e1] at heq
      obtain ⟨-, hb⟩ := hplane x (t' - l - m' * (2 * Real.pi)) (by linarith) hm'.le heq
      exact hBx (hb.trans hB')
  -- the two passages are different points of the circle
  have hdiff : ∀ a b : ℤ, l - x₀ + a * (2 * Real.pi) ≠ l + x₀ + b * (2 * Real.pi) := by
    intro a b heq
    have h1 : x₀ = ((a - b : ℤ) : ℝ) * Real.pi := by
      push_cast
      linarith
    rcases le_or_gt (a - b) 0 with h2 | h2
    · have h3 : ((a - b : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h2
      nlinarith
    · have h3 : (1 : ℝ) ≤ ((a - b : ℤ) : ℝ) := by exact_mod_cast h2
      nlinarith
  -- two points of the kink
  have hG2 : ∀ t t', kinkBell ε (t - l) ≠ 0 → kinkBell ε (t' - l) ≠ 0 →
      vertProj (K' i t) = vertProj (K' i t') → (¬ ∃ k : ℤ, t - t' = k * (2 * Real.pi)) →
      (∃ m m' : ℤ, t = l - x₀ + m * (2 * Real.pi) ∧ t' = l + x₀ + m' * (2 * Real.pi)) ∨
        ∃ m m' : ℤ, t = l + x₀ + m * (2 * Real.pi) ∧ t' = l - x₀ + m' * (2 * Real.pi) := by
    intro t t' ht ht' heq hns
    obtain ⟨m, x, hx, rfl, hBx⟩ := hredu t ht
    obtain ⟨m', x', hx', rfl, hBx'⟩ := hredu t' ht'
    rw [hperK', hperK', hK'i, hK'i] at heq
    have hne : x ≠ x' := by
      rintro rfl
      exact hns ⟨m - m', by push_cast; ring⟩
    obtain ⟨hs, hb⟩ := hplane x x' (by linarith) (by linarith) heq
    obtain ⟨habs, hxx'⟩ := eq_neg_of_kinkShift_eq hε (x := x) (x' := x') (by linarith)
      (by linarith) hx₀ (by linarith) hx₀B hx₀z hne hs hb
    rcases abs_cases x with ⟨h1, -⟩ | ⟨h1, -⟩
    · right
      refine ⟨m, m', by rw [← habs, h1], ?_⟩
      rw [hxx', ← habs, h1]
      ring
    · left
      refine ⟨m, m', ?_, ?_⟩
      · rw [← habs, h1]
        ring
      · rw [hxx', ← habs, h1]
  -- the velocities at the double point
  set A := 1 + -(3 * (Real.cos x₀ * kinkBell ε x₀ + Real.sin x₀ * deriv (kinkBell ε) x₀))
    with hA
  set B := ε * h * deriv (kinkBell ε) x₀ with hB
  have hApos : 0 < A := kinkShift_deriv_pos hε hx₀ hx₀pi hx₀B hx₀z
  have hdB : deriv (kinkBell ε) x₀ < 0 := deriv_kinkBell_neg hε hx₀ (by linarith) hx₀B
  have hBne : B ≠ 0 := mul_ne_zero (mul_ne_zero hε.ne' hh) hdB.ne
  have hvsq : 0 < deriv (K i) l 0 ^ 2 + deriv (K i) l 1 ^ 2 := by
    rcases hv with h1 | h1
    · have := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (deriv (K i) l 1)]
    · have := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (deriv (K i) l 0)]
  have hVm : ∀ m : ℤ, vertProj (deriv (K' i) (l - x₀ + m * (2 * Real.pi))) =
      A • vertProj (deriv (K i) l) + (-B) • vertProj (leftNormal (deriv (K i) l)) := by
    intro m
    rw [(periodic_deriv_link K' i).int_mul m, hfun]
    exact vertProj_deriv_kinkedCurve_sub hγ l ε h μ hx₀z
  have hVp : ∀ m : ℤ, vertProj (deriv (K' i) (l + x₀ + m * (2 * Real.pi))) =
      A • vertProj (deriv (K i) l) + B • vertProj (leftNormal (deriv (K i) l)) := by
    intro m
    rw [(periodic_deriv_link K' i).int_mul m, hfun]
    exact vertProj_deriv_kinkedCurve_add hγ l ε h μ hx₀z
  have hdet : planeDet (A • vertProj (deriv (K i) l) + (-B) • vertProj (leftNormal (deriv (K i) l)))
      (A • vertProj (deriv (K i) l) + B • vertProj (leftNormal (deriv (K i) l))) =
      2 * A * B * (deriv (K i) l 0 ^ 2 + deriv (K i) l 1 ^ 2) := planeDet_kink _ A B
  have hdet0 : planeDet
      (A • vertProj (deriv (K i) l) + (-B) • vertProj (leftNormal (deriv (K i) l)))
      (A • vertProj (deriv (K i) l) + B • vertProj (leftNormal (deriv (K i) l))) ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hApos.ne') hBne) hvsq.ne'
  have hLI : ∀ {u w : EuclideanSpace ℝ (Fin 2)}, planeDet u w ≠ 0 →
      LinearIndependent ℝ ![u, w] ∧ LinearIndependent ℝ ![w, u] := by
    intro u w hne
    have key : ∀ a b : ℝ, a • u + b • w = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      have h0 : a * u 0 + b * w 0 = 0 := by
        simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) hab
      have h1 : a * u 1 + b * w 1 = 0 := by
        simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) hab
      simp only [planeDet] at hne
      have ha : a * (u 0 * w 1 - u 1 * w 0) = 0 := by linear_combination w 1 * h0 - w 0 * h1
      have hb : b * (u 0 * w 1 - u 1 * w 0) = 0 := by linear_combination u 0 * h1 - u 1 * h0
      exact ⟨(mul_eq_zero.1 ha).resolve_right hne, (mul_eq_zero.1 hb).resolve_right hne⟩
    constructor
    · rw [LinearIndependent.pair_iff]
      exact key
    · rw [LinearIndependent.pair_iff]
      intro a b hab
      have := key b a (by rw [add_comm]; exact hab)
      exact ⟨this.2, this.1⟩
  -- general position of the kinked link
  have htrans : ∀ j j' s t, vertProj (K' j s) = vertProj (K' j' t) → ¬ SameParam j j' s t →
      LinearIndependent ℝ ![vertProj (deriv (K' j) s), vertProj (deriv (K' j') t)] := by
    intro j j' s t heq hns
    by_cases hs : j = i ∧ kinkBell ε (s - l) ≠ 0
    · by_cases ht : j' = i ∧ kinkBell ε (t - l) ≠ 0
      · obtain ⟨rfl, hs⟩ := hs
        obtain ⟨rfl, ht⟩ := ht
        rcases hG2 s t hs ht heq (fun ⟨k, hk⟩ => hns ⟨rfl, k, hk⟩) with
          ⟨m, m', rfl, rfl⟩ | ⟨m, m', rfl, rfl⟩
        · rw [hVm, hVp]
          exact (hLI hdet0).1
        · rw [hVm, hVp]
          exact (hLI hdet0).2
      · obtain ⟨rfl, hs⟩ := hs
        exact absurd heq (hG1 s hs j' t ht)
    · by_cases ht : j' = i ∧ kinkBell ε (t - l) ≠ 0
      · obtain ⟨rfl, ht⟩ := ht
        exact absurd heq.symm (hG1 t ht j s hs)
      · rw [(hoff j s hs).2, (hoff j' t ht).2, ← hDd, ← hDd]
        refine D.transversal ?_ hns
        rw [hD.1, hD.1, ← (hoff j s hs).1, ← (hoff j' t ht).1]
        exact heq
  have htriple : ∀ j j' j'' s t u, vertProj (K' j s) = vertProj (K' j' t) →
      vertProj (K' j' t) = vertProj (K' j'' u) →
      SameParam j j' s t ∨ SameParam j' j'' t u ∨ SameParam j j'' s u := by
    intro j j' j'' s t u h1 h2
    by_cases hs : j = i ∧ kinkBell ε (s - l) ≠ 0
    · by_cases ht : j' = i ∧ kinkBell ε (t - l) ≠ 0
      · by_cases hu : j'' = i ∧ kinkBell ε (u - l) ≠ 0
        · obtain ⟨rfl, hs⟩ := hs
          obtain ⟨rfl, ht⟩ := ht
          obtain ⟨rfl, hu⟩ := hu
          by_contra hno
          obtain ⟨hn1, hno⟩ := not_or.1 hno
          obtain ⟨hn2, hn3⟩ := not_or.1 hno
          rcases hG2 s t hs ht h1 (fun ⟨k, hk⟩ => hn1 ⟨rfl, k, hk⟩) with
            ⟨m, m', rfl, rfl⟩ | ⟨m, m', rfl, rfl⟩
          · rcases hG2 _ u ht hu h2 (fun ⟨k, hk⟩ => hn2 ⟨rfl, k, hk⟩) with
              ⟨a, b, hta, rfl⟩ | ⟨a, b, hta, rfl⟩
            · exact hdiff a m' hta.symm
            · exact hn3 ⟨rfl, m - b, by push_cast; ring⟩
          · rcases hG2 _ u ht hu h2 (fun ⟨k, hk⟩ => hn2 ⟨rfl, k, hk⟩) with
              ⟨a, b, hta, rfl⟩ | ⟨a, b, hta, rfl⟩
            · exact hn3 ⟨rfl, m - b, by push_cast; ring⟩
            · exact hdiff m' a hta
        · obtain ⟨rfl, ht⟩ := ht
          exact absurd h2 (hG1 t ht j'' u hu)
      · obtain ⟨rfl, hs⟩ := hs
        exact absurd h1 (hG1 s hs j' t ht)
    · by_cases ht : j' = i ∧ kinkBell ε (t - l) ≠ 0
      · obtain ⟨rfl, ht⟩ := ht
        exact absurd h1.symm (hG1 t ht j s hs)
      · by_cases hu : j'' = i ∧ kinkBell ε (u - l) ≠ 0
        · obtain ⟨rfl, hu⟩ := hu
          exact absurd h2.symm (hG1 u hu j' t ht)
        · refine D.no_triple ?_ ?_
          · rw [hD.1, hD.1, ← (hoff j s hs).1, ← (hoff j' t ht).1]
            exact h1
          · rw [hD.1, hD.1, ← (hoff j' t ht).1, ← (hoff j'' u hu).1]
            exact h2
  set D' : PlaneDiagram n := PlaneDiagram.ofLink K' hK'c htrans htriple with hD'def
  have hD' : D'.IsProjectionOf K' := PlaneDiagram.isProjectionOf_ofLink K' hK'c htrans htriple
  have hD'd : ∀ j t, deriv (D' j) t = vertProj (deriv (K' j) t) := by
    intro j t
    rw [← deriv_vertProj_comp ((K'.contDiff j).differentiable (by simp) t)]
    have h1 : (fun s => vertProj (K' j s)) = D' j := funext fun s => (hD'.1 j s).symm
    rw [h1]
  -- the window
  have hwin : ∀ j u, ¬ InArc i (l - 2 * ε) (l + 2 * ε) j u →
      ¬ (j = i ∧ kinkBell ε (u - l) ≠ 0) := by
    rintro j u hnot ⟨rfl, hBu⟩
    obtain ⟨m, x, hx, hu, -⟩ := hredu u hBu
    refine hnot ⟨rfl, -m, ?_⟩
    have := abs_lt.1 hx
    rw [hu]
    push_cast
    constructor <;> linarith [this.1, this.2]
  have hnotsame : ¬ SameParam i i (l - x₀) (l + x₀) := by
    rintro ⟨-, k, hk⟩
    exact hdiff 0 k (by push_cast; linarith)
  have heqpt : vertProj (K' i (l - x₀)) = vertProj (K' i (l + x₀)) := by
    have hz' : kinkShift ε (-x₀) = 0 := by rw [kinkShift_neg, hx₀z, neg_zero]
    rw [hK'i, hK'i, sub_eq_add_neg, kinkedCurve_add, kinkedCurve_add, hx₀z, hz', kinkBell_neg,
      vertProj_add_leftNormal_add, vertProj_add_leftNormal_add]
  refine ⟨K', D', x₀, hK'i, hK'j, hD', hx₀, hx₀ε, ⟨by linarith, by linarith, ?_, ?_, ?_, ?_⟩,
    ?_, ?_⟩
  · -- off the window
    intro j u hnot
    have hoffu := hwin j u hnot
    refine ⟨?_, ?_, ?_⟩
    · rw [hD'.1, hD.1, (hoff j u hoffu).1]
    · intro hov
      obtain ⟨j', u', hc, hns⟩ := D'.isOver_crossing hov
      have hoffu' : ¬ (j' = i ∧ kinkBell ε (u' - l) ≠ 0) := by
        rintro ⟨rfl, hB'⟩
        rw [hD'.1, hD'.1] at hc
        exact hG1 u' hB' j u hoffu hc.symm
      have hcD : D j u = D j' u' := by
        rw [hD.1, hD.1, ← (hoff j u hoffu).1, ← (hoff j' u' hoffu').1, ← hD'.1, ← hD'.1]
        exact hc
      have h1 := (hD'.2 j j' u u' hc hns).1 hov
      rw [(hoff j u hoffu).1, (hoff j' u' hoffu').1] at h1
      exact (hD.2 j j' u u' hcD hns).2 h1
    · intro hov
      obtain ⟨j', u', hc, hns⟩ := D.isOver_crossing hov
      have hoffu' : ¬ (j' = i ∧ kinkBell ε (u' - l) ≠ 0) := by
        rintro ⟨rfl, hB'⟩
        obtain ⟨m, x, hx, hu', -⟩ := hredu u' hB'
        rw [hD.1, hD.1, hu', hperK] at hc
        have h1 := hplain x hx.le j u hc.symm
        apply hns
        obtain ⟨rfl, k, hk⟩ := h1
        exact ⟨rfl, -k - m, by push_cast; linarith⟩
      have hcD' : D' j u = D' j' u' := by
        rw [hD'.1, hD'.1, (hoff j u hoffu).1, (hoff j' u' hoffu').1, ← hD.1, ← hD.1]
        exact hc
      have h1 := (hD.2 j j' u u' hc hns).1 hov
      rw [← (hoff j u hoffu).1, ← (hoff j' u' hoffu').1] at h1
      exact (hD'.2 j j' u u' hcD' hns).2 h1
  · -- both arcs stay near the point
    intro u hu
    have hx : |u - l| ≤ 2 * ε := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hu' : u = l + (u - l) := by ring
    constructor
    · rw [Metric.mem_ball, hD'.1, hD.1, hK'i, hu']
      exact lt_of_le_of_lt (hclose _ hx) hρ'
    · rw [Metric.mem_ball, hD.1, hD.1, hu']
      exact lt_of_le_of_lt (hcloseK _ hx) hρ'
  · -- the double point
    ext ⟨p1, p2⟩
    simp only [PlaneDiagram.arcSelfMeet, mem_singleton_iff, Prod.mk.injEq]
    show (p1 ∈ Icc (l - 2 * ε) (l + 2 * ε) ∧ p2 ∈ Icc (l - 2 * ε) (l + 2 * ε) ∧ p1 < p2 ∧
      D' i p1 = D' i p2) ↔ p1 = l - x₀ ∧ p2 = l + x₀
    constructor
    · rintro ⟨h1, h2, hlt, heq⟩
      have hx1 : |p1 - l| ≤ 2 * ε := abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
      have hx2 : |p2 - l| ≤ 2 * ε := abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩
      rw [hD'.1, hD'.1, hK'i, hK'i, show p1 = l + (p1 - l) by ring,
        show p2 = l + (p2 - l) by ring] at heq
      obtain ⟨hs, hb⟩ := hplane (p1 - l) (p2 - l) (by linarith) (by linarith) heq
      obtain ⟨habs, hxx'⟩ := eq_neg_of_kinkShift_eq hε (x := p1 - l) (x' := p2 - l)
        (by linarith) (by linarith) hx₀ (by linarith) hx₀B hx₀z (by linarith) hs hb
      have hneg : p1 - l < 0 := by linarith
      rw [abs_of_neg hneg] at habs
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩
      refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, ?_⟩
      rw [hD'.1, hD'.1]
      exact heqpt
  · -- the window does not meet the rest
    intro u hu j v hnot heq
    rw [hD'.1, hD'.1] at heq
    have hoffv := hwin j v hnot
    by_cases hBu : kinkBell ε (u - l) = 0
    · have hx : |u - l| ≤ 2 * ε := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hiu : ¬ (i = i ∧ kinkBell ε (u - l) ≠ 0) := fun hh' => hh'.2 hBu
      rw [(hoff i u hiu).1, (hoff j v hoffv).1, show u = l + (u - l) by ring] at heq
      obtain ⟨rfl, k, hk⟩ := hplain (u - l) hx j v heq
      refine hnot ⟨rfl, k, ?_⟩
      have : v + k * (2 * Real.pi) = u := by linarith
      rw [this]
      exact hu
    · exact hG1 u hBu j v hoffv heq
  · -- the turning sense
    rw [hD'd, hD'd]
    have h1 := hVm 0
    have h2 := hVp 0
    simp only [Int.cast_zero, zero_mul, add_zero] at h1 h2
    rw [h1, h2, hdet]
    have hpos : 0 < 2 * A * (deriv (K i) l 0 ^ 2 + deriv (K i) l 1 ^ 2) := by positivity
    have e : 2 * A * B * (deriv (K i) l 0 ^ 2 + deriv (K i) l 1 ^ 2) =
        2 * A * (deriv (K i) l 0 ^ 2 + deriv (K i) l 1 ^ 2) * (ε * deriv (kinkBell ε) x₀) * h := by
      rw [hB]
      ring
    rw [e]
    have hneg : 2 * A * (deriv (K i) l 0 ^ 2 + deriv (K i) l 1 ^ 2) *
        (ε * deriv (kinkBell ε) x₀) < 0 :=
      mul_neg_of_pos_of_neg hpos (mul_neg_of_pos_of_neg hε hdB)
    constructor
    · intro hlt
      by_contra hh'
      have hh'' : h ≤ 0 := not_lt.1 hh'
      nlinarith
    · intro hh'
      exact mul_neg_of_neg_of_pos hneg hh'
  · -- the overcrossing
    have hc : D' i (l - x₀) = D' i (l + x₀) := by
      rw [hD'.1, hD'.1]
      exact heqpt
    rw [hD'.2 i i (l - x₀) (l + x₀) hc hnotsame, hK'i, hK'i, sub_eq_add_neg, kinkedCurve_add,
      kinkedCurve_add, hx₀z]
    have hz' : kinkShift ε (-x₀) = 0 := by rw [kinkShift_neg, hx₀z, neg_zero]
    rw [hz', kinkBell_neg, Real.sin_neg]
    have hsin : 0 < Real.sin x₀ := Real.sin_pos_of_pos_of_lt_pi hx₀ (by linarith)
    have hBpos : 0 < kinkBell ε x₀ := lt_of_le_of_ne (kinkBell_nonneg ε x₀) (Ne.symm hx₀B)
    have hsB : 0 < Real.sin x₀ * kinkBell ε x₀ := mul_pos hsin hBpos
    simp
    constructor
    · intro hlt
      by_contra hμ'
      have hμ'' : 0 ≤ μ := not_lt.1 hμ'
      nlinarith
    · intro hμ'
      nlinarith

/-! ### Admissible sizes and the relation `Curled` -/

/-- The size `ε` is admissible for a kink with the parameters `h`, `μ` at the parameter `l` of the
`i`-th component of the link `K`: about `l` there is a chart of some radius `r₀ ≤ π / 2`, on which
the horizontal part of the velocity makes an acute angle with its value at `l` and the speed is at
most `M`, such that the points of the projection of `K` outside the chart keep a distance greater
than `ρ` from the projection of the point of parameter `l`, and `ε` is small against `r₀` and
`ρ`. -/
def IsKinkSize (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) (l ε h μ : ℝ) : Prop :=
  ∃ r₀ ρ M : ℝ, r₀ ≤ Real.pi / 2 ∧
    (∀ x ∈ Icc (l - r₀) (l + r₀), 0 < horizInner (deriv (K i) x) (deriv (K i) l)) ∧
    (∀ x ∈ Icc (l - r₀) (l + r₀), ‖deriv (K i) x‖ ≤ M) ∧
    (∀ j t, (j ≠ i ∨ ∀ m : ℤ, r₀ ≤ |t - l - m * (2 * Real.pi)|) →
      ρ < dist (vertProj (K j t)) (vertProj (K i l))) ∧
    0 < ε ∧ 8 * ε ≤ r₀ ∧ (8 * M + |h| * M + 2 * |μ|) * ε ≤ ρ

namespace IsKinkSize

variable {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {i : Fin n}
  {l ε h μ : ℝ}

/-- An admissible size is positive. -/
theorem pos (hs : IsKinkSize K i l ε h μ) : 0 < ε := by
  obtain ⟨r₀, ρ, M, -, -, -, -, hε, -, -⟩ := hs
  exact hε

/-- Every smaller size is admissible as well. -/
theorem mono (hs : IsKinkSize K i l ε h μ) {ε' : ℝ} (hε' : 0 < ε') (hle : ε' ≤ ε) :
    IsKinkSize K i l ε' h μ := by
  obtain ⟨r₀, ρ, M, hr₀, hchart, hM, hfar, hε, hε₁, hε₂⟩ := hs
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM l ⟨by linarith, by linarith⟩)
  refine ⟨r₀, ρ, M, hr₀, hchart, hM, hfar, hε', by linarith, le_trans ?_ hε₂⟩
  exact mul_le_mul_of_nonneg_left hle (by positivity)

/-- The data of an admissible size are those asked for by `exists_kink_link`: a chart about `l`
and a distance, in space, from the point of parameter `l` to the points outside the chart. -/
theorem exists_chart (hs : IsKinkSize K i l ε h μ) :
    ∃ r₀ ρ M : ℝ, r₀ ≤ Real.pi / 2 ∧
      (∀ x ∈ Icc (l - r₀) (l + r₀), 0 < horizInner (deriv (K i) x) (deriv (K i) l)) ∧
      (∀ x ∈ Icc (l - r₀) (l + r₀), ‖deriv (K i) x‖ ≤ M) ∧
      (∀ j t, (j ≠ i ∨ ∀ m : ℤ, r₀ ≤ |t - l - m * (2 * Real.pi)|) → ρ < dist (K j t) (K i l)) ∧
      0 < ε ∧ 8 * ε ≤ r₀ ∧ (8 * M + |h| * M + 2 * |μ|) * ε ≤ ρ := by
  obtain ⟨r₀, ρ, M, hr₀, hchart, hM, hfar, hε, hε₁, hε₂⟩ := hs
  exact ⟨r₀, ρ, M, hr₀, hchart, hM,
    fun j t hjt => lt_of_lt_of_le (hfar j t hjt) (dist_vertProj_le _ _), hε, hε₁, hε₂⟩

/-- The link with a kink of an admissible size: the `i`-th component is the kinked curve, the
other components are unchanged, and no velocity becomes vertical. -/
theorem exists_link (hs : IsKinkSize K i l ε h μ) (hh : h ≠ 0) (hμ : μ ≠ 0) :
    ∃ K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ t, K' i t = kinkedCurve (K i) l ε h μ t) ∧ (∀ j, j ≠ i → ∀ t, K' j t = K j t) ∧
      ((∀ j t, vertProj (deriv (K j) t) ≠ 0) → ∀ j t, vertProj (deriv (K' j) t) ≠ 0) := by
  obtain ⟨r₀, ρ, M, hr₀, hchart, hM, hfar, hε, hε₁, hε₂⟩ := hs.exists_chart
  exact exists_kink_link K i hr₀ hchart hM hfar hε hε₁ hε₂ hh hμ

open PlaneDiagram in
/-- The diagram of the link with a kink of an admissible size: it is the diagram of the link with
a kink inserted on the window `(l - 2ε, l + 2ε)`, whose loop turns counterclockwise exactly if
`h > 0` and whose first passage is the overcrossing exactly if `μ < 0`. -/
theorem exists_diagram {D : PlaneDiagram n} (hD : D.IsProjectionOf K)
    (hs : IsKinkSize K i l ε h μ) (hh : h ≠ 0) (hμ : μ ≠ 0) :
    ∃ (K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (D' : PlaneDiagram n) (x₀ ρ' : ℝ),
      (∀ t, K' i t = kinkedCurve (K i) l ε h μ t) ∧ (∀ j, j ≠ i → ∀ t, K' j t = K j t) ∧
      D'.IsProjectionOf K' ∧ 0 < x₀ ∧ x₀ < 2 * ε ∧
      D.IsKinkedAt D' i l (2 * ε) ρ' (l - x₀) (l + x₀) ∧
      (planeDet (deriv (D' i) (l - x₀)) (deriv (D' i) (l + x₀)) < 0 ↔ 0 < h) ∧
      (D'.IsOver i (l - x₀) ↔ μ < 0) := by
  obtain ⟨r₀, ρ, M, hr₀, hchart, hM, hfar, hε, hε₁, hε₂⟩ := hs
  obtain ⟨K', D', x₀, h1⟩ := exists_kink_diagram hD i hr₀ hchart hM hfar hε hε₁ hε₂
    (ρ' := (8 * M + |h| * M + 2 * |μ|) * ε + 1) (by linarith) hh hμ
  exact ⟨K', D', x₀, _, h1⟩

end IsKinkSize

namespace PlaneDiagram

/-- The knot diagram `D'` is the knot diagram `D` with a standard kink of the type `τ` inserted:
`D` is the projection of a knot `K`, and `D'` is the projection of the knot obtained from `K` by
inserting, at some parameter and with some admissible size, the kink whose loop turns
counterclockwise exactly if `τ.1` holds and whose first passage through its double point is the
overcrossing exactly if `τ.2` holds. -/
def Curled (τ : Bool × Bool) (D D' : PlaneDiagram 1) : Prop :=
  ∃ (K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (l ε : ℝ),
    D.IsProjectionOf K ∧ D'.IsProjectionOf K' ∧
    IsKinkSize K 0 l ε (if τ.1 then 1 else -1) (if τ.2 then -1 else 1) ∧
    ∀ t, K' 0 t = kinkedCurve (K 0) l ε (if τ.1 then 1 else -1) (if τ.2 then -1 else 1) t

end PlaneDiagram

/-! ### Kinks at a point that is not a crossing -/

open PlaneDiagram in
/-- **Kinks at a point that is not a crossing.**  Let `D` be the diagram of the link `K` and `l`
a parameter of the `i`-th component whose point is not a crossing of `D`.  Then all small sizes
`ε` are admissible at `l`, and the link with a kink of size `ε` inserted at `l` has a diagram
`D'`, which is `D` with a kink inserted on the window `(l - 2ε, l + 2ε)` inside the disc of a
given radius `ρ'` about the point of parameter `l`: its double point is passed at the parameters
`l - x₀` and `l + x₀`, the loop turns counterclockwise exactly if `h > 0`, and the first passage
is the overcrossing exactly if `μ < 0`. -/
theorem exists_isKinkedAt {D : PlaneDiagram n}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsProjectionOf K) (i : Fin n) {l : ℝ}
    (hl : ∀ j t, D j t = D i l → SameParam j i t l) {h μ : ℝ} (hh : h ≠ 0) (hμ : μ ≠ 0)
    {ρ' : ℝ} (hρ' : 0 < ρ') :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → IsKinkSize K i l ε h μ ∧
      ∃ (K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (D' : PlaneDiagram n) (x₀ : ℝ),
        (∀ t, K' i t = kinkedCurve (K i) l ε h μ t) ∧ (∀ j, j ≠ i → ∀ t, K' j t = K j t) ∧
        D'.IsProjectionOf K' ∧ 0 < x₀ ∧ x₀ < 2 * ε ∧
        D.IsKinkedAt D' i l (2 * ε) ρ' (l - x₀) (l + x₀) ∧
        (planeDet (deriv (D' i) (l - x₀)) (deriv (D' i) (l + x₀)) < 0 ↔ 0 < h) ∧
        (D'.IsOver i (l - x₀) ↔ μ < 0) := by
  have hDd : vertProj (deriv (K i) l) ≠ 0 := by
    rw [← deriv_vertProj_comp ((K.contDiff i).differentiable (by simp) l)]
    have h1 : (fun s => vertProj (K i s)) = D i := funext fun s => (hD.1 i s).symm
    rw [h1]
    exact D.deriv_ne_zero i l
  obtain ⟨r₀, hr₀, hr₀pi, M, ρ, hρ, hun⟩ := exists_uniform_chart_of_map (g := vertProj)
    vertProjL.continuous (fun _ => K) (fun j => (K.contDiff j).comp contDiff_snd) i
    (l := fun _ => l) continuous_const (fun _ _ => hDd) (fun u _ j t h => by
      rw [← hD.1, ← hD.1] at h
      exact hl j t h)
  obtain ⟨hchart, hM, hfar⟩ := hun 0 ⟨le_rfl, zero_le_one⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM l ⟨by linarith, by linarith⟩)
  set C := 8 * M + |h| * M + 2 * |μ| with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨min (r₀ / 8) (min (ρ / (C + 1)) (ρ' / (C + 1))), by positivity, fun ε hε hle => ?_⟩
  have h1 : 8 * ε ≤ r₀ := by
    have := hle.trans (min_le_left _ _)
    linarith
  have h2 : C * ε ≤ ρ := by
    have h3 := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h3
    nlinarith
  have h3 : C * ε < ρ' := by
    have h3 := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h3
    nlinarith
  exact ⟨⟨r₀, ρ, M, hr₀pi, hchart, hM, hfar, hε, h1, h2⟩,
    exists_kink_diagram hD i hr₀pi hchart hM hfar hε h1 h2 h3 hh hμ⟩

namespace PlaneDiagram

/-- Every component of a plane diagram has a parameter whose point is not a crossing: no other
parameter point of the diagram has the same image. -/
theorem exists_forall_sameParam (D : PlaneDiagram n) (i : Fin n) :
    ∃ l : ℝ, ∀ j t, D j t = D i l → SameParam j i t l := by
  have hfin : {s : ℝ | s ∈ Ico 0 (2 * Real.pi) ∧
      ∃ j t, D i s = D j t ∧ ¬ SameParam i j s t}.Finite :=
    D.finite_crossingParams.preimage (f := fun s : ℝ => (i, s))
      (fun s _ s' _ hss => (Prod.mk.inj hss).2)
  have hinf : (Ico (0 : ℝ) (2 * Real.pi)).Infinite := Ico_infinite (by positivity)
  obtain ⟨l, hl, hl'⟩ := hinf.exists_notMem_finite hfin
  refine ⟨l, fun j t hjt => ?_⟩
  by_contra hne
  refine hl' ⟨hl, j, t, hjt.symm, fun hs => hne ?_⟩
  obtain ⟨rfl, k, hk⟩ := hs
  exact ⟨rfl, -k, by push_cast; linarith⟩

/-- **Standard kinks of a knot diagram at a point that is not a crossing.**  Let `l` be a
parameter of the knot diagram `D` whose point is not a crossing.  Then for every small size `ε`
there is a diagram `D'`, obtained from `D` by a standard kink of the type `τ`, which is `D` with a
kink inserted on the window `(l - 2ε, l + 2ε)` inside the disc of a given radius `ρ'` about the
point of parameter `l`, of the turning sense and with the first passage prescribed by `τ`. -/
theorem exists_curled_isKinkedAt (D : PlaneDiagram 1) (τ : Bool × Bool) {l : ℝ}
    (hl : ∀ t, D 0 t = D 0 l → ∃ k : ℤ, t - l = k * (2 * Real.pi)) {ρ' : ℝ} (hρ' : 0 < ρ') :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ (D' : PlaneDiagram 1) (x₀ : ℝ),
      D.Curled τ D' ∧ 0 < x₀ ∧ x₀ < 2 * ε ∧
      D.IsKinkedAt D' 0 l (2 * ε) ρ' (l - x₀) (l + x₀) ∧
      (τ.1 = true ↔ planeDet (deriv (D' 0) (l - x₀)) (deriv (D' 0) (l + x₀)) < 0) ∧
      (τ.2 = true ↔ D'.IsOver 0 (l - x₀)) := by
  obtain ⟨K, hK⟩ := D.exists_isProjectionOf
  have hh : (if τ.1 then (1 : ℝ) else -1) ≠ 0 := by split_ifs <;> norm_num
  have hμ : (if τ.2 then (-1 : ℝ) else 1) ≠ 0 := by split_ifs <;> norm_num
  obtain ⟨ε₀, hε₀, hall⟩ := exists_isKinkedAt hK 0 (l := l)
    (fun j t hjt => ⟨Subsingleton.elim _ _, hl t (by rwa [Subsingleton.elim j 0] at hjt)⟩)
    hh hμ hρ'
  refine ⟨ε₀, hε₀, fun ε hε hle => ?_⟩
  obtain ⟨hsize, K', D', x₀, hK'0, -, hD', hx₀, hx₀ε, hkink, hdet, hover⟩ := hall ε hε hle
  refine ⟨D', x₀, ⟨K, K', l, ε, hK, hD', hsize, hK'0⟩, hx₀, hx₀ε, hkink, ?_, ?_⟩
  · rw [hdet]
    split_ifs with h1 <;> simp [h1]
  · rw [hover]
    split_ifs with h1 <;> simp [h1]

/-- Every knot diagram admits a standard kink of every type. -/
theorem exists_curled (τ : Bool × Bool) (D : PlaneDiagram 1) : ∃ D', D.Curled τ D' := by
  obtain ⟨l, hl⟩ := D.exists_forall_sameParam 0
  obtain ⟨ε₀, hε₀, hall⟩ := D.exists_curled_isKinkedAt τ (l := l) (fun t ht => (hl 0 t ht).2)
    one_pos
  obtain ⟨D', x₀, h, -⟩ := hall ε₀ hε₀ le_rfl
  exact ⟨D', h⟩

end PlaneDiagram

/-! ### Locality of the kink -/

/-- The shift of the parameter by a kink is at most four times the offset. -/
theorem abs_kinkShift_le (ε x : ℝ) : |kinkShift ε x| ≤ 4 * |x| := by
  have h1 : |Real.sin x| ≤ |x| := Real.abs_sin_le_abs
  have h2 : |Real.sin x * kinkBell ε x| ≤ |x| := by
    rw [abs_mul, abs_of_nonneg (kinkBell_nonneg ε x)]
    calc |Real.sin x| * kinkBell ε x ≤ |x| * 1 :=
          mul_le_mul h1 (kinkBell_le_one ε x) (kinkBell_nonneg ε x) (abs_nonneg x)
      _ = |x| := mul_one _
  have h3 : kinkShift ε x = x - 3 * (Real.sin x * kinkBell ε x) := by
    unfold kinkShift
    ring
  rw [h3]
  calc |x - 3 * (Real.sin x * kinkBell ε x)| ≤ |x| + |3 * (Real.sin x * kinkBell ε x)| :=
        abs_sub _ _
    _ = |x| + 3 * |Real.sin x * kinkBell ε x| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    _ ≤ 4 * |x| := by linarith

namespace PlaneDiagram

/-- **The diagram of a kinked link, in the chart.**  The curve of the diagram of a link with a
kink inserted at `l` is, at the parameter of offset `x`, the point of the old curve at the shifted
offset, displaced along the quarter turn of the velocity of the old curve at `l`.  In particular
it is determined by the old curve near `l`. -/
theorem IsProjectionOf.apply_kinked {D D' : PlaneDiagram n}
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsProjectionOf K) (hD' : D'.IsProjectionOf K') {i : Fin n} {l ε h μ : ℝ}
    (hK' : ∀ t, K' i t = kinkedCurve (K i) l ε h μ t) (x : ℝ) :
    D' i (l + x) = D i (l + kinkShift ε x) +
      (ε * h * kinkBell ε x) • !₂[-(deriv (D i) l 1), deriv (D i) l 0] := by
  have hDd : deriv (D i) l = vertProj (deriv (K i) l) := by
    rw [← deriv_vertProj_comp ((K.contDiff i).differentiable (by simp) l)]
    have h1 : (fun s => vertProj (K i s)) = D i := funext fun s => (hD.1 i s).symm
    rw [h1]
  rw [hD'.1, hK', kinkedCurve_add, vertProj_add_leftNormal_add, ← hD.1, hDd]
  congr 2

end PlaneDiagram

open PlaneDiagram in
/-- **Locality of the kink.**  Let `D` and `E` be the diagrams of the links `K` and `L`, whose
`i`-th curves agree near the parameter `l`, and let the point of parameter `l` be a crossing of
neither.  Then for every small size `ε` the diagrams `D'` and `E'` of the two links with a kink of
size `ε` inserted at `l` are `D` and `E` with a kink inserted on the same window, with the same
parameters of the double point and of the same form, and their `i`-th curves agree on the
window. -/
theorem exists_isKinkedAt_pair {D E : PlaneDiagram n}
    {K L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsProjectionOf K) (hE : E.IsProjectionOf L) (i : Fin n) {l : ℝ}
    (hlD : ∀ j t, D j t = D i l → SameParam j i t l)
    (hlE : ∀ j t, E j t = E i l → SameParam j i t l)
    (hDE : ∀ᶠ u in 𝓝 l, D i u = E i u) {h μ : ℝ} (hh : h ≠ 0) (hμ : μ ≠ 0)
    {ρ' : ℝ} (hρ' : 0 < ρ') :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → IsKinkSize K i l ε h μ ∧ IsKinkSize L i l ε h μ ∧
      ∃ (K' L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (D' E' : PlaneDiagram n) (x₀ : ℝ),
        ((∀ t, K' i t = kinkedCurve (K i) l ε h μ t) ∧ (∀ j, j ≠ i → ∀ t, K' j t = K j t) ∧
          D'.IsProjectionOf K') ∧
        ((∀ t, L' i t = kinkedCurve (L i) l ε h μ t) ∧ (∀ j, j ≠ i → ∀ t, L' j t = L j t) ∧
          E'.IsProjectionOf L') ∧
        0 < x₀ ∧ x₀ < 2 * ε ∧
        D.IsKinkedAt D' i l (2 * ε) ρ' (l - x₀) (l + x₀) ∧
        E.IsKinkedAt E' i l (2 * ε) ρ' (l - x₀) (l + x₀) ∧
        (∀ u ∈ Icc (l - 2 * ε) (l + 2 * ε), E' i u = D' i u) ∧
        (planeDet (deriv (D' i) (l - x₀)) (deriv (D' i) (l + x₀)) < 0 ↔ 0 < h) ∧
        (planeDet (deriv (E' i) (l - x₀)) (deriv (E' i) (l + x₀)) < 0 ↔ 0 < h) ∧
        (D'.IsOver i (l - x₀) ↔ μ < 0) ∧ (E'.IsOver i (l - x₀) ↔ μ < 0) := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_isKinkedAt hD i hlD hh hμ hρ'
  obtain ⟨ε₂, hε₂, h2⟩ := exists_isKinkedAt hE i hlE hh hμ hρ'
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hDE
  have hderiv : deriv (D i) l = deriv (E i) l := Filter.EventuallyEq.deriv_eq hDE
  refine ⟨min (min ε₁ ε₂) (δ / 9), by positivity, fun ε hε hle => ?_⟩
  obtain ⟨hsK, K', D', x₀, hK'i, hK'j, hD', hx₀, hx₀ε, hkD, hdetD, hovD⟩ :=
    h1 ε hε (hle.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨hsL, L', E', x₁, hL'i, hL'j, hE', hx₁, hx₁ε, hkE, hdetE, hovE⟩ :=
    h2 ε hε (hle.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hεδ : 9 * ε ≤ δ := by
    have := hle.trans (min_le_right _ _)
    linarith
  have hwin : ∀ u ∈ Icc (l - 2 * ε) (l + 2 * ε), E' i u = D' i u := by
    intro u hu
    have h3 := hD.apply_kinked hD' hK'i (u - l)
    have h4 := hE.apply_kinked hE' hL'i (u - l)
    rw [show l + (u - l) = u by ring] at h3 h4
    have h5 : D i (l + kinkShift ε (u - l)) = E i (l + kinkShift ε (u - l)) := by
      apply hδ'
      rw [Real.dist_eq, add_sub_cancel_left]
      have h6 := abs_kinkShift_le ε (u - l)
      have h7 : |u - l| ≤ 2 * ε := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
      linarith
    rw [h3, h4, h5, hderiv]
  have hx : x₁ = x₀ := by
    have h3 : D'.arcSelfMeet i (l - 2 * ε) (l + 2 * ε) =
        E'.arcSelfMeet i (l - 2 * ε) (l + 2 * ε) := by
      ext p
      constructor
      · rintro ⟨h4, h5, h6, h7⟩
        exact ⟨h4, h5, h6, by rw [hwin _ h4, hwin _ h5]; exact h7⟩
      · rintro ⟨h4, h5, h6, h7⟩
        exact ⟨h4, h5, h6, by rw [← hwin _ h4, ← hwin _ h5]; exact h7⟩
    rw [hkD.selfMeet, hkE.selfMeet] at h3
    have h4 := (Prod.mk.inj (singleton_eq_singleton_iff.1 h3)).1
    linarith
  subst hx
  exact ⟨hsK, hsL, K', L', D', E', x₁, ⟨hK'i, hK'j, hD'⟩, ⟨hL'i, hL'j, hE'⟩, hx₀, hx₀ε, hkD, hkE,
    hwin, hdetD, hdetE, hovD, hovE⟩

namespace PlaneDiagram

/-- **Locality of the standard kink of knot diagrams.**  Let `D` and `E` be knot diagrams that
agree near the parameter `l`, whose point is a crossing of neither.  Then for every small size
`ε` there are diagrams `D'` and `E'`, obtained from `D` and `E` by a standard kink of the type
`τ`, which are `D` and `E` with a kink inserted on the same window, with the same parameters of
the double point and of the form prescribed by `τ`, and which agree on the window. -/
theorem exists_curled_isKinkedAt_pair (D E : PlaneDiagram 1) (τ : Bool × Bool) {l : ℝ}
    (hlD : ∀ t, D 0 t = D 0 l → ∃ k : ℤ, t - l = k * (2 * Real.pi))
    (hlE : ∀ t, E 0 t = E 0 l → ∃ k : ℤ, t - l = k * (2 * Real.pi))
    (hDE : ∀ᶠ u in 𝓝 l, D 0 u = E 0 u) {ρ' : ℝ} (hρ' : 0 < ρ') :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ (D' E' : PlaneDiagram 1) (x₀ : ℝ),
      D.Curled τ D' ∧ E.Curled τ E' ∧ 0 < x₀ ∧ x₀ < 2 * ε ∧
      D.IsKinkedAt D' 0 l (2 * ε) ρ' (l - x₀) (l + x₀) ∧
      E.IsKinkedAt E' 0 l (2 * ε) ρ' (l - x₀) (l + x₀) ∧
      (∀ u ∈ Icc (l - 2 * ε) (l + 2 * ε), E' 0 u = D' 0 u) ∧
      (τ.1 = true ↔ planeDet (deriv (D' 0) (l - x₀)) (deriv (D' 0) (l + x₀)) < 0) ∧
      (τ.1 = true ↔ planeDet (deriv (E' 0) (l - x₀)) (deriv (E' 0) (l + x₀)) < 0) ∧
      (τ.2 = true ↔ D'.IsOver 0 (l - x₀)) ∧ (τ.2 = true ↔ E'.IsOver 0 (l - x₀)) := by
  obtain ⟨K, hK⟩ := D.exists_isProjectionOf
  obtain ⟨L, hL⟩ := E.exists_isProjectionOf
  have hh : (if τ.1 then (1 : ℝ) else -1) ≠ 0 := by split_ifs <;> norm_num
  have hμ : (if τ.2 then (-1 : ℝ) else 1) ≠ 0 := by split_ifs <;> norm_num
  have hτ1 : (0 : ℝ) < (if τ.1 then (1 : ℝ) else -1) ↔ τ.1 = true := by
    split_ifs with h1 <;> simp [h1]
  have hτ2 : (if τ.2 then (-1 : ℝ) else 1) < 0 ↔ τ.2 = true := by
    split_ifs with h1 <;> simp [h1]
  obtain ⟨ε₀, hε₀, hall⟩ := exists_isKinkedAt_pair hK hL 0 (l := l)
    (fun j t hjt => ⟨Subsingleton.elim _ _, hlD t (by rwa [Subsingleton.elim j 0] at hjt)⟩)
    (fun j t hjt => ⟨Subsingleton.elim _ _, hlE t (by rwa [Subsingleton.elim j 0] at hjt)⟩)
    hDE hh hμ hρ'
  refine ⟨ε₀, hε₀, fun ε hε hle => ?_⟩
  obtain ⟨hsK, hsL, K', L', D', E', x₀, ⟨hK'0, -, hD'⟩, ⟨hL'0, -, hE'⟩, hx₀, hx₀ε, hkD, hkE,
    hwin, hdetD, hdetE, hovD, hovE⟩ := hall ε hε hle
  exact ⟨D', E', x₀, ⟨K, K', l, ε, hK, hD', hsK, hK'0⟩, ⟨L, L', l, ε, hL, hE', hsL, hL'0⟩, hx₀,
    hx₀ε, hkD, hkE, hwin, by rw [hdetD, hτ1], by rw [hdetE, hτ1], by rw [hovD, hτ2],
    by rw [hovE, hτ2]⟩

end PlaneDiagram

end Diagram
