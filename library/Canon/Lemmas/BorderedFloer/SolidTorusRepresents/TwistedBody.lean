/-
A thickened punctured torus is a handlebody of genus two.
-/
import Canon.Lemmas.BorderedFloer.SolidTorusRepresents.Planar
import Canon.Lemmas.Manifold3.Handlebody
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The thickened cross

The cross of the pairs `(u, v)` of unit complex numbers with one argument at most `footHalf` in
absolute value is a torus less a square.  Times the interval it is carried onto the polygonal disc
with two holes times the interval: the arm about `u = 1` goes to the annulus, turned in the square
across it between the two feet, and the other arm to the band.

## Main results

* `BorderedFloer.PlanarBand.exists_homeomorph_crossBody`: the homeomorphism with the standard
  handlebody of genus two, frontier to frontier.
-/

open scoped Real Topology
open Set Complex Filter Manifold3 Manifold3.SphereSplitting

noncomputable section

namespace BorderedFloer.PlanarBand

/-- The cosine of the half width of the arms. -/
def armCos : ℝ := Real.cos footHalf

/-- The thickened cross. -/
def crossBody : Set (ℂ × ℂ × ℝ) :=
  {p | ‖p.1‖ = 1 ∧ ‖p.2.1‖ = 1 ∧ p.2.2 ∈ Icc (0 : ℝ) 1 ∧ (armCos ≤ p.1.re ∨ armCos ≤ p.2.1.re)}

/-- The place across the arm about `u = 1`, with the height, as a point of a square. -/
def across (u : ℂ) (t : ℝ) : ℂ := ⟨u.arg / footHalf, 2 * t - 1⟩

/-- How far the square has turned at the direction `U`. -/
def twist (U : ℂ) : ℝ := π * max 0 (min 1 (1 / 2 - 2 * U.im))

/-- The direction in the annulus. -/
def direction (u v : ℂ) : ℂ := v * exp (((footMid * (u.arg / footHalf) : ℝ) : ℂ) * I)

/-- The map on the arm about `u = 1`. -/
def armMap (p : ℂ × ℂ × ℝ) : ℂ × ℝ :=
  let w := squareTurn (twist (direction p.1 p.2.1)) (across p.1 p.2.2)
  (annulusPoint (direction p.1 p.2.1) ((1 + w.re) / 2), (1 + w.im) / 2)

/-- How far along the other arm a point is. -/
def along (u : ℂ) : ℝ := ((-u).arg + (π - footHalf)) / (2 * (π - footHalf))

/-- The map on the other arm. -/
def bridgeMap (p : ℂ × ℂ × ℝ) : ℂ × ℝ :=
  let w := squareTurn (π * along p.1) (across p.2.1 p.2.2)
  (bandPoint (along p.1) (footStep w.re), (1 + w.im) / 2)

open Classical in
/-- The map to the polygonal disc times the interval. -/
def bodyMap (p : ℂ × ℂ × ℝ) : ℂ × ℝ :=
  if armCos ≤ p.1.re then armMap p else bridgeMap p

/-! ### Arguments of unit complex numbers -/

/-- A unit number is the exponential of its argument. -/
theorem exp_arg_of_norm {u : ℂ} (hu : ‖u‖ = 1) : exp ((u.arg : ℂ) * I) = u := by
  have := norm_mul_exp_arg_mul_I u
  rwa [hu, ofReal_one, one_mul] at this

/-- A unit number is in an arm exactly when its argument is small. -/
theorem armCos_le_iff {u : ℂ} (hu : ‖u‖ = 1) :
    (armCos ≤ u.re ↔ |u.arg| ≤ footHalf) ∧ (armCos < u.re ↔ |u.arg| < footHalf) := by
  obtain ⟨h0, h1, -, -⟩ := footHalf_pos
  have hr : u.re = Real.cos |u.arg| := by
    conv_lhs => rw [← exp_arg_of_norm hu]
    rw [exp_ofReal_mul_I_re, Real.cos_abs]
  have hm : |u.arg| ∈ Icc (0 : ℝ) π := ⟨abs_nonneg _, abs_arg_le_pi u⟩
  have hf : footHalf ∈ Icc (0 : ℝ) π := ⟨h0.le, by linarith [Real.pi_pos]⟩
  rw [hr]
  exact ⟨Real.strictAntiOn_cos.le_iff_ge hf hm, Real.strictAntiOn_cos.lt_iff_gt hf hm⟩

/-- The opposite number has the argument a half turn away, outside the open arm. -/
theorem abs_arg_neg {u : ℂ} (hu : ‖u‖ = 1) : |(-u).arg| = π - |u.arg| := by
  have h : Real.cos |(-u).arg| = Real.cos (π - |u.arg|) := by
    rw [Real.cos_abs, Real.cos_pi_sub, Real.cos_abs]
    have e1 := congrArg re (exp_arg_of_norm (u := -u) (by rw [norm_neg, hu]))
    have e2 := congrArg re (exp_arg_of_norm hu)
    rw [exp_ofReal_mul_I_re] at e1 e2
    rw [e1, e2, neg_re]
  exact Real.injOn_cos ⟨abs_nonneg _, abs_arg_le_pi _⟩
    ⟨by linarith [abs_arg_le_pi u], by linarith [abs_nonneg u.arg]⟩ h

/-- The argument of the exponential of a small angle. -/
theorem arg_exp_small {θ : ℝ} (h : |θ| < π) : (exp ((θ : ℂ) * I)).arg = θ := by
  rw [abs_lt] at h
  rw [← Circle.coe_exp]
  exact Circle.arg_exp h.1 h.2.le

/-- A unit number outside the open arm has a place along the other arm, and at its ends is on the
border of the first. -/
theorem along_spec {u : ℂ} (hu : ‖u‖ = 1) (h : u.re ≤ armCos) :
    along u ∈ Icc (0 : ℝ) 1 ∧ (along u = 0 ↔ u.arg = footHalf) ∧
      (along u = 1 ↔ u.arg = -footHalf) ∧
      u = -exp (((2 * (π - footHalf) * along u - (π - footHalf) : ℝ) : ℂ) * I) := by
  obtain ⟨h0, h1, -, -⟩ := footHalf_pos
  have hL : 0 < π - footHalf := by linarith [Real.pi_pos]
  have hle : footHalf ≤ |u.arg| := not_lt.1 fun h' => not_lt.2 h ((armCos_le_iff hu).2.2 h')
  have hb : |(-u).arg| ≤ π - footHalf := by linarith [abs_arg_neg hu]
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  have hback : 2 * (π - footHalf) * along u - (π - footHalf) = (-u).arg := by
    rw [along, mul_div_cancel₀ _ (by positivity)]
    ring
  have hexp : u = -exp (((2 * (π - footHalf) * along u - (π - footHalf) : ℝ) : ℂ) * I) := by
    rw [hback, exp_arg_of_norm (by rw [norm_neg, hu]), neg_neg]
  have key : ∀ c : ℝ, |c| = footHalf →
      u = exp ((c : ℂ) * I) → u.arg = c := fun c hc e => by
    rw [e]
    exact arg_exp_small (by rw [hc]; linarith [Real.pi_pos])
  refine ⟨⟨div_nonneg (by linarith) (by positivity),
    (div_le_one (by positivity)).2 (by linarith)⟩, ⟨fun e => key _ (abs_of_pos h0) ?_, fun e => ?_⟩,
    ⟨fun e => key _ (by rw [abs_neg, abs_of_pos h0]) ?_, fun e => ?_⟩, hexp⟩
  · rw [hexp, e, show ((2 * (π - footHalf) * 0 - (π - footHalf) : ℝ) : ℂ) * I =
      (footHalf : ℂ) * I - π * I by push_cast; ring, exp_sub, exp_pi_mul_I, div_neg, div_one,
      neg_neg]
  · have : (-u).arg = footHalf - π := by
      rw [← exp_arg_of_norm hu, e]
      rw [show -exp ((footHalf : ℂ) * I) = exp (((footHalf - π : ℝ) : ℂ) * I) by
        push_cast; rw [sub_mul, exp_sub, exp_pi_mul_I, div_neg, div_one]]
      exact arg_exp_small (by rw [abs_lt]; constructor <;> linarith)
    rw [along, this]
    simp
  · rw [hexp, e, show ((2 * (π - footHalf) * 1 - (π - footHalf) : ℝ) : ℂ) * I =
      ((-footHalf : ℝ) : ℂ) * I + π * I by push_cast; ring, exp_add, exp_pi_mul_I, mul_neg,
      mul_one, neg_neg]
  · have : (-u).arg = π - footHalf := by
      rw [← exp_arg_of_norm hu, e]
      rw [show -exp (((-footHalf : ℝ) : ℂ) * I) = exp (((π - footHalf : ℝ) : ℂ) * I) by
        push_cast; rw [sub_mul, exp_sub, exp_pi_mul_I, neg_mul, exp_neg, neg_div, one_div]]
      exact arg_exp_small (by rw [abs_lt]; constructor <;> linarith)
    rw [along, this, div_eq_one_iff_eq (by positivity)]
    ring

/-- A point of a square of side two. -/
theorem abs_of_side_le {w : ℂ} (h : side w ≤ 1) : w.re ∈ Icc (-1 : ℝ) 1 ∧ w.im ∈ Icc (-1 : ℝ) 1 :=
  ⟨abs_le.1 ((le_max_left _ _).trans h), abs_le.1 ((le_max_right _ _).trans h)⟩

/-- The size of the place across an arm. -/
theorem side_across {u : ℂ} (hu : |u.arg| ≤ footHalf) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    side (across u t) ≤ 1 ∧
      (side (across u t) < 1 ↔ |u.arg| < footHalf ∧ 0 < t ∧ t < 1) := by
  obtain ⟨h0, -, -, -⟩ := footHalf_pos
  simp only [side, across, abs_div, abs_of_pos h0, max_le_iff, max_lt_iff, div_le_one h0,
    div_lt_one h0, abs_le, abs_lt]
  refine ⟨⟨abs_le.1 hu, by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by linarith, by linarith⟩

/-- The direction is a unit number. -/
theorem norm_direction {u v : ℂ} (hv : ‖v‖ = 1) : ‖direction u v‖ = 1 := by
  rw [direction, norm_mul, hv, norm_exp_ofReal_mul_I, one_mul]

/-- On a foot the square is unturned above and turned a half turn below. -/
theorem twist_foot {U : ℂ} :
    (1 / 4 ≤ U.im → twist U = 0) ∧ (U.im ≤ -(1 / 4) → twist U = π) := by
  constructor <;> intro h <;> rw [twist]
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), mul_zero]
  · rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]

/-- The two coordinates of the unit number at an angle of a foot. -/
theorem foot_angle {θ : ℝ} (hθ : θ ∈ Icc (Real.arctan (1 / 3)) (π / 4)) :
    1 / 4 ≤ Real.sin θ ∧ Real.sin θ ≤ Real.cos θ ∧ 0 < Real.cos θ := by
  have h0 : 0 < Real.arctan (1 / 3) := Real.arctan_pos.2 (by norm_num)
  have hπ := Real.pi_pos
  have hc : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  refine ⟨?_, ?_, hc⟩
  · refine le_trans ?_ (Real.monotoneOn_sin ⟨by linarith, by linarith [hθ.1, hθ.2]⟩
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ hθ.1)
    rw [Real.sin_arctan, le_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    have : √(1 + (1 / 3 : ℝ) ^ 2) ≤ 4 / 3 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    linarith
  · rw [← Real.cos_pi_div_two_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.1])
      (by linarith [hθ.2])

/-- On the border of the first arm the two maps agree. -/
theorem armMap_eq_bridgeMap {p : ℂ × ℂ × ℝ} (hp : p ∈ crossBody) (h : |p.1.arg| = footHalf)
    (hv : |p.2.1.arg| ≤ footHalf) : armMap p = bridgeMap p := by
  obtain ⟨u, v, t⟩ := p
  obtain ⟨hu, hv1, ht, -⟩ := hp
  simp only at hu hv1 ht h hv ⊢
  obtain ⟨h0, -, -, -⟩ := footHalf_pos
  have hre : u.re ≤ armCos := not_lt.1 fun h' => ((armCos_le_iff hu).2.1 h').ne h
  obtain ⟨hσ, e0, e1, -⟩ := along_spec hu hre
  have hη : v.arg / footHalf ∈ Icc (-1 : ℝ) 1 := by
    obtain ⟨a, b⟩ := abs_le.1 hv
    constructor
    · rw [le_div_iff₀ h0]; linarith
    · rw [div_le_one h0]; linarith
  have hU : ∀ c : ℝ, direction u v = v * exp (((footMid * (u.arg / footHalf) : ℝ) : ℂ) * I) ∧
      exp ((v.arg : ℂ) * I) * exp ((c : ℂ) * I) = exp (((v.arg + c : ℝ) : ℂ) * I) := fun c => by
    refine ⟨rfl, ?_⟩
    rw [← exp_add]
    push_cast
    ring_nf
  rcases (abs_eq h0.le).1 h with ha | ha
  · have hσ0 := e0.2 ha
    set θ := footMid + footHalf * (v.arg / footHalf) with hθ
    obtain ⟨s1, s2, s3⟩ := foot_angle (footAngle_mem hη)
    rw [← hθ] at s1 s2 s3
    have eU : direction u v = exp ((θ : ℂ) * I) := by
      conv_lhs => rw [(hU 0).1, ha, div_self h0.ne', mul_one, ← exp_arg_of_norm hv1, (hU _).2]
      rw [hθ, mul_div_cancel₀ _ h0.ne', add_comm]
    have him : (direction u v).im = Real.sin θ := by rw [eU, exp_ofReal_mul_I_im]
    have hre' : (direction u v).re = Real.cos θ := by rw [eU, exp_ofReal_mul_I_re]
    simp only [armMap, bridgeMap, twist_foot.1 (him ▸ s1), hσ0, mul_zero, squareTurn_zero]
    simp only [across, ha, div_self h0.ne']
    rw [show (1 + (1 : ℝ)) / 2 = 1 by norm_num, annulusPoint_foot
      (by rw [him, hre', abs_of_nonneg (by linarith)]; exact s2) (hre' ▸ s3),
      him, hre', ← Real.tan_eq_sin_div_cos, (bandPoint_cases (by norm_num) _).1 (by norm_num),
      footStep, hθ]
    refine Prod.ext (Complex.ext ?_ ?_) rfl <;> simp only <;> ring
  · have hσ1 := e1.2 ha
    have hη' : -(v.arg / footHalf) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hη.2], by linarith [hη.1]⟩
    set θ := footMid + footHalf * -(v.arg / footHalf) with hθ
    obtain ⟨s1, s2, s3⟩ := foot_angle (footAngle_mem hη')
    rw [← hθ] at s1 s2 s3
    have eU : direction u v = exp (((-θ : ℝ) : ℂ) * I) := by
      conv_lhs => rw [(hU 0).1, ha, neg_div, div_self h0.ne', mul_neg, mul_one,
        ← exp_arg_of_norm hv1, (hU _).2]
      rw [hθ, mul_neg, mul_div_cancel₀ _ h0.ne']
      ring_nf
    have him : (direction u v).im = -Real.sin θ := by rw [eU, exp_ofReal_mul_I_im, Real.sin_neg]
    have hre' : (direction u v).re = Real.cos θ := by rw [eU, exp_ofReal_mul_I_re, Real.cos_neg]
    simp only [armMap, bridgeMap, twist_foot.2 (by rw [him]; linarith), hσ1, mul_one,
      squareTurn_pi]
    simp only [across, ha, neg_div, div_self h0.ne', neg_re, neg_im, neg_neg]
    rw [show (1 + (1 : ℝ)) / 2 = 1 by norm_num, annulusPoint_foot
      (by rw [him, hre', abs_neg, abs_of_nonneg (by linarith)]; exact s2) (hre' ▸ s3),
      him, hre', neg_div, ← Real.tan_eq_sin_div_cos, (bandPoint_cases (by norm_num) _).2.2
        (by norm_num), footStep, hθ]
    refine Prod.ext (Complex.ext ?_ ?_) rfl <;> simp only <;> ring

/-! ### The two parts -/

/-- The arm about `u = 1` goes into the annulus, and where. -/
theorem armMap_spec {p : ℂ × ℂ × ℝ} (hp : p ∈ crossBody) (h : |p.1.arg| ≤ footHalf) :
    let w := squareTurn (twist (direction p.1 p.2.1)) (across p.1 p.2.2)
    side w = side (across p.1 p.2.2) ∧ side w ≤ 1 ∧
      1 ≤ inner (armMap p).1 ∧ outer (armMap p).1 ≤ 1 ∧ (armMap p).2 ∈ Icc (0 : ℝ) 1 ∧
      (inner (armMap p).1 = 1 ↔ w.re = -1) ∧ (outer (armMap p).1 = 1 ↔ w.re = 1) := by
  intro w
  have hs : side w = side (across p.1 p.2.2) := side_squareTurn _ _
  have hs1 : side w ≤ 1 := hs.le.trans (side_across h hp.2.2.1).1
  obtain ⟨⟨w1, w2⟩, w3, w4⟩ := abs_of_side_le hs1
  obtain ⟨⟨i1, i2⟩, ⟨o1, o2⟩, -⟩ := annulus_spec (norm_direction (u := p.1) hp.2.1)
    (s := (1 + w.re) / 2) ⟨by linarith, by linarith⟩
  refine ⟨hs, hs1, i1, o1, ⟨by show 0 ≤ (1 + w.im) / 2; linarith,
    by show (1 + w.im) / 2 ≤ 1; linarith⟩, i2.trans ⟨fun e => by linarith, fun e => by linarith⟩,
    o2.trans ⟨fun e => by linarith, fun e => by linarith⟩⟩

/-- The other arm goes into the band, and where. -/
theorem bridgeMap_spec {p : ℂ × ℂ × ℝ} (hp : p ∈ crossBody) (h : p.1.re ≤ armCos)
    (hv : |p.2.1.arg| ≤ footHalf) :
    let w := squareTurn (π * along p.1) (across p.2.1 p.2.2)
    side w = side (across p.2.1 p.2.2) ∧ side w ≤ 1 ∧ along p.1 ∈ Icc (0 : ℝ) 1 ∧
      w.re ∈ Icc (-1 : ℝ) 1 ∧ (bridgeMap p).2 ∈ Icc (0 : ℝ) 1 := by
  intro w
  have hs : side w = side (across p.2.1 p.2.2) := side_squareTurn _ _
  have hs1 : side w ≤ 1 := hs.le.trans (side_across hv hp.2.2.1).1
  obtain ⟨hw, w3, w4⟩ := abs_of_side_le hs1
  exact ⟨hs, hs1, (along_spec hp.1 h).1, hw,
    by show 0 ≤ (1 + w.im) / 2; linarith, by show (1 + w.im) / 2 ≤ 1; linarith⟩

/-- A point of the cross is on the first arm or, outside it, on the other. -/
theorem crossBody_cases {p : ℂ × ℂ × ℝ} (hp : p ∈ crossBody) (h : ¬armCos ≤ p.1.re) :
    p.1.re ≤ armCos ∧ |p.2.1.arg| ≤ footHalf :=
  ⟨(not_le.1 h).le, (armCos_le_iff hp.2.1).1.1 (hp.2.2.2.resolve_left h)⟩

/-- On the cross the map is that of either arm containing the point. -/
theorem bodyMap_eq {p : ℂ × ℂ × ℝ} (hp : p ∈ crossBody) :
    (|p.1.arg| ≤ footHalf → bodyMap p = armMap p) ∧
      (p.1.re ≤ armCos → |p.2.1.arg| ≤ footHalf → bodyMap p = bridgeMap p) := by
  refine ⟨fun h => if_pos ((armCos_le_iff hp.1).1.2 h), fun h hv => ?_⟩
  by_cases h' : armCos ≤ p.1.re
  · rw [bodyMap, if_pos h']
    exact armMap_eq_bridgeMap hp (le_antisymm ((armCos_le_iff hp.1).1.1 h')
      (not_lt.1 fun h'' => not_lt.2 h ((armCos_le_iff hp.1).2.2 h''))) hv
  · exact if_neg h'

/-- The map sends the thickened cross into the polygonal disc times the interval. -/
theorem bodyMap_mem {p : ℂ × ℂ × ℝ} (hp : p ∈ crossBody) :
    bodyMap p ∈ polyDisc 2 ×ˢ Icc (0 : ℝ) 1 := by
  by_cases h : armCos ≤ p.1.re
  · rw [bodyMap, if_pos h]
    obtain ⟨-, -, i1, o1, ht, -, -⟩ := armMap_spec hp ((armCos_le_iff hp.1).1.1 h)
    obtain ⟨q1, q2⟩ := (outer_le_one_iff _).1 o1
    refine ⟨⟨q1, fun j hj hh => ?_⟩, ht⟩
    interval_cases j
    · simp only [Nat.cast_zero, sub_zero] at hh
      exact not_lt.2 i1 ((inner_lt_one_iff _).2 hh)
    · have := (abs_lt.1 hh.1).1
      simp only [Nat.cast_one] at this
      linarith
  · rw [bodyMap, if_neg h]
    obtain ⟨h1, h2⟩ := crossBody_cases hp h
    obtain ⟨-, -, hσ, hw, ht⟩ := bridgeMap_spec hp h1 h2
    obtain ⟨⟨q1, q2, q3⟩, -⟩ := band_spec hσ (footStep_spec hw).1
    refine ⟨⟨q1, fun j hj hh => ?_⟩, ht⟩
    interval_cases j
    · have := (abs_lt.1 hh.1).2
      simp only [Nat.cast_zero, sub_zero] at this
      change (bandPoint _ _).re < 1 / 4 at this
      linarith
    · simp only [Nat.cast_one] at hh
      exact q3 hh

/-- A point on both parts is on the border of the first arm. -/
theorem bridge_border {p : ℂ × ℂ × ℝ} (hp : p ∈ crossBody) (h : p.1.re ≤ armCos)
    (hv : |p.2.1.arg| ≤ footHalf) (hq : (bridgeMap p).1.re ≤ 3 / 4) : |p.1.arg| = footHalf := by
  obtain ⟨-, -, hσ, hw, -⟩ := bridgeMap_spec hp h hv
  obtain ⟨⟨-, q2, -⟩, q4, -⟩ := band_spec hσ (footStep_spec hw).1
  obtain ⟨-, a0, a1, -⟩ := along_spec hp.1 h
  obtain ⟨f0, -, -, -⟩ := footHalf_pos
  rcases q4.1 (le_antisymm hq q2) with e | e
  · rw [a0.1 e, abs_of_pos f0]
  · rw [a1.1 e, abs_neg, abs_of_pos f0]

/-- Half the sum with one determines a number. -/
theorem eq_of_half {a b : ℝ} (h : (1 + a) / 2 = (1 + b) / 2) : a = b := by linarith

/-- The arm map is injective on its arm. -/
theorem armMap_inj {p p' : ℂ × ℂ × ℝ} (hp : p ∈ crossBody) (hp' : p' ∈ crossBody)
    (h : |p.1.arg| ≤ footHalf) (h' : |p'.1.arg| ≤ footHalf) (e : armMap p = armMap p') :
    p = p' := by
  obtain ⟨-, s1, -⟩ := armMap_spec hp h
  obtain ⟨-, s1', -⟩ := armMap_spec hp' h'
  set w := squareTurn (twist (direction p.1 p.2.1)) (across p.1 p.2.2) with hw
  set w' := squareTurn (twist (direction p'.1 p'.2.1)) (across p'.1 p'.2.2) with hw'
  obtain ⟨⟨r1, r2⟩, -⟩ := abs_of_side_le s1
  obtain ⟨⟨r1', r2'⟩, -⟩ := abs_of_side_le s1'
  obtain ⟨eU, es⟩ := (annulus_spec (norm_direction (u := p.1) hp.2.1)
    (s := (1 + w.re) / 2) ⟨by linarith, by linarith⟩).2.2 _ ((1 + w'.re) / 2)
    ⟨by linarith, by linarith⟩ (norm_direction (u := p'.1) hp'.2.1) (congrArg Prod.fst e)
  have ew : w = w' := Complex.ext (eq_of_half es) (eq_of_half (congrArg Prod.snd e))
  have ea : across p.1 p.2.2 = across p'.1 p'.2.2 := by
    have := congrArg (squareTurn (-twist (direction p.1 p.2.1))) ew
    rw [hw, hw', ← eU] at this
    simpa only [squareTurn_neg_squareTurn] using this
  have hu : p.1.arg = p'.1.arg :=
    (div_left_inj' footHalf_pos.1.ne').1 (congrArg re ea)
  have ht : p.2.2 = p'.2.2 := by
    have : 2 * p.2.2 - 1 = 2 * p'.2.2 - 1 := congrArg im ea
    linarith
  have hu' : p.1 = p'.1 := by rw [← exp_arg_of_norm hp.1, hu, exp_arg_of_norm hp'.1]
  refine Prod.ext hu' (Prod.ext ?_ ht)
  rw [direction, direction, hu] at eU
  exact mul_right_cancel₀ (exp_ne_zero _) eU

/-- The map is injective on the thickened cross. -/
theorem injOn_bodyMap : InjOn bodyMap crossBody := by
  have mixed : ∀ {p p' : ℂ × ℂ × ℝ}, p ∈ crossBody → p' ∈ crossBody → |p.1.arg| ≤ footHalf →
      p'.1.re ≤ armCos → |p'.2.1.arg| ≤ footHalf → armMap p = bridgeMap p' → p = p' :=
    fun {p p'} hp hp' h h1 h2 e => by
    have hq : (bridgeMap p').1.re ≤ 3 / 4 := by
      rw [← e]
      exact ((outer_le_one_iff _).1 (armMap_spec hp h).2.2.2.1).2
    have hb := bridge_border hp' h1 h2 hq
    exact armMap_inj hp hp' h hb.le (e.trans (armMap_eq_bridgeMap hp' hb h2).symm)
  intro p hp p' hp' e
  by_cases h : armCos ≤ p.1.re <;> by_cases h' : armCos ≤ p'.1.re
  · rw [bodyMap, bodyMap, if_pos h, if_pos h'] at e
    exact armMap_inj hp hp' ((armCos_le_iff hp.1).1.1 h) ((armCos_le_iff hp'.1).1.1 h') e
  · rw [bodyMap, bodyMap, if_pos h, if_neg h'] at e
    obtain ⟨a, b⟩ := crossBody_cases hp' h'
    exact mixed hp hp' ((armCos_le_iff hp.1).1.1 h) a b e
  · rw [bodyMap, bodyMap, if_neg h, if_pos h'] at e
    obtain ⟨a, b⟩ := crossBody_cases hp h
    exact (mixed hp' hp ((armCos_le_iff hp'.1).1.1 h') a b e.symm).symm
  · rw [bodyMap, bodyMap, if_neg h, if_neg h'] at e
    obtain ⟨a, b⟩ := crossBody_cases hp h
    obtain ⟨a', b'⟩ := crossBody_cases hp' h'
    obtain ⟨-, -, hσ, hw, -⟩ := bridgeMap_spec hp a b
    obtain ⟨-, -, hσ', hw', -⟩ := bridgeMap_spec hp' a' b'
    obtain ⟨eσ, es⟩ := bandPoint_inj hσ (footStep_spec hw).1 hσ' (footStep_spec hw').1
      (congrArg Prod.fst e)
    have ew : squareTurn (π * along p.1) (across p.2.1 p.2.2) =
        squareTurn (π * along p'.1) (across p'.2.1 p'.2.2) :=
      Complex.ext ((footStep_spec hw).2.2.2 _ hw' es) (eq_of_half (congrArg Prod.snd e))
    have ea : across p.2.1 p.2.2 = across p'.2.1 p'.2.2 := by
      have := congrArg (squareTurn (-(π * along p.1))) ew
      rw [← eσ] at this
      simpa only [squareTurn_neg_squareTurn] using this
    have hv : p.2.1.arg = p'.2.1.arg := (div_left_inj' footHalf_pos.1.ne').1 (congrArg re ea)
    have ht : p.2.2 = p'.2.2 := by
      have : 2 * p.2.2 - 1 = 2 * p'.2.2 - 1 := congrArg im ea
      linarith
    refine Prod.ext ?_ (Prod.ext ?_ ht)
    · rw [(along_spec hp.1 a).2.2.2, (along_spec hp'.1 a').2.2.2, eσ]
    · rw [← exp_arg_of_norm hp.2.1, hv, exp_arg_of_norm hp'.2.1]

/-- Every place across an arm and height in the square is reached. -/
theorem exists_across {w : ℂ} (hw : side w ≤ 1) :
    ∃ u, ∃ t ∈ Icc (0 : ℝ) 1, ‖u‖ = 1 ∧ |u.arg| ≤ footHalf ∧ across u t = w := by
  obtain ⟨h0, h1, -, -⟩ := footHalf_pos
  obtain ⟨⟨r1, r2⟩, i1, i2⟩ := abs_of_side_le hw
  have hb : |w.re * footHalf| ≤ footHalf := by
    rw [abs_mul, abs_of_pos h0]
    exact mul_le_of_le_one_left h0.le (abs_le.2 ⟨r1, r2⟩)
  have ha : (exp (((w.re * footHalf : ℝ) : ℂ) * I)).arg = w.re * footHalf :=
    arg_exp_small (by linarith [Real.pi_pos])
  refine ⟨exp (((w.re * footHalf : ℝ) : ℂ) * I), (1 + w.im) / 2, ⟨by linarith, by linarith⟩,
    norm_exp_ofReal_mul_I _, by rw [ha]; exact hb, ?_⟩
  rw [across, ha, mul_div_cancel_right₀ _ h0.ne']
  apply Complex.ext <;> ring

/-- The map fills the polygonal disc times the interval. -/
theorem exists_bodyMap_eq {x : ℂ × ℝ} (hx : x ∈ polyDisc 2 ×ˢ Icc (0 : ℝ) 1) :
    ∃ p ∈ crossBody, bodyMap p = x := by
  obtain ⟨q, h⟩ := x
  obtain ⟨⟨hq, hole⟩, hh⟩ := hx
  simp only at hq hole hh
  rcases le_or_gt q.re (3 / 4) with hr | hr
  · have hi : 1 ≤ inner q := not_lt.1 fun hlt =>
      hole 0 two_pos (by simpa using (inner_lt_one_iff q).1 hlt)
    obtain ⟨U, s, hs, hU, e⟩ := exists_annulusPoint hi ((outer_le_one_iff q).2 ⟨hq, hr⟩)
    set w' : ℂ := ⟨2 * s - 1, 2 * h - 1⟩ with hw'
    have hside : side w' ≤ 1 := max_le (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (abs_le.2 ⟨by linarith [hh.1], by linarith [hh.2]⟩)
    obtain ⟨u, t, ht, hu, hua, ea⟩ :=
      exists_across (w := squareTurn (-twist U) w') (by rwa [side_squareTurn])
    set v := U * exp (((-(footMid * (u.arg / footHalf)) : ℝ) : ℂ) * I) with hv
    have hvn : ‖v‖ = 1 := by rw [hv, norm_mul, hU, norm_exp_ofReal_mul_I, one_mul]
    have hd : direction u v = U := by
      rw [direction, hv, mul_assoc, ← exp_add]
      push_cast
      simp
    have hp : (u, v, t) ∈ crossBody := ⟨hu, hvn, ht, Or.inl ((armCos_le_iff hu).1.2 hua)⟩
    refine ⟨_, hp, ?_⟩
    rw [(bodyMap_eq hp).1 hua]
    have ew := squareTurn_neg_squareTurn (-twist U) w'
    rw [neg_neg] at ew
    simp only [armMap, hd, ea, ew]
    exact Prod.ext (by simp only [hw']; ring_nf; exact e) (by simp only [hw']; ring)
  · have hh' : 1 / 4 ≤ |q.im| ∨ 5 / 4 ≤ q.re := by
      by_contra hc
      push Not at hc
      refine hole 1 (by norm_num) ⟨abs_lt.2 ⟨?_, ?_⟩, hc.1⟩ <;> simp only [Nat.cast_one] <;>
        linarith [hc.2]
    obtain ⟨σ, hσ, s, hs, e⟩ := exists_bandPoint hq hr.le hh'
    obtain ⟨η, hη, eη⟩ := exists_footStep hs
    set w' : ℂ := ⟨η, 2 * h - 1⟩ with hw'
    have hside : side w' ≤ 1 := max_le (abs_le.2 hη)
      (abs_le.2 ⟨by linarith [hh.1], by linarith [hh.2]⟩)
    obtain ⟨v, t, ht, hv, hva, ea⟩ :=
      exists_across (w := squareTurn (-(π * σ)) w') (by rwa [side_squareTurn])
    obtain ⟨f0, f1, -, -⟩ := footHalf_pos
    set x := 2 * (π - footHalf) * σ - (π - footHalf) with hx
    have hxb : |x| ≤ π - footHalf := abs_le.2
      ⟨by nlinarith [hσ.1, Real.pi_pos], by nlinarith [hσ.2, Real.pi_pos]⟩
    set u := -exp ((x : ℂ) * I) with hu'
    have hu : ‖u‖ = 1 := by rw [hu', norm_neg, norm_exp_ofReal_mul_I]
    have hnu : (-u).arg = x := by rw [hu', neg_neg, arg_exp_small (by linarith)]
    have hure : u.re ≤ armCos := by
      refine not_lt.1 fun hlt => ?_
      have h2 := (armCos_le_iff hu).2.1 hlt
      have := abs_arg_neg hu
      rw [hnu] at this
      linarith
    have hal : along u = σ := by
      rw [along, hnu, hx]
      have : π - footHalf ≠ 0 := by linarith [Real.pi_pos]
      field_simp
      ring
    have hp : (u, v, t) ∈ crossBody := ⟨hu, hv, ht, Or.inr ((armCos_le_iff hv).1.2 hva)⟩
    refine ⟨_, hp, ?_⟩
    rw [(bodyMap_eq hp).2 hure hva]
    have ew := squareTurn_neg_squareTurn (-(π * σ)) w'
    rw [neg_neg] at ew
    simp only [bridgeMap, hal, ea, ew]
    exact Prod.ext (by simp only [hw', eη]; exact e) (by simp only [hw']; ring)

/-- The thickened cross is compact. -/
theorem isCompact_crossBody : IsCompact crossBody := by
  refine (((isCompact_sphere (0 : ℂ) 1).prod ((isCompact_sphere (0 : ℂ) 1).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))))).of_isClosed_subset ?_ fun p hp =>
      ⟨mem_sphere_zero_iff_norm.2 hp.1, mem_sphere_zero_iff_norm.2 hp.2.1, hp.2.2.1⟩
  simp only [crossBody, ofPred_and, ofPred_or]
  exact (isClosed_eq (by fun_prop) continuous_const).inter
    ((isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_Icc.preimage (by fun_prop)).inter
        ((isClosed_le continuous_const (by fun_prop)).union
          (isClosed_le continuous_const (by fun_prop)))))

/-- A unit number with argument at most `footHalf` is in the slit plane. -/
theorem mem_slitPlane_of_arm {u : ℂ} (hu : ‖u‖ = 1) (h : |u.arg| ≤ footHalf) : u ∈ slitPlane :=
  mem_slitPlane_iff_arg.2 ⟨fun e => by
    rw [e, abs_of_pos Real.pi_pos] at h
    linarith [footHalf_pos.2.1, Real.pi_pos], fun e => by simp [e] at hu⟩

/-- The point of the annulus and the height, from the direction and the place in the square. -/
def annulusHeight (x : ℂ × ℂ) : ℂ × ℝ :=
  (annulusPoint x.1 ((1 + (squareTurn (twist x.1) x.2).re) / 2),
    (1 + (squareTurn (twist x.1) x.2).im) / 2)

/-- It is continuous off the zero direction. -/
theorem continuousAt_annulusHeight {x : ℂ × ℂ} (hx : x.1 ≠ 0) :
    ContinuousAt annulusHeight x := by
  obtain ⟨o0, olt⟩ := outer_lt_inner hx
  have htw : Continuous fun x : ℂ × ℂ => squareTurn (twist x.1) x.2 := by
    have : Continuous twist := by unfold twist; fun_prop
    exact continuous_squareTurn.comp ((this.comp continuous_fst).prodMk continuous_snd)
  have hsA : Continuous fun x : ℂ × ℂ => (1 + (squareTurn (twist x.1) x.2).re) / 2 :=
    ((continuous_const.add (continuous_re.comp htw))).div_const _
  have hin : ContinuousAt (fun x : ℂ × ℂ => inner x.1) x :=
    ((show Continuous inner by unfold inner; exact continuous_const.mul continuous_side).comp
      continuous_fst).continuousAt
  have hout : ContinuousAt (fun x : ℂ × ℂ => outer x.1) x :=
    ((show Continuous outer by unfold outer; fun_prop).comp continuous_fst).continuousAt
  have hcoef := ((continuousAt_const (y := (1 : ℝ))).sub hsA.continuousAt).div hin
    (o0.trans olt).ne' |>.add (hsA.continuousAt.div hout o0.ne')
  exact ((continuous_ofReal.continuousAt.comp hcoef).mul continuousAt_fst).prodMk
    (((continuous_const.add (continuous_im.comp htw))).div_const _).continuousAt

/-- The argument of a coordinate is continuous where the coordinate is in the slit plane. -/
theorem continuousAt_arg_comp {f : ℂ × ℂ × ℝ → ℂ} (hf : Continuous f) {p : ℂ × ℂ × ℝ}
    (h : f p ∈ slitPlane) : ContinuousAt (fun q => (f q).arg) p :=
  ContinuousAt.comp (f := f) (continuousAt_arg h) hf.continuousAt

/-- The place across is continuous with the argument. -/
theorem continuousAt_across {f : ℂ × ℂ × ℝ → ℂ} {p : ℂ × ℂ × ℝ}
    (harg : ContinuousAt (fun q => (f q).arg) p) :
    ContinuousAt (fun q : ℂ × ℂ × ℝ => across (f q) q.2.2) p := by
  have h2 : ContinuousAt (fun q : ℂ × ℂ × ℝ => 2 * q.2.2 - 1) p := by fun_prop
  exact ContinuousAt.comp (g := fun x : ℝ × ℝ => (⟨x.1, x.2⟩ : ℂ))
    (f := fun q : ℂ × ℂ × ℝ => ((f q).arg / footHalf, 2 * q.2.2 - 1))
    (continuous_complex_mk continuous_fst continuous_snd).continuousAt
    ((harg.div_const _).prodMk h2)

/-- The arm map is continuous on its arm. -/
theorem continuousOn_armMap :
    ContinuousOn armMap (crossBody ∩ {p | armCos ≤ p.1.re}) := fun p hp => by
  have harg := continuousAt_arg_comp (f := fun q => q.1) continuous_fst
    (mem_slitPlane_of_arm hp.1.1 ((armCos_le_iff hp.1.1).1.1 hp.2))
  have hd : ContinuousAt (fun q : ℂ × ℂ × ℝ => direction q.1 q.2.1) p := by
    have hv : ContinuousAt (fun q : ℂ × ℂ × ℝ => q.2.1) p := by fun_prop
    have he : ContinuousAt (fun q : ℂ × ℂ × ℝ => ((footMid * (q.1.arg / footHalf) : ℝ) : ℂ)) p :=
      continuous_ofReal.continuousAt.comp (continuousAt_const.mul (harg.div_const _))
    exact hv.mul (continuous_exp.continuousAt.comp (he.mul continuousAt_const))
  refine ContinuousAt.continuousWithinAt (ContinuousAt.comp (g := annulusHeight)
    (f := fun q : ℂ × ℂ × ℝ => (direction q.1 q.2.1, across q.1 q.2.2))
    (continuousAt_annulusHeight fun e => ?_) (hd.prodMk (continuousAt_across harg)))
  simpa [show direction p.1 p.2.1 = 0 from e] using norm_direction (u := p.1) hp.1.2.1

/-- The bridge map is continuous on the other arm. -/
theorem continuousOn_bridgeMap :
    ContinuousOn bridgeMap
      (crossBody ∩ {p | p.1.re ≤ armCos ∧ armCos ≤ p.2.1.re}) := fun p hp => by
  obtain ⟨h0, h1, -, -⟩ := footHalf_pos
  have hv := (armCos_le_iff hp.1.2.1).1.1 hp.2.2
  have hu : -p.1 ∈ slitPlane := by
    refine mem_slitPlane_iff_arg.2 ⟨fun e => ?_, neg_ne_zero.2 fun e => by simpa [e] using hp.1.1⟩
    have h2 := abs_arg_neg hp.1.1
    rw [e, abs_of_pos Real.pi_pos] at h2
    have : p.1.arg = 0 := abs_eq_zero.1 (by linarith)
    exact not_lt.2 hp.2.1 ((armCos_le_iff hp.1.1).2.2 (by rw [this, abs_zero]; exact h0))
  have hargu := continuousAt_arg_comp (f := fun q => -q.1) continuous_fst.neg hu
  have hargv := continuousAt_arg_comp (f := fun q => q.2.1) (continuous_fst.comp continuous_snd)
    (mem_slitPlane_of_arm hp.1.2.1 hv)
  have hal : ContinuousAt (fun q : ℂ × ℂ × ℝ => along q.1) p :=
    (hargu.add continuousAt_const).div_const _
  have hw : ContinuousAt
      (fun q : ℂ × ℂ × ℝ => squareTurn (π * along q.1) (across q.2.1 q.2.2)) p :=
    ContinuousAt.comp (g := fun x : ℝ × ℂ => squareTurn x.1 x.2)
      (f := fun q : ℂ × ℂ × ℝ => (π * along q.1, across q.2.1 q.2.2))
      continuous_squareTurn.continuousAt
      ((continuousAt_const.mul hal).prodMk (continuousAt_across hargv))
  have hre : ContinuousAt
      (fun q : ℂ × ℂ × ℝ => (squareTurn (π * along q.1) (across q.2.1 q.2.2)).re) p :=
    continuous_re.continuousAt.comp hw
  have hwr := (bridgeMap_spec hp.1 hp.2.1 hv).2.2.2.1
  have hfs : ContinuousAt footStep (squareTurn (π * along p.1) (across p.2.1 p.2.2)).re := by
    obtain ⟨u1, u2⟩ := footAngle_mem hwr
    have hat : 0 < Real.arctan (1 / 3) := Real.arctan_pos.2 (by norm_num)
    have hcos : Real.cos (footMid + footHalf *
        (squareTurn (π * along p.1) (across p.2.1 p.2.2)).re) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
    exact ((continuousAt_const.mul (ContinuousAt.comp (g := Real.tan)
      (f := fun η => footMid + footHalf * η) (Real.continuousAt_tan.2 hcos) (by fun_prop))).sub
        continuousAt_const).div_const _
  have hfs' : ContinuousAt
      (fun q : ℂ × ℂ × ℝ => footStep (squareTurn (π * along q.1) (across q.2.1 q.2.2)).re) p :=
    ContinuousAt.comp (g := footStep)
      (f := fun q : ℂ × ℂ × ℝ => (squareTurn (π * along q.1) (across q.2.1 q.2.2)).re) hfs hre
  exact ContinuousAt.continuousWithinAt (ContinuousAt.prodMk
    (ContinuousAt.comp (g := fun x : ℝ × ℝ => bandPoint x.1 x.2)
      (f := fun q : ℂ × ℂ × ℝ =>
        (along q.1, footStep (squareTurn (π * along q.1) (across q.2.1 q.2.2)).re))
      continuous_bandPoint.continuousAt (hal.prodMk hfs'))
    ((continuousAt_const.add (continuous_im.continuousAt.comp hw)).div_const _))

/-- The map is continuous on the thickened cross. -/
theorem continuousOn_bodyMap : ContinuousOn bodyMap crossBody := by
  have hsplit : crossBody = (crossBody ∩ {p | armCos ≤ p.1.re}) ∪
      (crossBody ∩ {p | p.1.re ≤ armCos ∧ armCos ≤ p.2.1.re}) := by
    ext p
    constructor
    · intro hp
      by_cases h : armCos ≤ p.1.re
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, (not_le.1 h).le, hp.2.2.2.resolve_left h⟩
    · rintro (h | h) <;> exact h.1
  rw [hsplit]
  refine (continuousOn_armMap.congr fun p hp => if_pos hp.2).union_of_isClosed
    (continuousOn_bridgeMap.congr fun p hp =>
        (bodyMap_eq hp.1).2 hp.2.1 ((armCos_le_iff hp.1.2.1).1.1 hp.2.2)) ?_ ?_
  · exact isCompact_crossBody.isClosed.inter (isClosed_le continuous_const (by fun_prop))
  · rw [ofPred_and]
    exact isCompact_crossBody.isClosed.inter ((isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le continuous_const (by fun_prop)))

/-! ### Frontier to frontier -/

/-- The points of the cross over the frontier of the handlebody. -/
def IsOuter (p : ℂ × ℂ × ℝ) : Prop :=
  p.2.2 = 0 ∨ p.2.2 = 1 ∨ p.1.re ≤ armCos ∧ p.2.1.re ≤ armCos

/-- On the arm a point goes inside exactly when it is inside. -/
theorem armMap_interior {p : ℂ × ℂ × ℝ} (hp : p ∈ crossBody) (h : |p.1.arg| ≤ footHalf) :
    ((armMap p).1 ∈ frontier (polyDisc 2) ∨ (armMap p).2 = 0 ∨ (armMap p).2 = 1) ↔
      IsOuter p := by
  obtain ⟨hs, hs1, i1, o1, -, i2, o2⟩ := armMap_spec hp h
  obtain ⟨hac, hlt⟩ := side_across h hp.2.2.1
  have hmem : (armMap p).1 ∈ polyDisc 2 := by
    have := (bodyMap_mem hp).1
    rwa [(bodyMap_eq hp).1 h] at this
  obtain ⟨u, v, t⟩ := p
  obtain ⟨hu, hv, ht, hcross⟩ := hp
  simp only at *
  obtain ⟨f0, f1, -, -⟩ := footHalf_pos
  set U := direction u v with hU
  set w := squareTurn (twist U) (across u t) with hw
  set q := (armMap (u, v, t)).1 with hqdef
  have hq : q = annulusPoint U ((1 + w.re) / 2) := rfl
  have hh : (armMap (u, v, t)).2 = (1 + w.im) / 2 := rfl
  have hUn : ‖U‖ = 1 := norm_direction hv
  obtain ⟨⟨wr1, wr2⟩, -⟩ := abs_of_side_le hs1
  rw [mem_frontier_polyDisc, and_iff_right hmem, hh, interior_trapezoid, IsOuter]
  simp only [mem_ofPred_eq, Nat.cast_ofNat]
  constructor
  · intro hF
    by_contra hO
    push Not at hO
    obtain ⟨t0, t1, hcorner⟩ := hO
    have t0' : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm t0)
    have t1' : t < 1 := lt_of_le_of_ne ht.2 t1
    rcases h.lt_or_eq with hlt' | heq
    · -- inside the square across
      have hin : side w < 1 := hs ▸ hlt.2 ⟨hlt', t0', t1'⟩
      obtain ⟨hwr, hwi⟩ : |w.re| < 1 ∧ |w.im| < 1 :=
        ⟨(le_max_left _ _).trans_lt hin, (le_max_right _ _).trans_lt hin⟩
      rw [abs_lt] at hwr hwi
      have ho : outer q < 1 := o1.lt_of_ne fun e => by linarith [o2.1 e]
      have hi' : 1 < inner q := i1.lt_of_ne fun e => by linarith [i2.1 e.symm]
      simp only [outer, max_lt_iff] at ho
      obtain ⟨⟨p1, p2⟩, p3, p4⟩ := ho
      rcases hF with (hF | ⟨j, hj, hj1, hj2⟩) | hF | hF
      · exact hF ⟨by linarith, by linarith, by linarith, by linarith⟩
      · interval_cases j
        · simp only [Nat.cast_zero, sub_zero] at hj1
          have : side q ≤ 1 / 4 := max_le hj1 hj2
          simp only [inner] at hi'
          linarith
        · simp only [Nat.cast_one] at hj1
          linarith [(abs_le.1 hj1).1]
      · linarith
      · linarith
    · -- on an open foot
      have hv' : armCos < v.re :=
        hcorner (not_lt.1 fun h' => ((armCos_le_iff hu).2.1 h').ne heq)
      have hva : |v.arg| < footHalf := (armCos_le_iff hv).2.1 hv'
      have hp : (u, v, t) ∈ crossBody := ⟨hu, hv, ht, hcross⟩
      have e := armMap_eq_bridgeMap hp heq hva.le
      have hure : u.re ≤ armCos := not_lt.1 fun h' => ((armCos_le_iff hu).2.1 h').ne heq
      obtain ⟨hsb, hsb1, hσ, hwb, -⟩ := bridgeMap_spec hp hure hva.le
      simp only at hsb hsb1 hσ hwb
      obtain ⟨-, hltb⟩ := side_across hva.le ht
      have hin : side (squareTurn (π * along u) (across v t)) < 1 :=
        hsb ▸ hltb.2 ⟨hva, t0', t1'⟩
      obtain ⟨hwr, hwi⟩ : |(squareTurn (π * along u) (across v t)).re| < 1 ∧
          |(squareTurn (π * along u) (across v t)).im| < 1 :=
        ⟨(le_max_left _ _).trans_lt hin, (le_max_right _ _).trans_lt hin⟩
      rw [abs_lt] at hwr hwi
      obtain ⟨fs, f2, f3, -⟩ := footStep_spec hwb
      obtain ⟨⟨b1, b2, b3⟩, -, b5, b6⟩ := band_spec hσ fs
      have eq1 : q = bandPoint (along u) (footStep (squareTurn (π * along u) (across v t)).re) :=
        congrArg Prod.fst e
      have eq2 : (1 + w.im) / 2 = (1 + (squareTurn (π * along u) (across v t)).im) / 2 :=
        congrArg Prod.snd e
      rcases hF with (hF | ⟨j, hj, hj1, hj2⟩) | hF | hF
      · have := b5.1 (by rw [interior_trapezoid]; rw [eq1] at hF; simpa using hF)
        linarith [f3.1 this]
      · interval_cases j
        · simp only [Nat.cast_zero, sub_zero] at hj1
          rw [eq1] at hj1
          linarith [(abs_le.1 hj1).2]
        · simp only [Nat.cast_one] at hj1
          rw [eq1] at hj1 hj2
          linarith [f2.1 (b6.1 ⟨hj1, hj2⟩)]
      · linarith
      · linarith
  · intro hO
    by_contra hF
    push Not at hF
    obtain ⟨⟨⟨g1, g2, g3, g4⟩, hholes⟩, hh0, hh1⟩ := hF
    have hsmall : ∀ c : ℝ, |c| = 1 → w.im = c → False := fun c hc e => by
      rcases (abs_eq zero_le_one).1 hc with rfl | rfl
      · exact hh1 (by linarith)
      · exact hh0 (by linarith)
    have hne : ¬(w.re = -1) := fun e => by
      have hle : side q ≤ 1 / 4 := by
        have := i2.2 e
        simp only [inner] at this
        linarith
      have := hholes 0 two_pos (by simpa using (le_max_left _ _).trans hle)
      exact absurd ((le_max_right _ _).trans hle) (not_le.2 this)
    rcases (lt_or_eq_of_le wr2) with hr | hr
    · -- then the place across is inside
      have hin : side w < 1 := by
        refine max_lt (abs_lt.2 ⟨lt_of_le_of_ne wr1 (Ne.symm hne), hr⟩) ?_
        refine lt_of_le_of_ne ((le_max_right _ _).trans hs1) fun e => hsmall _ e rfl
      rw [hs, hlt] at hin
      rcases hO with e | e | ⟨e, -⟩
      · exact hin.2.1.ne' e
      · exact hin.2.2.ne e
      · exact not_lt.2 e ((armCos_le_iff hu).2.2 hin.1)
    · -- then the point is on an open foot
      have ho := o2.2 hr
      simp only [outer] at ho
      have hx : q.re = 3 / 4 := by
        by_contra hx
        have hx2 : 4 / 3 * q.re ≤ 1 := ho ▸ (le_max_right _ _).trans (le_max_left _ _)
        have : max (max (-4 / 9 * q.re) (4 / 3 * q.re))
            (max (4 / 9 * (q.re + 2 * q.im)) (4 / 9 * (q.re - 2 * q.im))) < 1 :=
          max_lt (max_lt (by linarith) (lt_of_le_of_ne hx2 fun e => hx (by linarith)))
            (max_lt (by linarith) (by linarith))
        exact this.ne ho
      have hy1 : 1 / 4 < |q.im| := hholes 1 (by norm_num) (by rw [hx]; norm_num)
      have hy2 : |q.im| < 3 / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
      rw [hr, show (1 + (1 : ℝ)) / 2 = 1 by norm_num] at hq
      set r : ℝ := (1 - 1) / inner U + 1 / outer U with hrdef
      have hqe : q = (r : ℂ) * U := hq
      have hrre : r * U.re = 3 / 4 := by rw [← hx, hqe, re_ofReal_mul]
      have hrim : r * |U.im| = |q.im| := by
        have hr0 : 0 ≤ r := by
          rw [hrdef, sub_self, zero_div, zero_add]
          exact (one_div_pos.2 (outer_lt_inner fun e => by simp [e] at hUn).1).le
        rw [hqe, im_ofReal_mul, abs_mul, abs_of_nonneg hr0]
      have hsq : U.re * U.re + U.im * U.im = 1 := by
        rw [← normSq_apply, normSq_eq_norm_sq, hUn, one_pow]
      have hr0 : 0 < r := by
        rw [hrdef, sub_self, zero_div, zero_add]
        exact one_div_pos.2 (outer_lt_inner fun e => by simp [e] at hUn).1
      have hre0 : 0 < U.re := pos_of_mul_pos_right (by rw [hrre]; norm_num) hr0.le
      have habs : U.re < 3 * |U.im| ∧ |U.im| < U.re := by
        constructor <;> nlinarith
      have him : 1 / 4 ≤ |U.im| := by nlinarith [abs_nonneg U.im, sq_abs U.im]
      -- the direction is an angle inside a foot
      set θ := Real.arctan (|U.im| / U.re) with hθ
      have hθ1 : Real.arctan (1 / 3) < θ := Real.arctan_strictMono (by
        rw [div_lt_div_iff₀ three_pos hre0]; linarith)
      have hθ2 : θ < π / 4 := by
        rw [← Real.arctan_one]
        exact Real.arctan_strictMono ((div_lt_one hre0).2 habs.2)
      have hcos : Real.cos θ = U.re ∧ Real.sin θ = |U.im| := by
        have hroot : √(1 + (|U.im| / U.re) ^ 2) = 1 / U.re := by
          rw [div_pow, sq_abs, show 1 + U.im ^ 2 / U.re ^ 2 = (1 / U.re) ^ 2 by
            field_simp; linarith, Real.sqrt_sq (by positivity)]
        rw [hθ, Real.cos_arctan, Real.sin_arctan, hroot]
        constructor <;> field_simp
      obtain ⟨k1, k2, k3, k4⟩ := footHalf_pos
      have ht01 : 0 < t ∧ t < 1 → ¬(t = 0 ∨ t = 1) := fun h => by
        rintro (e | e) <;> linarith [h.1, h.2]
      rcases le_total 0 U.im with hsgn | hsgn
      · rw [abs_of_nonneg hsgn] at him hcos
        have hsq0 : w = across u t := by
          rw [hw, twist_foot.1 him, squareTurn_zero]
        have hu1 : u.arg = footHalf := by
          have : u.arg / footHalf = 1 := (congrArg re hsq0.symm).trans hr
          rwa [div_eq_one_iff_eq k1.ne'] at this
        have hv1 : v = exp (((θ - footMid : ℝ) : ℂ) * I) := by
          have : U = v * exp ((footMid : ℂ) * I) := by
            rw [hU, direction, hu1, div_self k1.ne', mul_one]
          have e2 : U = exp ((θ : ℂ) * I) :=
            Complex.ext (by rw [exp_ofReal_mul_I_re, hcos.1])
              (by rw [exp_ofReal_mul_I_im, hcos.2])
          rw [ofReal_sub, sub_mul, exp_sub, ← e2, this, mul_div_assoc, div_self (exp_ne_zero _),
            mul_one]
        have hva : |v.arg| < footHalf := by
          rw [hv1, arg_exp_small (by rw [abs_lt]; constructor <;> linarith), abs_lt]
          constructor <;> linarith
        rcases hO with e | e | ⟨-, e⟩
        · exact hsmall (-1) (by norm_num) (by rw [hsq0, across, e]; norm_num)
        · exact hsmall 1 (by norm_num) (by rw [hsq0, across, e]; norm_num)
        · exact not_lt.2 e ((armCos_le_iff hv).2.2 hva)
      · rw [abs_of_nonpos hsgn] at him hcos
        have hsq0 : w = -across u t := by
          rw [hw, twist_foot.2 (by linarith), squareTurn_pi]
        have hu1 : u.arg = -footHalf := by
          have e1 : (-across u t).re = 1 := hsq0 ▸ hr
          simp only [neg_re, across] at e1
          field_simp at e1
          linarith
        have hv1 : v = exp (((footMid - θ : ℝ) : ℂ) * I) := by
          have : U = v * exp (((-footMid : ℝ) : ℂ) * I) := by
            rw [hU, direction, hu1, neg_div, div_self k1.ne', mul_neg, mul_one]
          have e2 : U = exp (((-θ : ℝ) : ℂ) * I) :=
            Complex.ext (by rw [exp_ofReal_mul_I_re, Real.cos_neg, hcos.1])
              (by rw [exp_ofReal_mul_I_im, Real.sin_neg, hcos.2, neg_neg])
          rw [show ((footMid - θ : ℝ) : ℂ) * I = ((-θ : ℝ) : ℂ) * I - ((-footMid : ℝ) : ℂ) * I by
            push_cast; ring, exp_sub, ← e2, this, mul_div_assoc, div_self (exp_ne_zero _), mul_one]
        have hva : |v.arg| < footHalf := by
          rw [hv1, arg_exp_small (by rw [abs_lt]; constructor <;> linarith), abs_lt]
          constructor <;> linarith
        rcases hO with e | e | ⟨-, e⟩
        · exact hsmall 1 (by norm_num) (by rw [hsq0, across, e]; norm_num)
        · exact hsmall (-1) (by norm_num) (by rw [hsq0, across, e]; norm_num)
        · exact not_lt.2 e ((armCos_le_iff hv).2.2 hva)

/-- On the other arm, off the first, a point goes inside exactly when it is inside. -/
theorem bridgeMap_interior {p : ℂ × ℂ × ℝ} (hp : p ∈ crossBody) (h : p.1.re ≤ armCos)
    (hv : |p.2.1.arg| ≤ footHalf) :
    ((bridgeMap p).1 ∈ frontier (polyDisc 2) ∨ (bridgeMap p).2 = 0 ∨ (bridgeMap p).2 = 1) ↔
      IsOuter p := by
  obtain ⟨hs, hs1, hσ, hw, -⟩ := bridgeMap_spec hp h hv
  obtain ⟨-, hlt⟩ := side_across hv hp.2.2.1
  have hmem : (bridgeMap p).1 ∈ polyDisc 2 := by
    have := (bodyMap_mem hp).1
    rwa [(bodyMap_eq hp).2 h hv] at this
  set w := squareTurn (π * along p.1) (across p.2.1 p.2.2) with hwdef
  obtain ⟨fs, f2, f3, -⟩ := footStep_spec hw
  obtain ⟨⟨b1, b2, b3⟩, -, b5, b6⟩ := band_spec hσ fs
  obtain ⟨-, wi1, wi2⟩ := abs_of_side_le hs1
  have hh : (bridgeMap p).2 = (1 + w.im) / 2 := rfl
  have hq : (bridgeMap p).1 = bandPoint (along p.1) (footStep w.re) := rfl
  have key : IsOuter p ↔ ¬side w < 1 := by
    rw [hs, hlt, IsOuter, ← (armCos_le_iff hp.2.1).2]
    obtain ⟨t0, t1⟩ := hp.2.2.1
    constructor
    · rintro (e | e | ⟨-, e⟩) ⟨u1, u2, u3⟩
      · exact u2.ne' e
      · exact u3.ne e
      · exact not_lt.2 e u1
    · intro hn
      by_contra hO
      push Not at hO
      exact hn ⟨hO.2.2 h, lt_of_le_of_ne t0 (Ne.symm hO.1), lt_of_le_of_ne t1 hO.2.1⟩
  rw [key, mem_frontier_polyDisc, and_iff_right hmem, hh, hq]
  have hside : side w < 1 ↔ -1 < w.re ∧ w.re < 1 ∧ -1 < w.im ∧ w.im < 1 := by
    rw [side, max_lt_iff, abs_lt, abs_lt, and_assoc]
  rw [hside]
  constructor
  · rintro ((hF | ⟨j, hj, hj1, hj2⟩) | hF | hF) ⟨u1, u2, u3, u4⟩
    · linarith [f3.1 (b5.1 hF)]
    · interval_cases j
      · simp only [Nat.cast_zero, sub_zero] at hj1
        linarith [(abs_le.1 hj1).2]
      · simp only [Nat.cast_one] at hj1
        linarith [f2.1 (b6.1 ⟨hj1, hj2⟩)]
    · linarith
    · linarith
  · intro hn
    by_contra hF
    push Not at hF
    obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hF
    refine hn ⟨lt_of_le_of_ne hw.1 (Ne.symm fun e => ?_), lt_of_le_of_ne hw.2 fun e => ?_,
      lt_of_le_of_ne wi1 (Ne.symm fun e => g3 (by linarith)),
      lt_of_le_of_ne wi2 fun e => g4 (by linarith)⟩
    · obtain ⟨c1, c2⟩ := b6.2 (f2.2 e)
      exact absurd c2 (not_le.2 (g2 1 (by norm_num) (by simpa using c1)))
    · exact b5.2 (f3.2 e) g1

/-- **The thickened cross is the handlebody of genus two**, its outer points going to the
frontier. -/
theorem exists_homeomorph_crossBody :
    ∃ f : crossBody ≃ₜ handlebody 2,
      ∀ p : crossBody, (f p : ℂ × ℝ) ∈ frontier (handlebody 2) ↔ IsOuter (p : ℂ × ℂ × ℝ) := by
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_polyDisc (g := 2) two_pos
  have hmem : ∀ p : crossBody, (Φ (bodyMap p.1).1, (bodyMap p.1).2) ∈ handlebody 2 := fun p =>
    ⟨(hΦ _).2 (bodyMap_mem p.2).1, (bodyMap_mem p.2).2⟩
  let F : crossBody → handlebody 2 := fun p => ⟨_, hmem p⟩
  have hinj : Function.Injective F := fun p p' e => by
    have e' := congrArg Subtype.val e
    exact Subtype.ext (injOn_bodyMap p.2 p'.2
      (Prod.ext (Φ.injective (congrArg Prod.fst e')) (congrArg Prod.snd e' :)))
  have hsurj : Function.Surjective F := fun x => by
    obtain ⟨p, hp, e⟩ := exists_bodyMap_eq (x := (Φ.symm x.1.1, x.1.2))
      ⟨(hΦ _).1 (by rw [Φ.apply_symm_apply]; exact x.2.1), x.2.2⟩
    exact ⟨⟨p, hp⟩, Subtype.ext (by simp [F, e])⟩
  have hc : Continuous F := by
    have := continuousOn_iff_continuous_domRestrict.1 continuousOn_bodyMap
    exact ((Φ.continuous.comp (continuous_fst.comp this)).prodMk
      (continuous_snd.comp this)).subtype_mk _
  have : CompactSpace crossBody := isCompact_iff_compactSpace.1 isCompact_crossBody
  refine ⟨hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hinj, hsurj⟩), fun p => ?_⟩
  change (Φ (bodyMap p.1).1, (bodyMap p.1).2) ∈ frontier (handlebody 2) ↔ _
  have hfr : ∀ q, Φ q ∈ frontier (discWithHoles 2) ↔ q ∈ frontier (polyDisc 2) := fun q => by
    rw [← mem_preimage, Φ.preimage_frontier, show Φ ⁻¹' discWithHoles 2 = polyDisc 2 from
      Set.ext hΦ]
  rw [frontier_handlebody]
  simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff, hfr, (hΦ _),
    (bodyMap_mem p.2).1, (bodyMap_mem p.2).2, true_and, and_true]
  rw [or_comm]
  by_cases h : armCos ≤ p.1.1.re
  · rw [(bodyMap_eq p.2).1 ((armCos_le_iff p.2.1).1.1 h)]
    exact armMap_interior p.2 ((armCos_le_iff p.2.1).1.1 h)
  · obtain ⟨a, b⟩ := crossBody_cases p.2 h
    rw [(bodyMap_eq p.2).2 a b]
    exact bridgeMap_interior p.2 a b

end BorderedFloer.PlanarBand
