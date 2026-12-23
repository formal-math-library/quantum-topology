/-
A map of space that carries the drawn modification of the other part of the library to the bigon.
-/
import Canon.Bridge.Proofs.CGP.State.ValueModification.Squash
import Canon.Lemmas.CGP.Modification.Shape
import Canon.Other.Proofs.Lemmas.Analysis.SwellStep
import Canon.Other.Proofs.QuantumInvariant.CGP.Extension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The model of a modification

The first construction draws a local modification in the box `[0, 3] × [-1, 1] × [0, 2]` by two
slices with one coupon each; `RibbonDiagramB.bigon` draws it in the cube. We give a map of space
which carries the first drawing onto the second: the height is halved, the depth is halved and
reversed, and at each height the horizontal coordinate is moved by an increasing map of the line
which carries the box onto `[0, 1]`, the axis of the first drawing to `1 / 2` and its legs to the
legs of the bigon.

## Main definitions

* `CGP.ModelBox.centre`, `CGP.ModelBox.halfWidth`: the middle of the two legs at each height and
  their distance from it.
* `CGP.ModelBox.horizontal`: the horizontal coordinate of the image.
* `CGP.ModelBox.map`: the map of space.
-/

open Set Canon Canon.SlicedTangle
open scoped ContDiff Real

noncomputable section

namespace CGP.ModelBox


/-- The space of the two drawings. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- How far the legs of the two coupons have swung out at the height `z` of the box. -/
def spread (z : ℝ) : ℝ :=
  swellStep (3 * z - 2) - swellStep (3 * z - 3)

/-- The axis of the drawing at the height `z` of the box. -/
def centre (z : ℝ) : ℝ :=
  1 - swellStep (3 * z) / 2 + spread z + swellStep (3 * z - 5) / 2

/-- The distance of the two legs from the axis at the height `z` of the box. -/
def halfWidth (z : ℝ) : ℝ :=
  1 / 12 + 5 * spread z / 12

/-- An odd increasing map of the line with `1 / 12 ↦ 1 / 8` and `1 / 4 ↦ 1 / 4`. -/
def stretch (v : ℝ) : ℝ :=
  v + Real.sin (4 * π * v) / (12 * Real.sqrt 3)

/-- The horizontal coordinate before it is brought into the cube. -/
def sheared (x z : ℝ) : ℝ :=
  1 / 2 + 8 * bigonWidth (z / 2) * stretch ((x - centre z) / (12 * halfWidth z))

/-- The horizontal coordinate brought into the open interval `(0, 1)`. -/
def narrowed (x z : ℝ) : ℝ :=
  squash (1 / 4) (3 / 4) (1 / 4) (sheared x z)

/-- The map of the line fixing `[1 / 4, 3 / 4]` with `a ↦ 0` and `b ↦ 1`, for `a < 1 / 4` and
`3 / 4 < b`. -/
def widen (a b y : ℝ) : ℝ :=
  y - a * Real.smoothTransition ((1 / 4 - y) / (1 / 4 - a)) +
    (1 - b) * Real.smoothTransition ((y - 3 / 4) / (b - 3 / 4))

/-- The horizontal coordinate of the image. -/
def horizontal (x z : ℝ) : ℝ :=
  widen (narrowed 0 z) (narrowed 3 z) (narrowed x z)

/-- The map of space, with values in the `ε`-neighbourhood of the cube. -/
def map (ε : ℝ) (p : E3) : ℝ × ℝ × ℝ :=
  (squash 0 1 ε (1 / 2 - p 1 / 2), squash 0 1 ε (horizontal (p 0) (p 2)),
    squash 0 1 ε (p 2 / 2))

/-! ### The steps -/

/-- The swell step takes values in the unit interval. -/
theorem swellStep_mem (u : ℝ) : swellStep u ∈ Icc (0 : ℝ) 1 := by
  rcases le_total u 0 with h | h
  · rw [swellStep_of_nonpos h]
    exact ⟨le_rfl, zero_le_one⟩
  rcases le_total 1 u with h1 | h1
  · rw [swellStep_of_one_le h1]
    exact ⟨zero_le_one, le_rfl⟩
  rw [swellStep_of_mem ⟨h, h1⟩, swell]
  exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The swell step reaches `1` only at the end of the unit interval. -/
theorem swellStep_lt_one {u : ℝ} (h : u < 1) : swellStep u < 1 := by
  rcases le_total u 0 with h0 | h0
  · rw [swellStep_of_nonpos h0]
    exact one_pos
  rw [swellStep_of_mem ⟨h0, h.le⟩, swell]
  refine Real.smoothTransition.lt_one_of_lt_one ?_
  have hc : Real.cos π < Real.cos (π * u) :=
    Real.strictAntiOn_cos ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      ⟨Real.pi_pos.le, le_rfl⟩ (by nlinarith [Real.pi_pos])
  rw [Real.cos_pi] at hc
  linarith

/-- The swell step is positive after the start of the unit interval. -/
theorem swellStep_pos {u : ℝ} (h : 0 < u) : 0 < swellStep u := by
  have := swellStep_lt_one (u := 1 - u) (by linarith)
  rw [swellStep_one_sub] at this
  linarith

/-! ### The axis and the legs -/

/-- The spread lies in the unit interval. -/
theorem spread_mem (z : ℝ) : spread z ∈ Icc (0 : ℝ) 1 := by
  unfold spread
  rcases le_total z 1 with h | h
  · rw [swellStep_of_nonpos (u := 3 * z - 3) (by linarith), sub_zero]
    exact swellStep_mem _
  · rw [swellStep_of_one_le (u := 3 * z - 2) (by linarith)]
    exact ⟨by linarith [(swellStep_mem (3 * z - 3)).2], by linarith [(swellStep_mem (3 * z - 3)).1]⟩

/-- The legs are full out only in the middle of the box. -/
theorem spread_lt_one {z : ℝ} (h : z ≠ 1) : spread z < 1 := by
  unfold spread
  rcases h.lt_or_gt with h | h
  · rw [swellStep_of_nonpos (u := 3 * z - 3) (by linarith), sub_zero]
    exact swellStep_lt_one (by linarith)
  · rw [swellStep_of_one_le (u := 3 * z - 2) (by linarith)]
    linarith [swellStep_pos (u := 3 * z - 3) (by linarith)]

/-- The distance of the legs from the axis is positive. -/
theorem halfWidth_pos (z : ℝ) : 0 < halfWidth z := by
  unfold halfWidth
  linarith [(spread_mem z).1]

/-- The axis stays between bounds given by the spread. -/
theorem centre_mem (z : ℝ) : centre z ∈ Icc (1 / 2 + spread z) (1 + spread z) := by
  unfold centre
  rcases le_total z (5 / 3) with h | h
  · rw [swellStep_of_nonpos (u := 3 * z - 5) (by linarith), zero_div, add_zero]
    exact ⟨by linarith [(swellStep_mem (3 * z)).2], by linarith [(swellStep_mem (3 * z)).1]⟩
  · rw [swellStep_of_one_le (u := 3 * z) (by linarith)]
    exact ⟨by linarith [(swellStep_mem (3 * z - 5)).1], by linarith [(swellStep_mem (3 * z - 5)).2]⟩

/-- Where the legs swing out the axis moves with them. -/
theorem spread_eq_zero_or (z : ℝ) : spread z = 0 ∨ centre z = 1 / 2 + spread z := by
  rcases le_total z (2 / 3) with h | h
  · left
    rw [spread, swellStep_of_nonpos (u := 3 * z - 2) (by linarith),
      swellStep_of_nonpos (u := 3 * z - 3) (by linarith), sub_zero]
  rcases le_total (4 / 3) z with h1 | h1
  · left
    rw [spread, swellStep_of_one_le (u := 3 * z - 2) (by linarith),
      swellStep_of_one_le (u := 3 * z - 3) (by linarith), sub_self]
  right
  rw [centre, swellStep_of_one_le (u := 3 * z) (by linarith),
    swellStep_of_nonpos (u := 3 * z - 5) (by linarith)]
  ring

/-- The spread is smooth. -/
theorem contDiff_spread : ContDiff ℝ ∞ spread :=
  (contDiff_swellStep.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).sub
    (contDiff_swellStep.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

/-- The axis is smooth. -/
theorem contDiff_centre : ContDiff ℝ ∞ centre :=
  (((contDiff_const.sub ((contDiff_swellStep.comp (contDiff_const.mul contDiff_id)).div_const
    2)).add contDiff_spread).add ((contDiff_swellStep.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).div_const 2))

/-- The distance of the legs from the axis is smooth. -/
theorem contDiff_halfWidth : ContDiff ℝ ∞ halfWidth :=
  contDiff_const.add ((contDiff_const.mul contDiff_spread).div_const 12)

/-- The half width of the bigon is smooth. -/
theorem contDiff_bigonWidth : ContDiff ℝ ∞ bigonWidth := by
  unfold bigonWidth
  have h := RibbonGraphB.contDiff_smoothStep (1 / 3 : ℝ) (2 / 3)
  exact ((contDiff_const.add ((h.comp ((contDiff_const.mul contDiff_id).sub
    contDiff_const)).div_const 8)).sub ((h.comp ((contDiff_const.mul contDiff_id).sub
      contDiff_const)).div_const 8))

/-! ### The stretch -/

/-- The map of the line is smooth. -/
theorem contDiff_stretch : ContDiff ℝ ∞ stretch :=
  contDiff_id.add ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _)

/-- The map of the line has positive derivative. -/
theorem deriv_stretch_pos (v : ℝ) : 0 < deriv stretch v := by
  have hd : HasDerivAt stretch
      (1 + Real.cos (4 * π * v) * (4 * π * 1) / (12 * Real.sqrt 3)) v :=
    (hasDerivAt_id v).add ((((hasDerivAt_id v).const_mul (4 * π)).sin).div_const _)
  rw [hd.deriv]
  have h3 : 1 < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hs : 4 * π < 12 * Real.sqrt 3 := by
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith [Real.pi_le_four]
  have hp : (0 : ℝ) < 12 * Real.sqrt 3 := by positivity
  have : -1 < Real.cos (4 * π * v) * (4 * π * 1) / (12 * Real.sqrt 3) := by
    rw [lt_div_iff₀ hp]
    nlinarith [Real.neg_one_le_cos (4 * π * v), Real.pi_pos]
  linarith

/-- The map of the line is increasing. -/
theorem strictMono_stretch : StrictMono stretch :=
  strictMono_of_deriv_pos deriv_stretch_pos

/-- The map of the line is odd. -/
theorem stretch_neg (v : ℝ) : stretch (-v) = -stretch v := by
  rw [stretch, stretch, show 4 * π * -v = -(4 * π * v) by ring, Real.sin_neg]
  ring

/-- The map of the line fixes `0`. -/
theorem stretch_zero : stretch 0 = 0 := by simp [stretch]

/-- The map of the line fixes `1 / 4`. -/
theorem stretch_quarter : stretch (1 / 4) = 1 / 4 := by
  rw [stretch, show 4 * π * (1 / 4) = π by ring, Real.sin_pi, zero_div, add_zero]

/-- The map of the line carries the ports of a coupon with two legs to those of the bigon. -/
theorem stretch_twelfth : stretch (1 / 12) = 1 / 8 := by
  rw [stretch, show 4 * π * (1 / 12) = π / 3 by ring, Real.sin_pi_div_three]
  field_simp
  ring

/-! ### The widening -/

variable {a b y : ℝ}

/-- The widening fixes the middle. -/
theorem widen_of_mem (ha : a < 1 / 4) (hb : 3 / 4 < b) (hy : y ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    widen a b y = y := by
  unfold widen
  rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith [hy.1]) (by linarith)),
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith [hy.2]) (by linarith))]
  ring

/-- The widening takes the left end to `0`. -/
theorem widen_left (ha : a < 1 / 4) (hb : 3 / 4 < b) : widen a b a = 0 := by
  unfold widen
  rw [div_self (by linarith : (1 : ℝ) / 4 - a ≠ 0), Real.smoothTransition.one,
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
  ring

/-- The widening takes the right end to `1`. -/
theorem widen_right (ha : a < 1 / 4) (hb : 3 / 4 < b) : widen a b b = 1 := by
  unfold widen
  rw [div_self (by linarith : b - (3 : ℝ) / 4 ≠ 0), Real.smoothTransition.one,
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
  ring

/-- The widening has derivative at least `1`. -/
theorem one_le_deriv_widen (ha : a ∈ Ioo (0 : ℝ) (1 / 4)) (hb : b ∈ Ioo (3 / 4 : ℝ) 1) (y : ℝ) :
    1 ≤ deriv (widen a b) y := by
  have ht : ∀ t, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t := fun t =>
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) t).hasDerivAt
  have h0 : ∀ t, 0 ≤ deriv Real.smoothTransition t := fun t =>
    Real.smoothTransition.monotone.deriv_nonneg
  have hd : HasDerivAt (widen a b)
      (1 - a * (deriv Real.smoothTransition ((1 / 4 - y) / (1 / 4 - a)) * (-1 / (1 / 4 - a))) +
        (1 - b) * (deriv Real.smoothTransition ((y - 3 / 4) / (b - 3 / 4)) *
          (1 / (b - 3 / 4)))) y :=
    ((hasDerivAt_id y).sub (((ht _).comp y (((hasDerivAt_id y).const_sub (1 / 4)).div_const
      (1 / 4 - a))).const_mul a)).add (((ht _).comp y (((hasDerivAt_id y).sub_const
        (3 / 4)).div_const (b - 3 / 4))).const_mul (1 - b))
  rw [hd.deriv]
  have e1 : a * (deriv Real.smoothTransition ((1 / 4 - y) / (1 / 4 - a)) * (-1 / (1 / 4 - a))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ha.1.le (mul_nonpos_of_nonneg_of_nonpos (h0 _)
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith [ha.2])))
  have e2 : 0 ≤ (1 - b) *
      (deriv Real.smoothTransition ((y - 3 / 4) / (b - 3 / 4)) * (1 / (b - 3 / 4))) :=
    mul_nonneg (by linarith [hb.2]) (mul_nonneg (h0 _) (div_nonneg zero_le_one
      (by linarith [hb.1])))
  linarith

/-! ### The horizontal coordinate -/

/-- The sheared coordinate is increasing. -/
theorem strictMono_sheared (z : ℝ) : StrictMono fun x => sheared x z := by
  intro x x' h
  have h8 : 0 < 8 * bigonWidth (z / 2) := by linarith [(bigonWidth_mem (z / 2)).1]
  have := strictMono_stretch (div_lt_div_of_pos_right (sub_lt_sub_right h (centre z))
    (by linarith [halfWidth_pos z] : 0 < 12 * halfWidth z))
  simp only [sheared]
  nlinarith

/-- The half width of the bigon at the middle height. -/
theorem bigonWidth_half : bigonWidth (1 / 2) = 1 / 4 := by
  rw [bigonWidth_of_le le_rfl, RibbonGraphB.smoothStep_of_ge (by norm_num) (by norm_num)]
  norm_num

/-- A point whose sheared offset is more than a quarter. -/
private theorem quarter_lt_mul (z v : ℝ) (hv : 1 / 4 ≤ v) (hz : v = 1 / 4 → z = 1) :
    1 / 4 < 8 * bigonWidth (z / 2) * stretch v := by
  rcases hv.eq_or_lt with h | h
  · obtain rfl := hz h.symm
    rw [← h, stretch_quarter, show (1 : ℝ) / 2 = 1 / 2 from rfl, bigonWidth_half]
    norm_num
  · have h1 := strictMono_stretch h
    rw [stretch_quarter] at h1
    nlinarith [(bigonWidth_mem (z / 2)).1]

/-- The left side of the box is left of the middle. -/
theorem sheared_zero_lt (z : ℝ) : sheared 0 z < 1 / 4 := by
  have hd := halfWidth_pos z
  have hσ := spread_mem z
  have hc := (centre_mem z).1
  have hv : 1 / 4 ≤ centre z / (12 * halfWidth z) := by
    rw [le_div_iff₀ (by linarith)]
    unfold halfWidth
    linarith [hσ.2]
  have := quarter_lt_mul z _ hv fun h => by
    by_contra hz
    have hs := spread_lt_one hz
    rw [div_eq_iff (by linarith)] at h
    unfold halfWidth at h
    linarith
  rw [sheared, zero_sub, neg_div, stretch_neg]
  linarith

/-- The right side of the box is right of the middle. -/
theorem lt_sheared_three (z : ℝ) : 3 / 4 < sheared 3 z := by
  have hd := halfWidth_pos z
  have hσ := spread_mem z
  have hv : 1 / 4 ≤ (3 - centre z) / (12 * halfWidth z) := by
    rw [le_div_iff₀ (by linarith)]
    unfold halfWidth
    rcases spread_eq_zero_or z with h0 | h0 <;> linarith [hσ.2, (centre_mem z).2]
  have := quarter_lt_mul z _ hv fun h => by
    by_contra hz
    have hs := spread_lt_one hz
    rw [div_eq_iff (by linarith)] at h
    unfold halfWidth at h
    rcases spread_eq_zero_or z with h0 | h0 <;> linarith [(centre_mem z).2]
  rw [sheared]
  linarith

/-- The narrowed coordinate of the left side. -/
theorem narrowed_zero_mem (z : ℝ) : narrowed 0 z ∈ Ioo (0 : ℝ) (1 / 4) := by
  refine ⟨?_, ?_⟩
  · have := (squash_mem (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4) (sheared 0 z)).1
    unfold narrowed
    linarith
  · have := strictMono_squash (by norm_num : (0 : ℝ) < 1 / 4) (1 / 4) (3 / 4) (sheared_zero_lt z)
    rwa [squash_of_mem (u := 1 / 4) (by norm_num) ⟨le_rfl, by norm_num⟩] at this

/-- The narrowed coordinate of the right side. -/
theorem narrowed_three_mem (z : ℝ) : narrowed 3 z ∈ Ioo (3 / 4 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · have := strictMono_squash (by norm_num : (0 : ℝ) < 1 / 4) (1 / 4) (3 / 4) (lt_sheared_three z)
    rwa [squash_of_mem (u := 3 / 4) (by norm_num) ⟨by norm_num, le_rfl⟩] at this
  · have := (squash_mem (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4) (sheared 3 z)).2
    unfold narrowed
    linarith

/-- The horizontal coordinate is increasing. -/
theorem strictMono_horizontal (z : ℝ) : StrictMono fun x => horizontal x z :=
  (strictMono_of_deriv_pos fun y =>
    one_pos.trans_le (one_le_deriv_widen (narrowed_zero_mem z) (narrowed_three_mem z) y)).comp
      ((strictMono_squash (by norm_num) _ _).comp (strictMono_sheared z))

/-- The left side of the box goes to `0`. -/
theorem horizontal_zero (z : ℝ) : horizontal 0 z = 0 :=
  widen_left (narrowed_zero_mem z).2 (narrowed_three_mem z).1

/-- The right side of the box goes to `1`. -/
theorem horizontal_three (z : ℝ) : horizontal 3 z = 1 :=
  widen_right (narrowed_zero_mem z).2 (narrowed_three_mem z).1

/-- Between the two sides of the middle the horizontal coordinate is the sheared one. -/
theorem horizontal_eq_sheared {x z : ℝ} (h : sheared x z ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    horizontal x z = sheared x z := by
  have hn : narrowed x z = sheared x z := squash_of_mem (by norm_num) h
  rw [horizontal, hn, widen_of_mem (narrowed_zero_mem z).2 (narrowed_three_mem z).1 h]

/-- The horizontal coordinate is smooth in both variables. -/
theorem contDiff_horizontal : ContDiff ℝ ∞ fun q : ℝ × ℝ => horizontal q.1 q.2 := by
  have hn : ContDiff ℝ ∞ fun q : ℝ × ℝ => narrowed q.1 q.2 :=
    (contDiff_squash _ _ _).comp (contDiff_const.add ((contDiff_const.mul
      (contDiff_bigonWidth.comp (contDiff_snd.div_const 2))).mul (contDiff_stretch.comp
        ((contDiff_fst.sub (contDiff_centre.comp contDiff_snd)).div
          (contDiff_const.mul (contDiff_halfWidth.comp contDiff_snd))
          fun q => (mul_pos (by norm_num : (0 : ℝ) < 12) (halfWidth_pos q.2)).ne'))))
  have hv : ∀ x : ℝ, ContDiff ℝ ∞ fun q : ℝ × ℝ => narrowed x q.2 := fun x =>
    hn.comp (f := fun q : ℝ × ℝ => ((x, q.2) : ℝ × ℝ)) (contDiff_const.prodMk contDiff_snd)
  exact (hn.sub ((hv 0).mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub hn).div (contDiff_const.sub (hv 0)) fun q =>
      (sub_pos.2 (narrowed_zero_mem q.2).2).ne')))).add
    ((contDiff_const.sub (hv 3)).mul (Real.smoothTransition.contDiff.comp
      ((hn.sub contDiff_const).div ((hv 3).sub contDiff_const) fun q =>
        (sub_pos.2 (narrowed_three_mem q.2).1).ne')))

/-- The derivative of the horizontal coordinate along the line is positive. -/
theorem deriv_horizontal_pos (x z : ℝ) : 0 < deriv (fun t => horizontal t z) x := by
  have h1 : HasDerivAt (fun t => (t - centre z) / (12 * halfWidth z)) (1 / (12 * halfWidth z)) x :=
    ((hasDerivAt_id x).sub_const _).div_const _
  have h2 : HasDerivAt (fun t => sheared t z) (8 * bigonWidth (z / 2) *
      (deriv stretch ((x - centre z) / (12 * halfWidth z)) * (1 / (12 * halfWidth z)))) x :=
    ((((contDiff_stretch.differentiable (by simp)) _).hasDerivAt.comp x h1).const_mul
      _).const_add _
  have h3 : HasDerivAt (fun t => narrowed t z)
      (deriv (squash (1 / 4) (3 / 4) (1 / 4)) (sheared x z) * (8 * bigonWidth (z / 2) *
        (deriv stretch ((x - centre z) / (12 * halfWidth z)) * (1 / (12 * halfWidth z))))) x :=
    ((contDiff_squash (1 / 4 : ℝ) (3 / 4) (1 / 4)).differentiable (by simp)
      (sheared x z)).hasDerivAt.comp x h2
  have hw : ContDiff ℝ ∞ (widen (narrowed 0 z) (narrowed 3 z)) :=
    (contDiff_id.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).div_const _)))).add (contDiff_const.mul
        (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))
  have h4 : HasDerivAt (fun t => horizontal t z) _ x :=
    ((hw.differentiable (by simp)) _).hasDerivAt.comp x h3
  rw [h4.deriv]
  refine mul_pos (one_pos.trans_le
      (one_le_deriv_widen (narrowed_zero_mem z) (narrowed_three_mem z) _))
    (mul_pos (deriv_squash_pos (by norm_num) _ _ _) (mul_pos ?_ (mul_pos (deriv_stretch_pos _)
      (one_div_pos.2 (by linarith [halfWidth_pos z])))))
  linarith [(bigonWidth_mem (z / 2)).1]

/-! ### The map of space -/

variable {ε : ℝ}

/-- The values of the map lie in the neighbourhood of the cube. -/
theorem map_mem (hε : 0 < ε) (p : E3) :
    map ε p ∈ Ioo (-ε) (1 + ε) ×ˢ (Ioo (-ε) (1 + ε) ×ˢ Ioo (-ε) (1 + ε)) := by
  have h := fun u => squash_mem hε zero_le_one u
  simp only [zero_sub] at h
  exact ⟨h _, h _, h _⟩

/-- The map is smooth. -/
theorem contDiff_map (ε : ℝ) : ContDiff ℝ ∞ (map ε) := by
  have hp : ∀ i, ContDiff ℝ ∞ fun p : E3 => p i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact ((contDiff_squash _ _ _).comp (contDiff_const.sub ((hp 1).div_const 2))).prodMk
    (((contDiff_squash _ _ _).comp
      (contDiff_horizontal.comp (f := fun p : E3 => ((p 0, p 2) : ℝ × ℝ))
        ((hp 0).prodMk (hp 2)))).prodMk ((contDiff_squash _ _ _).comp ((hp 2).div_const 2)))

/-- The map is injective. -/
theorem injective_map (hε : 0 < ε) : Function.Injective (map ε) := by
  intro p q h
  simp only [map, Prod.mk.injEq] at h
  have hs := (strictMono_squash hε 0 1).injective
  have h1 : p 1 = q 1 := by linarith [hs h.1]
  have h2 : p 2 = q 2 := by linarith [hs h.2.2]
  have h0 : horizontal (p 0) (q 2) = horizontal (q 0) (q 2) := by
    have := hs h.2.1
    rwa [h2] at this
  ext i
  fin_cases i
  exacts [(strictMono_horizontal (q 2)).injective h0, h1, h2]

/-- The cube is the image of the box. -/
theorem map_mem_Icc_iff (hε : 0 < ε) (p : E3) :
    map ε p ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ↔
      p ∈ ColouredTriple.modificationBox := by
  have hs : ∀ u, squash 0 1 ε u ∈ Icc (0 : ℝ) 1 ↔ u ∈ Icc (0 : ℝ) 1 := fun u => by
    have hm := strictMono_squash hε 0 1
    have h0 : squash 0 1 ε 0 = 0 := squash_of_mem hε ⟨le_rfl, zero_le_one⟩
    have h1 : squash 0 1 ε 1 = 1 := squash_of_mem hε ⟨zero_le_one, le_rfl⟩
    constructor
    · exact fun h => ⟨hm.le_iff_le.1 (h0.le.trans h.1), hm.le_iff_le.1 (h.2.trans h1.ge)⟩
    · exact fun h => by rwa [squash_of_mem hε h]
  have hh : horizontal (p 0) (p 2) ∈ Icc (0 : ℝ) 1 ↔ p 0 ∈ Icc (0 : ℝ) 3 := by
    have hm := strictMono_horizontal (p 2)
    have h := and_congr (hm.le_iff_le (a := (0 : ℝ)) (b := p 0))
      (hm.le_iff_le (a := p 0) (b := (3 : ℝ)))
    simpa [horizontal_zero, horizontal_three] using h
  simp only [map, mem_prod, hs, hh, mem_Icc, ColouredTriple.modificationBox, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩
    exact ⟨⟨c, d⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨c, d⟩, ⟨a, b⟩, e, f⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨c, d⟩, by linarith, by linarith⟩

/-- The horizontal coordinate covers the unit interval. -/
theorem exists_horizontal_eq (z : ℝ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ∃ x ∈ Icc (0 : ℝ) 3, horizontal x z = y := by
  have hc : Continuous fun x => horizontal x z :=
    contDiff_horizontal.continuous.comp (f := fun x : ℝ => ((x, z) : ℝ × ℝ))
      (continuous_id.prodMk continuous_const)
  exact intermediate_value_Icc (f := fun x => horizontal x z) (by norm_num : (0 : ℝ) ≤ 3)
    hc.continuousOn (show y ∈ Icc (horizontal 0 z) (horizontal 3 z) by
      rw [horizontal_zero, horizontal_three]; exact hy)

/-- The box goes onto the cube. -/
theorem image_modificationBox (hε : 0 < ε) :
    map ε '' ColouredTriple.modificationBox =
      Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  refine Subset.antisymm (image_subset_iff.2 fun p hp => (map_mem_Icc_iff hε p).2 hp) ?_
  rintro ⟨X, Y, Z⟩ ⟨hX, hY, hZ⟩
  obtain ⟨x, -, hx⟩ := exists_horizontal_eq (2 * Z) hY
  have he : map ε !₂[x, 1 - 2 * X, 2 * Z] = (X, Y, Z) := by
    simp only [map, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hx, show 1 / 2 - (1 - 2 * X) / 2 = X by ring, show 2 * Z / 2 = Z by ring,
      squash_of_mem hε hX, squash_of_mem hε hY, squash_of_mem hε hZ]
  exact ⟨_, (map_mem_Icc_iff hε _).1 (by rw [he]; exact ⟨hX, hY, hZ⟩), he⟩

/-- The three factors of the derivative of the map at a point are positive, and in the
coordinates of the image the derivative is triangular. -/
theorem exists_fderiv_map (hε : 0 < ε) (p : E3) :
    ∃ A B D S : ℝ, 0 < A ∧ 0 < B ∧ 0 < D ∧
      ∀ v : E3, fderiv ℝ (map ε) p v = (-(A * v 1), B * v 0 + S * v 2, D * v 2) := by
  have hp : ∀ i, HasFDerivAt (fun q : E3 => q i) (EuclideanSpace.proj (𝕜 := ℝ) i) p := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hq : ∀ u, HasDerivAt (squash 0 1 ε) (deriv (squash 0 1 ε) u) u := fun u =>
    ((contDiff_squash 0 1 ε).differentiable (by simp) u).hasDerivAt
  set H := fderiv ℝ (fun q : ℝ × ℝ => horizontal q.1 q.2) (p 0, p 2)
  have hH : HasFDerivAt (fun q : ℝ × ℝ => horizontal q.1 q.2) H (p 0, p 2) :=
    (contDiff_horizontal.differentiable (by simp) _).hasFDerivAt
  have hB : 0 < H (1, 0) := by
    have h : HasDerivAt (fun t => horizontal t (p 2)) (H (1, 0)) (p 0) :=
      HasFDerivAt.comp_hasDerivAt (f := fun t => ((t, p 2) : ℝ × ℝ)) (p 0) hH
        ((hasDerivAt_id (p 0)).prodMk (hasDerivAt_const (p 0) (p 2)))
    rw [← h.deriv]
    exact deriv_horizontal_pos _ _
  set a := deriv (squash 0 1 ε) (1 / 2 - p 1 / 2)
  set b := deriv (squash 0 1 ε) (horizontal (p 0) (p 2))
  set d := deriv (squash 0 1 ε) (p 2 / 2)
  have ha : 0 < a := deriv_squash_pos hε _ _ _
  have hb : 0 < b := deriv_squash_pos hε _ _ _
  have hd : 0 < d := deriv_squash_pos hε _ _ _
  refine ⟨a / 2, b * H (1, 0), d / 2, b * H (0, 1), by positivity, mul_pos hb hB, by positivity,
    fun v => ?_⟩
  have h1 : HasFDerivAt (fun q : E3 => squash 0 1 ε (1 / 2 - q 1 / 2))
      (a • (-((2 : ℝ)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)))) p :=
    HasDerivAt.comp_hasFDerivAt (f := fun q : E3 => 1 / 2 - q 1 / 2) p (hq _)
      (((hp 1).mul_const (2 : ℝ)⁻¹).const_sub (1 / 2))
  have hH' : HasFDerivAt (fun q : E3 => horizontal (q 0) (q 2))
      (H.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)))) p :=
    HasFDerivAt.comp (f := fun q : E3 => ((q 0, q 2) : ℝ × ℝ)) p hH ((hp 0).prodMk (hp 2))
  have h2 : HasFDerivAt (fun q : E3 => squash 0 1 ε (horizontal (q 0) (q 2)))
      (b • H.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)))) p :=
    HasDerivAt.comp_hasFDerivAt (f := fun q : E3 => horizontal (q 0) (q 2)) p (hq _) hH'
  have h3 : HasFDerivAt (fun q : E3 => squash 0 1 ε (q 2 / 2))
      (d • ((2 : ℝ)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) p :=
    HasDerivAt.comp_hasFDerivAt (f := fun q : E3 => q 2 / 2) p (hq _)
      ((hp 2).mul_const (2 : ℝ)⁻¹)
  have hm : HasFDerivAt (map ε) _ p := h1.prodMk (h2.prodMk h3)
  rw [hm.fderiv]
  have hl : H (v 0, v 2) = v 0 * H (1, 0) + v 2 * H (0, 1) := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    simp
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
    ring
  · simp [hl]
    ring
  · simp
    ring

end CGP.ModelBox

end
