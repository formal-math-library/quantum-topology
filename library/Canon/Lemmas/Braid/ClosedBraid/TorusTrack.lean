import Canon.Lemmas.Knot.TorusPoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A circle in the half-plane, run through at a variable speed

The stereographic image of the Clifford torus is the torus of revolution whose section by a
half-plane through the axis is the circle of the points at radius `1 / (√2 - u)` and height
`v / (√2 - u)`, for `(u, v)` on the unit circle. A strand of a torus knot runs through this
circle at constant angular speed. To read the braid of the torus knot the speed is changed by
a Möbius transformation of the unit circle, `w ↦ (w - a) / (1 - a w)` for a real `0 ≤ a < 1`,
which spreads a short arc around the top of the circle over its upper half.

## Main definitions

* `Braid.ClosedBraid.trackU a ψ`, `Braid.ClosedBraid.trackV a ψ`: the coordinates of the image
  of the point `(sin ψ, cos ψ)` of the unit circle.
* `Braid.ClosedBraid.trackRadius a ψ`, `Braid.ClosedBraid.trackHeight a ψ`: the radius and the
  height of the corresponding point of the half-plane.

## Main results

* `Braid.ClosedBraid.exists_int_of_track_eq`: the point of the half-plane determines `ψ` up to
  full turns.
* `Braid.ClosedBraid.strictMonoOn_trackRadius`, `Braid.ClosedBraid.strictAntiOn_trackRadius`,
  `Braid.ClosedBraid.trackHeight_nonneg`, `Braid.ClosedBraid.trackHeight_neg`: if
  `2 a = (1 + a²) cos δ`, the radius increases and the height is not negative for `ψ` from `-δ`
  to `δ`, and the radius decreases and the height is negative from `δ` to `2π - δ`.
-/

open scoped ContDiff

namespace Braid

namespace ClosedBraid

open Real

/-- The denominator `|1 - a e^{iψ}|² = 1 + a² - 2 a cos ψ` of the Möbius transformation. -/
noncomputable def trackDen (a ψ : ℝ) : ℝ :=
  1 + a ^ 2 - 2 * a * cos ψ

/-- The first coordinate of the image of the point `(sin ψ, cos ψ)` of the unit circle under
the Möbius transformation with the parameter `a`: for `a = 0` it is `sin ψ`. -/
noncomputable def trackU (a ψ : ℝ) : ℝ :=
  (1 - a ^ 2) * sin ψ / trackDen a ψ

/-- The second coordinate of the image of the point `(sin ψ, cos ψ)` of the unit circle under
the Möbius transformation with the parameter `a`: for `a = 0` it is `cos ψ`. -/
noncomputable def trackV (a ψ : ℝ) : ℝ :=
  ((1 + a ^ 2) * cos ψ - 2 * a) / trackDen a ψ

/-- The radius of the point of the half-plane with the parameters `a`, `ψ`. -/
noncomputable def trackRadius (a ψ : ℝ) : ℝ :=
  1 / (√2 - trackU a ψ)

/-- The height of the point of the half-plane with the parameters `a`, `ψ`. -/
noncomputable def trackHeight (a ψ : ℝ) : ℝ :=
  trackV a ψ / (√2 - trackU a ψ)

/-- The denominator of the Möbius transformation is positive. -/
theorem trackDen_pos {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (ψ : ℝ) : 0 < trackDen a ψ := by
  unfold trackDen
  nlinarith [cos_le_one ψ, mul_le_mul_of_nonneg_left (cos_le_one ψ) ha0, sq_nonneg (1 - a),
    mul_pos (sub_pos.2 ha1) (sub_pos.2 ha1)]

/-- For the parameter `0` the first coordinate is `sin ψ`. -/
theorem trackU_zero (ψ : ℝ) : trackU 0 ψ = sin ψ := by
  simp [trackU, trackDen]

/-- For the parameter `0` the second coordinate is `cos ψ`. -/
theorem trackV_zero (ψ : ℝ) : trackV 0 ψ = cos ψ := by
  simp [trackV, trackDen]

/-- The denominator does not change when `ψ` makes full turns. -/
theorem trackDen_add_int_mul_two_pi (a ψ : ℝ) (m : ℤ) :
    trackDen a (ψ + m * (2 * π)) = trackDen a ψ := by
  unfold trackDen
  rw [cos_add_int_mul_two_pi]

/-- The first coordinate does not change when `ψ` makes full turns. -/
theorem trackU_add_int_mul_two_pi (a ψ : ℝ) (m : ℤ) :
    trackU a (ψ + m * (2 * π)) = trackU a ψ := by
  unfold trackU
  rw [trackDen_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- The second coordinate does not change when `ψ` makes full turns. -/
theorem trackV_add_int_mul_two_pi (a ψ : ℝ) (m : ℤ) :
    trackV a (ψ + m * (2 * π)) = trackV a ψ := by
  unfold trackV
  rw [trackDen_add_int_mul_two_pi, cos_add_int_mul_two_pi]

/-- The radius does not change when `ψ` makes full turns. -/
theorem trackRadius_add_int_mul_two_pi (a ψ : ℝ) (m : ℤ) :
    trackRadius a (ψ + m * (2 * π)) = trackRadius a ψ := by
  unfold trackRadius
  rw [trackU_add_int_mul_two_pi]

/-- The height does not change when `ψ` makes full turns. -/
theorem trackHeight_add_int_mul_two_pi (a ψ : ℝ) (m : ℤ) :
    trackHeight a (ψ + m * (2 * π)) = trackHeight a ψ := by
  unfold trackHeight
  rw [trackU_add_int_mul_two_pi, trackV_add_int_mul_two_pi]

/-- The image of a point of the unit circle is on the unit circle. -/
theorem trackU_sq_add_trackV_sq {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (ψ : ℝ) :
    trackU a ψ ^ 2 + trackV a ψ ^ 2 = 1 := by
  have hD := (trackDen_pos ha0 ha1 ψ).ne'
  unfold trackU trackV
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hD)]
  unfold trackDen
  linear_combination (1 - a ^ 2) ^ 2 * sin_sq_add_cos_sq ψ

/-- The denominator `√2 - u` of the radius and of the height is positive. -/
theorem sqrt_two_sub_trackU_pos {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (ψ : ℝ) :
    0 < √2 - trackU a ψ := by
  have h1 := trackU_sq_add_trackV_sq ha0 ha1 ψ
  have h2 : trackU a ψ ≤ 1 := by nlinarith [sq_nonneg (trackV a ψ), sq_nonneg (trackU a ψ - 1)]
  have h3 : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- The radius is positive: the circle does not meet the axis. -/
theorem trackRadius_pos {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (ψ : ℝ) : 0 < trackRadius a ψ :=
  one_div_pos.2 (sqrt_two_sub_trackU_pos ha0 ha1 ψ)

/-- The point of the half-plane determines the angle up to full turns. -/
theorem exists_int_of_track_eq {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {ψ ψ' : ℝ}
    (hr : trackRadius a ψ = trackRadius a ψ') (hz : trackHeight a ψ = trackHeight a ψ') :
    ∃ m : ℤ, ψ - ψ' = m * (2 * π) := by
  have hp := sqrt_two_sub_trackU_pos ha0 ha1 ψ
  have hp' := sqrt_two_sub_trackU_pos ha0 ha1 ψ'
  have hD := trackDen_pos ha0 ha1 ψ
  have hD' := trackDen_pos ha0 ha1 ψ'
  have ha2 : 0 < 1 - a ^ 2 := by nlinarith
  have hU : trackU a ψ = trackU a ψ' := by
    unfold trackRadius at hr
    rw [div_eq_div_iff hp.ne' hp'.ne'] at hr
    linarith
  have hV : trackV a ψ = trackV a ψ' := by
    unfold trackHeight at hz
    rw [hU, div_left_inj' hp'.ne'] at hz
    exact hz
  have hc : cos ψ = cos ψ' := by
    unfold trackV at hV
    rw [div_eq_div_iff hD.ne' hD'.ne'] at hV
    unfold trackDen at hV
    have h1 : (1 - a ^ 2) ^ 2 * (cos ψ - cos ψ') = 0 := by linear_combination hV
    have h2 : cos ψ - cos ψ' = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h (pow_ne_zero 2 ha2.ne')
      · exact h
    linarith
  have hDD : trackDen a ψ = trackDen a ψ' := by
    unfold trackDen
    rw [hc]
  have hs : sin ψ = sin ψ' := by
    unfold trackU at hU
    rw [hDD, div_left_inj' hD'.ne'] at hU
    exact mul_left_cancel₀ ha2.ne' hU
  exact Knot.cos_sin_eq_iff.1 ⟨hc, hs⟩

/-- The difference of the first coordinates at two angles `m - h` and `m + h`. -/
theorem trackU_add_sub_trackU_sub {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (m h : ℝ) :
    trackU a (m + h) - trackU a (m - h) =
      2 * (1 - a ^ 2) * sin h * ((1 + a ^ 2) * cos m - 2 * a * cos h) /
        (trackDen a (m + h) * trackDen a (m - h)) := by
  have hD := (trackDen_pos ha0 ha1 (m + h)).ne'
  have hD' := (trackDen_pos ha0 ha1 (m - h)).ne'
  unfold trackU
  rw [div_sub_div _ _ hD hD']
  congr 1
  unfold trackDen
  rw [sin_add, sin_sub, cos_add, cos_sub]
  linear_combination (-4 * a * (1 - a ^ 2) * sin h * cos h) * sin_sq_add_cos_sq m

/-- The cosine is at most `cos c` between `c` and `2π - c`. -/
theorem cos_le_cos_of_mem_arc {c x : ℝ} (hc0 : 0 ≤ c) (h1 : c ≤ x) (h2 : x ≤ 2 * π - c) :
    cos x ≤ cos c := by
  rcases le_total x π with hx | hx
  · exact cos_le_cos_of_nonneg_of_le_pi hc0 hx h1
  · rw [← cos_two_pi_sub x]
    exact cos_le_cos_of_nonneg_of_le_pi hc0 (by linarith) (by linarith)

/-- The cosine is less than `cos c` strictly between `c` and `2π - c`. -/
theorem cos_lt_cos_of_mem_arc {c x : ℝ} (hc0 : 0 ≤ c) (h1 : c < x) (h2 : x < 2 * π - c) :
    cos x < cos c := by
  rcases le_total x π with hx | hx
  · exact cos_lt_cos_of_nonneg_of_le_pi hc0 hx h1
  · rw [← cos_two_pi_sub x]
    exact cos_lt_cos_of_nonneg_of_le_pi hc0 (by linarith) (by linarith)

section Arcs

variable {a δ : ℝ}

/-- On the arc from `-δ` to `δ` the second coordinate is not negative. -/
theorem trackV_nonneg (ha0 : 0 ≤ a) (ha1 : a < 1) (hδπ : δ ≤ π)
    (haδ : 2 * a = (1 + a ^ 2) * cos δ) {ψ : ℝ} (hψ : |ψ| ≤ δ) : 0 ≤ trackV a ψ := by
  have h1 : cos δ ≤ cos ψ := by
    rw [← cos_abs ψ]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg ψ) hδπ hψ
  unfold trackV
  refine div_nonneg ?_ (trackDen_pos ha0 ha1 ψ).le
  nlinarith [sq_nonneg a]

/-- On the open arc from `δ` to `2π - δ` the second coordinate is negative. -/
theorem trackV_neg (ha0 : 0 ≤ a) (ha1 : a < 1) (hδ0 : 0 ≤ δ)
    (haδ : 2 * a = (1 + a ^ 2) * cos δ) {ψ : ℝ} (h1 : δ < ψ) (h2 : ψ < 2 * π - δ) :
    trackV a ψ < 0 := by
  have h3 := cos_lt_cos_of_mem_arc hδ0 h1 h2
  unfold trackV
  refine div_neg_of_neg_of_pos ?_ (trackDen_pos ha0 ha1 ψ)
  nlinarith [sq_nonneg a]

/-- On the arc from `-δ` to `δ` the first coordinate increases. -/
theorem strictMonoOn_trackU (ha0 : 0 ≤ a) (ha1 : a < 1) (hδπ : δ < π)
    (haδ : 2 * a = (1 + a ^ 2) * cos δ) : StrictMonoOn (trackU a) (Set.Icc (-δ) δ) := by
  intro x hx y hy hxy
  have hm : |(x + y) / 2| < δ := by
    rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hh0 : 0 < (y - x) / 2 := by linarith
  have hhπ : (y - x) / 2 < π := by linarith [hx.1, hy.2]
  have hsin : 0 < sin ((y - x) / 2) := sin_pos_of_pos_of_lt_pi hh0 hhπ
  have hcos : cos δ < cos ((x + y) / 2) := by
    rw [← cos_abs ((x + y) / 2)]
    exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hδπ.le hm
  have key := trackU_add_sub_trackU_sub ha0 ha1 ((x + y) / 2) ((y - x) / 2)
  rw [show (x + y) / 2 + (y - x) / 2 = y by ring, show (x + y) / 2 - (y - x) / 2 = x by ring]
    at key
  have ha2 : 0 < 1 - a ^ 2 := by nlinarith
  have hfac : 0 < (1 + a ^ 2) * cos ((x + y) / 2) - 2 * a * cos ((y - x) / 2) := by
    have h1 : 2 * a * cos ((y - x) / 2) ≤ 2 * a :=
      mul_le_of_le_one_right (by linarith) (cos_le_one _)
    nlinarith [sq_nonneg a]
  have hpos : 0 < trackU a y - trackU a x := by
    rw [key]
    exact div_pos (mul_pos (mul_pos (mul_pos two_pos ha2) hsin) hfac)
      (mul_pos (trackDen_pos ha0 ha1 y) (trackDen_pos ha0 ha1 x))
  linarith

/-- On the arc from `δ` to `2π - δ` the first coordinate decreases. -/
theorem strictAntiOn_trackU (ha0 : 0 ≤ a) (ha1 : a < 1) (hδ0 : 0 < δ) (hδπ : δ < π)
    (haδ : 2 * a = (1 + a ^ 2) * cos δ) :
    StrictAntiOn (trackU a) (Set.Icc δ (2 * π - δ)) := by
  intro x hx y hy hxy
  have hh0 : 0 < (y - x) / 2 := by linarith
  have hhπ : (y - x) / 2 < π := by linarith [hx.1, hy.2]
  have hsin : 0 < sin ((y - x) / 2) := sin_pos_of_pos_of_lt_pi hh0 hhπ
  have hcos : cos ((x + y) / 2) ≤ cos (δ + (y - x) / 2) :=
    cos_le_cos_of_mem_arc (by linarith) (by linarith [hx.1]) (by linarith [hy.2])
  have hsδ : 0 < sin δ := sin_pos_of_pos_of_lt_pi hδ0 hδπ
  rw [cos_add] at hcos
  have key := trackU_add_sub_trackU_sub ha0 ha1 ((x + y) / 2) ((y - x) / 2)
  rw [show (x + y) / 2 + (y - x) / 2 = y by ring, show (x + y) / 2 - (y - x) / 2 = x by ring]
    at key
  have ha2 : 0 < 1 - a ^ 2 := by nlinarith
  have hfac : (1 + a ^ 2) * cos ((x + y) / 2) - 2 * a * cos ((y - x) / 2) < 0 := by
    rw [haδ]
    have h1 : cos ((x + y) / 2) < cos δ * cos ((y - x) / 2) := by
      nlinarith [mul_pos hsδ hsin]
    nlinarith [sq_nonneg a]
  have hneg : trackU a y - trackU a x < 0 := by
    rw [key]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos (mul_pos two_pos ha2) hsin) hfac)
      (mul_pos (trackDen_pos ha0 ha1 y) (trackDen_pos ha0 ha1 x))
  linarith

/-- The radius increases with the first coordinate. -/
theorem trackRadius_lt_of_trackU_lt (ha0 : 0 ≤ a) (ha1 : a < 1) {ψ ψ' : ℝ}
    (h : trackU a ψ < trackU a ψ') : trackRadius a ψ < trackRadius a ψ' :=
  one_div_lt_one_div_of_lt (sqrt_two_sub_trackU_pos ha0 ha1 ψ') (by linarith)

/-- On the arc from `-δ` to `δ` the radius increases. -/
theorem strictMonoOn_trackRadius (ha0 : 0 ≤ a) (ha1 : a < 1) (hδπ : δ < π)
    (haδ : 2 * a = (1 + a ^ 2) * cos δ) : StrictMonoOn (trackRadius a) (Set.Icc (-δ) δ) :=
  fun _ hx _ hy hxy =>
    trackRadius_lt_of_trackU_lt ha0 ha1 (strictMonoOn_trackU ha0 ha1 hδπ haδ hx hy hxy)

/-- On the arc from `δ` to `2π - δ` the radius decreases. -/
theorem strictAntiOn_trackRadius (ha0 : 0 ≤ a) (ha1 : a < 1) (hδ0 : 0 < δ) (hδπ : δ < π)
    (haδ : 2 * a = (1 + a ^ 2) * cos δ) :
    StrictAntiOn (trackRadius a) (Set.Icc δ (2 * π - δ)) :=
  fun _ hx _ hy hxy =>
    trackRadius_lt_of_trackU_lt ha0 ha1 (strictAntiOn_trackU ha0 ha1 hδ0 hδπ haδ hx hy hxy)

/-- On the arc from `-δ` to `δ` the height is not negative. -/
theorem trackHeight_nonneg (ha0 : 0 ≤ a) (ha1 : a < 1) (hδπ : δ ≤ π)
    (haδ : 2 * a = (1 + a ^ 2) * cos δ) {ψ : ℝ} (hψ : |ψ| ≤ δ) : 0 ≤ trackHeight a ψ :=
  div_nonneg (trackV_nonneg ha0 ha1 hδπ haδ hψ) (sqrt_two_sub_trackU_pos ha0 ha1 ψ).le

/-- On the open arc from `δ` to `2π - δ` the height is negative. -/
theorem trackHeight_neg (ha0 : 0 ≤ a) (ha1 : a < 1) (hδ0 : 0 ≤ δ)
    (haδ : 2 * a = (1 + a ^ 2) * cos δ) {ψ : ℝ} (h1 : δ < ψ) (h2 : ψ < 2 * π - δ) :
    trackHeight a ψ < 0 :=
  div_neg_of_neg_of_pos (trackV_neg ha0 ha1 hδ0 haδ h1 h2) (sqrt_two_sub_trackU_pos ha0 ha1 ψ)

end Arcs

/-- The parameter of the Möbius transformation that spreads the arc from `-δ` to `δ` over the
upper half of the circle. -/
noncomputable def trackParam (δ : ℝ) : ℝ :=
  cos δ / (1 + sin δ)

/-- The parameter that spreads an arc of half-width at most a quarter of a turn is not
negative. -/
theorem trackParam_nonneg {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ π / 2) : 0 ≤ trackParam δ :=
  div_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩)
    (by linarith [sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)])

/-- The parameter that spreads an arc of positive half-width is less than `1`. -/
theorem trackParam_lt_one {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ π / 2) : trackParam δ < 1 := by
  have hs : 0 < sin δ := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  unfold trackParam
  rw [div_lt_one (by linarith)]
  linarith [cos_le_one δ]

/-- The parameter `a` that spreads the arc of half-width `δ` satisfies
`2 a = (1 + a²) cos δ`. -/
theorem two_mul_trackParam {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ π / 2) :
    2 * trackParam δ = (1 + trackParam δ ^ 2) * cos δ := by
  have hs : 0 ≤ sin δ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  have hne : (1 + sin δ) ≠ 0 := by linarith
  unfold trackParam
  field_simp
  linear_combination (-cos δ) * sin_sq_add_cos_sq δ

/-! ### Smoothness -/

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}

/-- The first coordinate is smooth in smooth parameters. -/
theorem contDiff_trackU (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x, f x < 1) : ContDiff ℝ ∞ fun x => trackU (f x) (g x) := by
  unfold trackU trackDen
  exact ContDiff.div (by fun_prop) (by fun_prop) fun x => (trackDen_pos (h0 x) (h1 x) (g x)).ne'

/-- The second coordinate is smooth in smooth parameters. -/
theorem contDiff_trackV (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x, f x < 1) : ContDiff ℝ ∞ fun x => trackV (f x) (g x) := by
  unfold trackV trackDen
  exact ContDiff.div (by fun_prop) (by fun_prop) fun x => (trackDen_pos (h0 x) (h1 x) (g x)).ne'

/-- The radius depends smoothly on the parameters. -/
theorem contDiff_trackRadius (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x, f x < 1) : ContDiff ℝ ∞ fun x => trackRadius (f x) (g x) := by
  unfold trackRadius
  exact ContDiff.div contDiff_const (contDiff_const.sub (contDiff_trackU hf hg h0 h1))
    fun x => (sqrt_two_sub_trackU_pos (h0 x) (h1 x) (g x)).ne'

/-- The height depends smoothly on the parameters. -/
theorem contDiff_trackHeight (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x, f x < 1) : ContDiff ℝ ∞ fun x => trackHeight (f x) (g x) := by
  unfold trackHeight
  exact ContDiff.div (contDiff_trackV hf hg h0 h1)
    (contDiff_const.sub (contDiff_trackU hf hg h0 h1))
    fun x => (sqrt_two_sub_trackU_pos (h0 x) (h1 x) (g x)).ne'

end Smooth

end ClosedBraid

end Braid
