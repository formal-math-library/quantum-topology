/-
The unrolling of a punctured disc onto a periodic strip, and the three leaf maps of the
Y-clasper of the 3-torus in the model space.
-/
import Canon.Clasper.Graph
import Canon.Lemmas.Clasper.LeafLoops
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Unrolling an annulus

The leaves of a graph clasper are annuli.  To make a leaf run around a closed geodesic of a flat
torus, its star chart is taken from the universal cover: the punctured plane is unrolled onto a
strip.  In polar coordinates `ζ = r e^{iθ}`, `-π < θ ≤ π`, the unrolling is

`unroll ζ = 14 i · turn θ + r e^{i · bend θ}`,

where `bend θ = θ · cutoff θ` and `turn θ = θ - bend θ`, for a smooth cutoff which is `1` for
`cos θ ≥ 11/20` and `0` for `cos θ ≤ 1/2`.  So `unroll` is the identity on the sector
`Re ζ ≥ (11/20) |ζ|`, which contains the box around the band of the leaf, and it is
`ζ ↦ |ζ| + 14 i arg ζ` on the part `Re ζ ≤ |ζ| / 2`: there the rays from the origin become
horizontal lines, and crossing the negative real axis the value jumps by the period `28 π i`.
Modulo this period the unrolling is injective on the part `Re (unroll ζ) ≤ 7/2` of the punctured
plane, and it is a local diffeomorphism on the punctured disc of radius `7`.

The three leaf maps into the model space `ℝ × ℂ` of the node are built from it:

* `leafP` (slot `0`): the unrolled annulus, lowered by `3` away from the band;
* `leafV` (slot `1`): the flat annulus, made into a helicoidal ramp which rises by `16` in one
  turn;
* `leafS` (slot `2`): the unrolled annulus.

On the sector `Re ζ ≥ (11/20) |ζ|` each of them is the chart `slotRot k ∘ stdFlip false` of the
flat Y-clasper.
-/

open scoped ContDiff

noncomputable section

namespace Clasper.TorusY

/-- The angular cutoff: `1` where `cos θ ≥ 11/20` and `0` where `cos θ ≤ 1/2`. -/
def cutoff (θ : ℝ) : ℝ := Real.smoothTransition (20 * Real.cos θ - 10)

/-- The bent angle `θ · cutoff θ`: the angle itself near `0`, and `0` away from it. -/
def bend (θ : ℝ) : ℝ := θ * cutoff θ

/-- The part `θ - bend θ` of the angle that is unrolled. -/
def turn (θ : ℝ) : ℝ := θ - bend θ

/-- The unrolling `ζ ↦ 14 i · turn θ + |ζ| e^{i · bend θ}`, `θ = arg ζ`, of the punctured
plane. -/
def unroll (ζ : ℂ) : ℂ :=
  (‖ζ‖ : ℂ) * Complex.exp ((bend ζ.arg : ℂ) * Complex.I) +
    ((14 * turn ζ.arg : ℝ) : ℂ) * Complex.I

/-- The unrolling on the left half plane, computed with the angle in `(π/2, 3π/2)`: a smooth
function there, which differs from `unroll` by the period `28 π i` below the real axis. -/
def unrollLeft (ζ : ℂ) : ℂ :=
  (‖ζ‖ : ℂ) + ((14 * ((-ζ).arg + Real.pi) : ℝ) : ℂ) * Complex.I

/-- The dip of the first leaf: `0` where the leaf is not unrolled, `1` where `|turn θ| ≥ 1/20`. -/
def dip (ζ : ℂ) : ℝ := Real.smoothTransition (400 * turn ζ.arg ^ 2)

/-- The leaf map at slot `0`: the unrolled annulus, lowered by `3` away from its band. -/
def leafP (p : ℝ × ℂ) : ℝ × ℂ := (p.1 - 3 * dip p.2, 26 / 5 - unroll p.2)

/-- The leaf map at slot `0` on the left half plane. -/
def leafPLeft (p : ℝ × ℂ) : ℝ × ℂ := (p.1 - 3, 26 / 5 - unrollLeft p.2)

/-- The leaf map at slot `1`: the flat annulus as a helicoidal ramp, rising by `16` in a turn. -/
def leafV (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1 + 8 / Real.pi * turn p.2.arg, slotDir 1 * (26 / 5 - p.2))

/-- The leaf map at slot `1` on the left half plane. -/
def leafVLeft (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1 + 8 / Real.pi * ((-p.2).arg + Real.pi), slotDir 1 * (26 / 5 - p.2))

/-- The leaf map at slot `2`: the unrolled annulus. -/
def leafS (p : ℝ × ℂ) : ℝ × ℂ := (p.1, slotDir 2 * (26 / 5 - unroll p.2))

/-- The leaf map at slot `2` on the left half plane. -/
def leafSLeft (p : ℝ × ℂ) : ℝ × ℂ := (p.1, slotDir 2 * (26 / 5 - unrollLeft p.2))

/-! ### The cutoff, the bent angle and the turn -/

/-- The cutoff is `1` where `cos θ ≥ 11/20`. -/
theorem cutoff_of_le_cos {θ : ℝ} (h : 11 / 20 ≤ Real.cos θ) : cutoff θ = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The cutoff is `0` where `cos θ ≤ 1/2`. -/
theorem cutoff_of_cos_le {θ : ℝ} (h : Real.cos θ ≤ 1 / 2) : cutoff θ = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The cutoff is nonnegative. -/
theorem cutoff_nonneg (θ : ℝ) : 0 ≤ cutoff θ :=
  Real.smoothTransition.nonneg _

/-- The cutoff is at most `1`. -/
theorem cutoff_le_one (θ : ℝ) : cutoff θ ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The cutoff is a smooth function of the angle. -/
theorem contDiff_cutoff : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul Real.contDiff_cos).sub contDiff_const)

/-- The bent angle is a smooth function of the angle. -/
theorem contDiff_bend : ContDiff ℝ ∞ bend :=
  contDiff_id.mul contDiff_cutoff

/-- The turn is a smooth function of the angle. -/
theorem contDiff_turn : ContDiff ℝ ∞ turn :=
  contDiff_id.sub contDiff_bend

/-- Where `cos θ ≥ 11/20` the bent angle is the angle itself. -/
theorem bend_of_le_cos {θ : ℝ} (h : 11 / 20 ≤ Real.cos θ) : bend θ = θ := by
  rw [bend, cutoff_of_le_cos h, mul_one]

/-- Where `cos θ ≤ 1/2` the bent angle is `0`. -/
theorem bend_of_cos_le {θ : ℝ} (h : Real.cos θ ≤ 1 / 2) : bend θ = 0 := by
  rw [bend, cutoff_of_cos_le h, mul_zero]

/-- Where `cos θ ≥ 11/20` the turn is `0`. -/
theorem turn_of_le_cos {θ : ℝ} (h : 11 / 20 ≤ Real.cos θ) : turn θ = 0 := by
  rw [turn, bend_of_le_cos h, sub_self]

/-- Where `cos θ ≤ 1/2` the turn is the angle itself. -/
theorem turn_of_cos_le {θ : ℝ} (h : Real.cos θ ≤ 1 / 2) : turn θ = θ := by
  rw [turn, bend_of_cos_le h, sub_zero]

/-- The cutoff is an even function. -/
theorem cutoff_neg (θ : ℝ) : cutoff (-θ) = cutoff θ := by
  rw [cutoff, cutoff, Real.cos_neg]

/-- The turn is the angle times the complementary cutoff. -/
theorem turn_eq_mul (θ : ℝ) : turn θ = θ * (1 - cutoff θ) := by
  rw [turn, bend]
  ring

/-- The turn is an odd function. -/
theorem turn_neg (θ : ℝ) : turn (-θ) = -turn θ := by
  rw [turn_eq_mul, turn_eq_mul, cutoff_neg]
  ring

/-- An angle in `[-π, π]` whose cosine exceeds `1/2` is less than `π/3` in absolute value. -/
theorem abs_lt_of_half_lt_cos {θ : ℝ} (h : |θ| ≤ Real.pi) (hc : 1 / 2 < Real.cos θ) :
    |θ| < Real.pi / 3 := by
  by_contra hlt
  have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h (not_lt.1 hlt)
  rw [Real.cos_abs, Real.cos_pi_div_three] at this
  linarith

/-- An angle less than `π/3` in absolute value has cosine at least `1/2`. -/
theorem half_le_cos_of_abs_le {θ : ℝ} (h : |θ| ≤ Real.pi / 3) : 1 / 2 ≤ Real.cos θ := by
  have := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ)
    (by linarith [Real.pi_pos] : Real.pi / 3 ≤ Real.pi) h
  rwa [Real.cos_abs, Real.cos_pi_div_three] at this

/-- The bent angle is at most the angle in absolute value. -/
theorem abs_bend_le_abs (θ : ℝ) : |bend θ| ≤ |θ| := by
  rw [bend, abs_mul, abs_of_nonneg (cutoff_nonneg θ)]
  exact mul_le_of_le_one_right (abs_nonneg θ) (cutoff_le_one θ)

/-- The bent angle is at most `π/3` in absolute value, for angles in `[-π, π]`. -/
theorem abs_bend_le {θ : ℝ} (h : |θ| ≤ Real.pi) : |bend θ| ≤ Real.pi / 3 := by
  rcases le_or_gt (Real.cos θ) (1 / 2) with hc | hc
  · rw [bend_of_cos_le hc, abs_zero]
    positivity
  · exact (abs_bend_le_abs θ).trans (abs_lt_of_half_lt_cos h hc).le

/-- The bent angle of an angle in `[-π, π]` has cosine at least `1/2`. -/
theorem half_le_cos_bend {θ : ℝ} (h : |θ| ≤ Real.pi) : 1 / 2 ≤ Real.cos (bend θ) :=
  half_le_cos_of_abs_le (abs_bend_le h)

/-- The turn is a monotone function of the angle on `[0, π]`. -/
theorem turn_le_turn_of_nonneg {θ₁ θ₂ : ℝ} (h₁ : 0 ≤ θ₁) (h : θ₁ ≤ θ₂) (h₂ : θ₂ ≤ Real.pi) :
    turn θ₁ ≤ turn θ₂ := by
  have hc : cutoff θ₂ ≤ cutoff θ₁ :=
    Real.smoothTransition.monotone
      (by linarith [Real.cos_le_cos_of_nonneg_of_le_pi h₁ h₂ h])
  rw [turn_eq_mul, turn_eq_mul]
  exact mul_le_mul h (by linarith) (by linarith [cutoff_le_one θ₁]) (h₁.trans h)

/-- The turn is a monotone function of the angle on `[-π, π]`. -/
theorem turn_le_turn {θ₁ θ₂ : ℝ} (h₁ : -Real.pi ≤ θ₁) (h : θ₁ ≤ θ₂) (h₂ : θ₂ ≤ Real.pi) :
    turn θ₁ ≤ turn θ₂ := by
  rcases le_total 0 θ₁ with h0 | h0
  · exact turn_le_turn_of_nonneg h0 h h₂
  · rcases le_total θ₂ 0 with h0' | h0'
    · have := turn_le_turn_of_nonneg (neg_nonneg.2 h0') (neg_le_neg h) (by linarith)
      rw [turn_neg, turn_neg] at this
      linarith
    · have e₁ : turn θ₁ ≤ 0 := by
        rw [turn_eq_mul]
        exact mul_nonpos_of_nonpos_of_nonneg h0 (by linarith [cutoff_le_one θ₁])
      have e₂ : 0 ≤ turn θ₂ := by
        rw [turn_eq_mul]
        exact mul_nonneg h0' (by linarith [cutoff_le_one θ₂])
      exact e₁.trans e₂

/-- The turn has the sign of the angle and is at most the angle in absolute value. -/
theorem abs_turn_le_abs (θ : ℝ) : |turn θ| ≤ |θ| := by
  rw [turn_eq_mul, abs_mul, abs_of_nonneg (by linarith [cutoff_le_one θ] : 0 ≤ 1 - cutoff θ)]
  exact mul_le_of_le_one_right (abs_nonneg θ) (by linarith [cutoff_nonneg θ])

/-- An angle in `[-π, π]` whose turn is less than `1/20` in absolute value has cosine at least
`1/2`. -/
theorem half_le_cos_of_abs_turn_lt {θ : ℝ} (h : |θ| ≤ Real.pi) (ht : |turn θ| < 1 / 20) :
    1 / 2 ≤ Real.cos θ := by
  by_contra hc
  rw [turn_of_cos_le (not_le.1 hc).le] at ht
  exact hc (half_le_cos_of_abs_le (by linarith [Real.two_le_pi]))

/-- The derivative of the bent angle is at most `1` on `(-π, π)`. -/
theorem deriv_bend_le_one {θ : ℝ} (h : |θ| < Real.pi) : deriv bend θ ≤ 1 := by
  have hmono : MonotoneOn turn (Set.Ioo (-Real.pi) Real.pi) := fun a ha b hb hab =>
    turn_le_turn ha.1.le hab hb.2.le
  have hmem : Set.Ioo (-Real.pi) Real.pi ∈ nhds θ :=
    Ioo_mem_nhds (abs_lt.1 h).1 (abs_lt.1 h).2
  have hnn : 0 ≤ deriv turn θ := by
    rw [← derivWithin_of_mem_nhds hmem]
    exact hmono.derivWithin_nonneg
  have hd : deriv turn θ = 1 - deriv bend θ := by
    have hb : DifferentiableAt ℝ bend θ :=
      (contDiff_bend.differentiable (by simp)).differentiableAt
    have : turn = fun θ => id θ - bend θ := rfl
    rw [this, deriv_fun_sub differentiableAt_id hb]
    simp
  linarith

/-! ### The unrolling -/

/-- The real part of the unrolling: the modulus times the cosine of the bent angle. -/
theorem unroll_re (ζ : ℂ) : (unroll ζ).re = ‖ζ‖ * Real.cos (bend ζ.arg) := by
  simp [unroll, Complex.exp_ofReal_mul_I_re]

/-- The imaginary part of the unrolling: `14` times the turn, plus the modulus times the sine of the
bent angle. -/
theorem unroll_im (ζ : ℂ) :
    (unroll ζ).im = 14 * turn ζ.arg + ‖ζ‖ * Real.sin (bend ζ.arg) := by
  simp [unroll, Complex.exp_ofReal_mul_I_im]
  ring

/-- On the sector `Re ζ ≥ (11/20) |ζ|` the cosine of the argument is at least `11/20`. -/
theorem le_cos_arg_of_rigid {ζ : ℂ} (h : 11 / 20 * ‖ζ‖ ≤ ζ.re) : 11 / 20 ≤ Real.cos ζ.arg := by
  rcases eq_or_ne ζ 0 with rfl | hζ
  · norm_num
  · rwa [Complex.cos_arg hζ, le_div_iff₀ (norm_pos_iff.2 hζ)]

/-- On the part `Re ζ ≤ |ζ| / 2` of the punctured plane the cosine of the argument is at most
`1/2`. -/
theorem cos_arg_le_of_free {ζ : ℂ} (hζ : ζ ≠ 0) (h : ζ.re ≤ ‖ζ‖ / 2) :
    Real.cos ζ.arg ≤ 1 / 2 := by
  rw [Complex.cos_arg hζ, div_le_iff₀ (norm_pos_iff.2 hζ)]
  linarith

/-- The unrolling is the identity on the sector `Re ζ ≥ (11/20) |ζ|`. -/
theorem unroll_of_rigid {ζ : ℂ} (h : 11 / 20 * ‖ζ‖ ≤ ζ.re) : unroll ζ = ζ := by
  have hc := le_cos_arg_of_rigid h
  rw [unroll, bend_of_le_cos hc, turn_of_le_cos hc, Complex.norm_mul_exp_arg_mul_I]
  simp

/-- On the part `Re ζ ≤ |ζ| / 2` of the punctured plane the unrolling is `|ζ| + 14 i arg ζ`. -/
theorem unroll_of_free {ζ : ℂ} (h : ζ.re ≤ ‖ζ‖ / 2) :
    unroll ζ = (‖ζ‖ : ℂ) + ((14 * ζ.arg : ℝ) : ℂ) * Complex.I := by
  rcases eq_or_ne ζ 0 with rfl | hζ
  · simp [unroll, turn, bend]
  · have hc := cos_arg_le_of_free hζ h
    rw [unroll, bend_of_cos_le hc, turn_of_cos_le hc]
    simp

/-- The real part of the unrolling lies between half the modulus and the modulus. -/
theorem unroll_re_le (ζ : ℂ) : (unroll ζ).re ≤ ‖ζ‖ := by
  rw [unroll_re]
  exact mul_le_of_le_one_right (norm_nonneg ζ) (Real.cos_le_one _)

/-- The real part of the unrolling is at least half the modulus. -/
theorem half_norm_le_unroll_re (ζ : ℂ) : ‖ζ‖ / 2 ≤ (unroll ζ).re := by
  rw [unroll_re]
  have := half_le_cos_bend (Complex.abs_arg_le_pi ζ)
  nlinarith [norm_nonneg ζ]

/-- Where the turn is less than `1/20`, the imaginary part of the unrolling is at most
`7/10 + (√3/2) |ζ|` in absolute value. -/
theorem abs_unroll_im_le {ζ : ℂ} (h : |turn ζ.arg| < 1 / 20) :
    |(unroll ζ).im| ≤ 7 / 10 + Real.sqrt 3 / 2 * ‖ζ‖ := by
  rw [unroll_im]
  have hb := abs_le.1 (abs_bend_le (Complex.abs_arg_le_pi ζ))
  have hs : |Real.sin (bend ζ.arg)| ≤ Real.sqrt 3 / 2 := by
    rw [abs_le]
    constructor
    · have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := -(Real.pi / 3)) (y := bend ζ.arg)
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hb.1
      rwa [Real.sin_neg, Real.sin_pi_div_three] at this
    · have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := bend ζ.arg) (y := Real.pi / 3)
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hb.2
      rwa [Real.sin_pi_div_three] at this
  calc |14 * turn ζ.arg + ‖ζ‖ * Real.sin (bend ζ.arg)|
      ≤ |14 * turn ζ.arg| + |‖ζ‖ * Real.sin (bend ζ.arg)| := abs_add_le _ _
    _ = 14 * |turn ζ.arg| + ‖ζ‖ * |Real.sin (bend ζ.arg)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg ζ)]
      norm_num
    _ ≤ 7 / 10 + Real.sqrt 3 / 2 * ‖ζ‖ := by nlinarith [norm_nonneg ζ]

/-- For `0 < X ≤ 7/2` the profile `θ ↦ 14 · turn θ + X · tan (bend θ)` of the imaginary part of
the unrolling along the line `Re = X` is strictly increasing on `[-π, π]`. -/
theorem profile_lt {X θ₁ θ₂ : ℝ} (hX : 0 < X) (hX' : X ≤ 7 / 2) (h₁ : -Real.pi ≤ θ₁)
    (h : θ₁ < θ₂) (h₂ : θ₂ ≤ Real.pi) :
    14 * turn θ₁ + X * Real.tan (bend θ₁) < 14 * turn θ₂ + X * Real.tan (bend θ₂) := by
  have ha₁ : |θ₁| ≤ Real.pi := abs_le.2 ⟨h₁, by linarith⟩
  have ha₂ : |θ₂| ≤ Real.pi := abs_le.2 ⟨by linarith, h₂⟩
  have hb₁ := abs_le.1 (abs_bend_le ha₁)
  have hb₂ := abs_le.1 (abs_bend_le ha₂)
  have ht := turn_le_turn h₁ h.le h₂
  have hsum : turn θ₂ - turn θ₁ = (θ₂ - θ₁) - (bend θ₂ - bend θ₁) := by
    simp only [turn]
    ring
  rcases lt_trichotomy (bend θ₁) (bend θ₂) with hlt | heq | hgt
  · have := Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) hlt
    nlinarith
  · rw [heq] at hsum ⊢
    nlinarith
  · have hc₁ := half_le_cos_bend ha₁
    have hc₂ := half_le_cos_bend ha₂
    have htan : Real.tan (bend θ₂) - Real.tan (bend θ₁) =
        Real.sin (bend θ₂ - bend θ₁) / (Real.cos (bend θ₁) * Real.cos (bend θ₂)) := by
      rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_sub]
      field_simp
    have hsin : bend θ₂ - bend θ₁ ≤ Real.sin (bend θ₂ - bend θ₁) := by
      have := Real.sin_le (by linarith : 0 ≤ bend θ₁ - bend θ₂)
      rw [← neg_sub (bend θ₂) (bend θ₁), Real.sin_neg] at this
      linarith
    have hcc : 1 / 4 ≤ Real.cos (bend θ₁) * Real.cos (bend θ₂) := by nlinarith
    have hge : 4 * (bend θ₂ - bend θ₁) ≤ Real.tan (bend θ₂) - Real.tan (bend θ₁) := by
      rw [htan, le_div_iff₀ (by positivity)]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hge hX.le,
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hgt.le) (by linarith : 4 * X - 14 ≤ 0)]

/-- **The unrolling is injective modulo its period** on the part `Re (unroll ζ) ≤ 7/2` of the
punctured plane. -/
theorem eq_of_unroll_eq_add {ζ ζ' : ℂ} (hζ : ζ ≠ 0) (h : (unroll ζ).re ≤ 7 / 2) {n : ℤ}
    (he : unroll ζ' = unroll ζ + ((n * (28 * Real.pi) : ℝ) : ℂ) * Complex.I) : ζ' = ζ := by
  have hre : (unroll ζ').re = (unroll ζ).re := by
    rw [he]
    simp
  have him : (unroll ζ').im = (unroll ζ).im + n * (28 * Real.pi) := by
    rw [he]
    simp
  have hc := half_le_cos_bend (Complex.abs_arg_le_pi ζ)
  have hX : 0 < (unroll ζ).re := by
    rw [unroll_re]
    exact mul_pos (norm_pos_iff.2 hζ) (by linarith)
  have key : ∀ z : ℂ, (unroll z).re = (unroll ζ).re →
      (unroll z).im = 14 * turn z.arg + (unroll ζ).re * Real.tan (bend z.arg) := by
    intro z hz
    have hcz := half_le_cos_bend (Complex.abs_arg_le_pi z)
    rw [unroll_im, ← hz, unroll_re, Real.tan_eq_sin_div_cos]
    field_simp
  have e := key ζ rfl
  have e' := key ζ' hre
  have hmono : ∀ θ₁ θ₂ : ℝ, -Real.pi ≤ θ₁ → θ₁ < θ₂ → θ₂ ≤ Real.pi →
      14 * turn θ₁ + (unroll ζ).re * Real.tan (bend θ₁) <
        14 * turn θ₂ + (unroll ζ).re * Real.tan (bend θ₂) :=
    fun θ₁ θ₂ h₁ h₁₂ h₂ => profile_lt hX h h₁ h₁₂ h₂
  have hcpi : Real.cos Real.pi ≤ 1 / 2 := by
    rw [Real.cos_pi]
    norm_num
  have hcnpi : Real.cos (-Real.pi) ≤ 1 / 2 := by
    rw [Real.cos_neg]
    exact hcpi
  have hb : ∀ z : ℂ, -(14 * Real.pi) < 14 * turn z.arg + (unroll ζ).re * Real.tan (bend z.arg) ∧
      14 * turn z.arg + (unroll ζ).re * Real.tan (bend z.arg) ≤ 14 * Real.pi := by
    intro z
    constructor
    · have := hmono _ _ le_rfl (Complex.neg_pi_lt_arg z) (Complex.arg_le_pi z)
      rw [turn_of_cos_le hcnpi, bend_of_cos_le hcnpi, Real.tan_zero] at this
      linarith
    · rcases (Complex.arg_le_pi z).lt_or_eq with hlt | heq
      · have := hmono _ _ (Complex.neg_pi_lt_arg z).le hlt le_rfl
        rw [turn_of_cos_le hcpi, bend_of_cos_le hcpi, Real.tan_zero] at this
        linarith
      · rw [heq, turn_of_cos_le hcpi, bend_of_cos_le hcpi, Real.tan_zero]
        linarith
  have hn : n = 0 := by
    have h1 := hb ζ
    have h2 := hb ζ'
    rw [← e] at h1
    rw [← e', him] at h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      nlinarith [Real.pi_pos]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hpos
      nlinarith [Real.pi_pos]
  have harg : ζ'.arg = ζ.arg := by
    have hG : 14 * turn ζ'.arg + (unroll ζ).re * Real.tan (bend ζ'.arg) =
        14 * turn ζ.arg + (unroll ζ).re * Real.tan (bend ζ.arg) := by
      rw [← e, ← e', him, hn]
      simp
    rcases lt_trichotomy ζ'.arg ζ.arg with hlt | heq | hgt
    · exact absurd hG (hmono _ _ (Complex.neg_pi_lt_arg ζ').le hlt (Complex.arg_le_pi ζ)).ne
    · exact heq
    · exact absurd hG (hmono _ _ (Complex.neg_pi_lt_arg ζ).le hgt (Complex.arg_le_pi ζ')).ne'
  have hnorm : ‖ζ'‖ = ‖ζ‖ := by
    have h1 : ‖ζ'‖ * Real.cos (bend ζ.arg) = ‖ζ‖ * Real.cos (bend ζ.arg) := by
      rw [← unroll_re ζ, ← harg, ← unroll_re ζ', hre]
    exact mul_right_cancel₀ (by linarith : Real.cos (bend ζ.arg) ≠ 0) h1
  exact Complex.ext_norm_arg hnorm harg

/-- On the open left half plane, the argument of `-ζ` is that of `ζ` lowered by `π`, or raised
by `π` below the real axis. -/
theorem arg_neg_add_pi {ζ : ℂ} (h : ζ.re < 0) :
    (-ζ).arg + Real.pi = ζ.arg + (if ζ.im < 0 then 2 * Real.pi else 0) := by
  rcases lt_trichotomy ζ.im 0 with hi | hi | hi
  · rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg hi, if_pos hi]
    ring
  · have hζ : ζ = ((ζ.re : ℝ) : ℂ) := Complex.ext rfl (by simp [hi])
    rw [if_neg (by simp [hi]), hζ, ← Complex.ofReal_neg,
      Complex.arg_ofReal_of_nonneg (by linarith), Complex.arg_ofReal_of_neg h]
    simp
  · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos hi, if_neg (not_lt.2 hi.le)]
    ring

/-- On the left half plane the unrolling is `unrollLeft`, up to the period below the real
axis. -/
theorem unroll_eq_unrollLeft {ζ : ℂ} (h : ζ.re < 0) :
    unroll ζ = unrollLeft ζ - (if ζ.im < 0 then ((28 * Real.pi : ℝ) : ℂ) * Complex.I else 0) := by
  rw [unroll_of_free (by linarith [norm_nonneg ζ]), unrollLeft, arg_neg_add_pi h]
  split_ifs <;> push_cast <;> ring

/-- The dip is `1` where the turn is at least `1/20` in absolute value. -/
theorem dip_of_le_abs_turn {ζ : ℂ} (h : 1 / 20 ≤ |turn ζ.arg|) : dip ζ = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : (1 / 20 : ℝ) ^ 2 ≤ |turn ζ.arg| ^ 2 := pow_le_pow_left₀ (by norm_num) h 2
  rw [sq_abs] at this
  linarith

/-- On the left half plane the dip is `1`. -/
theorem dip_of_re_neg {ζ : ℂ} (h : ζ.re < 0) : dip ζ = 1 := by
  refine dip_of_le_abs_turn ?_
  have hζ : ζ ≠ 0 := by
    rintro rfl
    simp at h
  rw [turn_of_cos_le (cos_arg_le_of_free hζ (by linarith [norm_nonneg ζ]))]
  have : ¬ |ζ.arg| ≤ Real.pi / 2 := by
    rw [Complex.abs_arg_le_pi_div_two_iff]
    exact not_le.2 h
  linarith [Real.two_le_pi]

/-- On the sector `Re ζ ≥ (11/20) |ζ|` the dip is `0`. -/
theorem dip_of_rigid {ζ : ℂ} (h : 11 / 20 * ‖ζ‖ ≤ ζ.re) : dip ζ = 0 := by
  rw [dip, turn_of_le_cos (le_cos_arg_of_rigid h)]
  simp

/-- The dip is nonnegative. -/
theorem dip_nonneg (ζ : ℂ) : 0 ≤ dip ζ :=
  Real.smoothTransition.nonneg _

/-- The dip is at most `1`. -/
theorem dip_le_one (ζ : ℂ) : dip ζ ≤ 1 :=
  Real.smoothTransition.le_one _

/-! ### Log-polar coordinates -/

/-- The argument is a smooth function on the slit plane. -/
theorem contDiffAt_arg {ζ : ℂ} (h : ζ ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ Complex.arg ζ := by
  have e : Complex.arg = fun z => Complex.imCLM (Complex.log z) := by
    funext z
    exact (Complex.log_im z).symm
  rw [e]
  exact Complex.imCLM.contDiff.contDiffAt.comp ζ ((Complex.contDiffAt_log h).restrict_scalars ℝ)

/-- A function of the form `A (Re w) · B (Im w) + C (Im w)` has the derivative
`v ↦ Re v · A' B + Im v · (A B' + C')`. -/
theorem hasFDerivAt_re_mul_im_add {A B C : ℝ → ℂ} {A' B' C' : ℂ} {w : ℂ}
    (hA : HasDerivAt A A' w.re) (hB : HasDerivAt B B' w.im) (hC : HasDerivAt C C' w.im) :
    HasFDerivAt (fun z : ℂ => A z.re * B z.im + C z.im)
      (Complex.reCLM.smulRight (A' * B w.im) +
        Complex.imCLM.smulRight (A w.re * B' + C')) w := by
  have h1 : HasFDerivAt (fun z : ℂ => A z.re) (Complex.reCLM.smulRight A') w :=
    (hA.hasFDerivAt.comp w Complex.reCLM.hasFDerivAt).congr_fderiv (by ext v; simp)
  have h2 : HasFDerivAt (fun z : ℂ => B z.im) (Complex.imCLM.smulRight B') w :=
    (hB.hasFDerivAt.comp w Complex.imCLM.hasFDerivAt).congr_fderiv (by ext v; simp)
  have h3 : HasFDerivAt (fun z : ℂ => C z.im) (Complex.imCLM.smulRight C') w :=
    (hC.hasFDerivAt.comp w Complex.imCLM.hasFDerivAt).congr_fderiv (by ext v; simp)
  exact ((h1.mul h2).add h3).congr_fderiv (by ext v; simp; ring)

/-- The unrolling in log-polar coordinates `ζ = e^w`. -/
def unrollPolar (w : ℂ) : ℂ :=
  (Real.exp w.re : ℂ) * Complex.exp ((bend w.im : ℂ) * Complex.I) +
    ((14 * turn w.im : ℝ) : ℂ) * Complex.I

/-- The unrolling of the left half plane in log-polar coordinates `ζ = -e^w`. -/
def unrollLeftPolar (w : ℂ) : ℂ :=
  (Real.exp w.re : ℂ) + ((14 * (w.im + Real.pi) : ℝ) : ℂ) * Complex.I

/-- The unrolling of `ζ ≠ 0` is its form in log-polar coordinates at `log ζ`. -/
theorem unroll_eq_unrollPolar_log {ζ : ℂ} (hζ : ζ ≠ 0) :
    unroll ζ = unrollPolar (Complex.log ζ) := by
  rw [unroll, unrollPolar, Complex.log_re, Complex.log_im, Real.exp_log (norm_pos_iff.2 hζ)]

/-- The unrolling on the left half plane of `ζ ≠ 0` is its form in log-polar coordinates at `log
(-ζ)`. -/
theorem unrollLeft_eq_unrollLeftPolar_log {ζ : ℂ} (hζ : ζ ≠ 0) :
    unrollLeft ζ = unrollLeftPolar (Complex.log (-ζ)) := by
  rw [unrollLeft, unrollLeftPolar, Complex.log_re, Complex.log_im, norm_neg,
    Real.exp_log (norm_pos_iff.2 hζ)]

/-- The unrolling in log-polar coordinates is smooth. -/
theorem contDiff_unrollPolar : ContDiff ℝ ∞ unrollPolar := by
  have hre : ContDiff ℝ ∞ fun w : ℂ => w.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ fun w : ℂ => w.im := Complex.imCLM.contDiff
  have hof : ContDiff ℝ ∞ fun x : ℝ => (x : ℂ) := Complex.ofRealCLM.contDiff
  exact ((hof.comp (Real.contDiff_exp.comp hre)).mul
    (((hof.comp (contDiff_bend.comp him)).mul contDiff_const).cexp)).add
    ((hof.comp (contDiff_const.mul (contDiff_turn.comp him))).mul contDiff_const)

/-- The unrolling of the left half plane in log-polar coordinates is smooth. -/
theorem contDiff_unrollLeftPolar : ContDiff ℝ ∞ unrollLeftPolar := by
  have hre : ContDiff ℝ ∞ fun w : ℂ => w.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ fun w : ℂ => w.im := Complex.imCLM.contDiff
  have hof : ContDiff ℝ ∞ fun x : ℝ => (x : ℂ) := Complex.ofRealCLM.contDiff
  exact (hof.comp (Real.contDiff_exp.comp hre)).add
    ((hof.comp (contDiff_const.mul (him.add contDiff_const))).mul contDiff_const)

/-- The unrolling is smooth on the slit plane. -/
theorem contDiffAt_unroll {ζ : ℂ} (h : ζ ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ unroll ζ :=
  (contDiff_unrollPolar.contDiffAt.comp ζ
    ((Complex.contDiffAt_log h).restrict_scalars ℝ)).congr_of_eventuallyEq
    ((eventually_ne_nhds (Complex.slitPlane_ne_zero h)).mono fun _ hz =>
      unroll_eq_unrollPolar_log hz)

/-- The unrolling of the left half plane is smooth there. -/
theorem contDiffAt_unrollLeft {ζ : ℂ} (h : ζ.re < 0) : ContDiffAt ℝ ∞ unrollLeft ζ := by
  have hm : -ζ ∈ Complex.slitPlane := Or.inl (by simpa using h)
  have hζ : ζ ≠ 0 := by
    rintro rfl
    simp at h
  exact (contDiff_unrollLeftPolar.contDiffAt.comp ζ
    (((Complex.contDiffAt_log hm).restrict_scalars ℝ).comp ζ
      contDiff_neg.contDiffAt)).congr_of_eventuallyEq
    ((eventually_ne_nhds hζ).mono fun _ hz => unrollLeft_eq_unrollLeftPolar_log hz)

/-- The derivative of the unrolling in log-polar coordinates. -/
theorem hasFDerivAt_unrollPolar (w : ℂ) :
    HasFDerivAt unrollPolar
      (Complex.reCLM.smulRight
          ((Real.exp w.re : ℂ) * Complex.exp ((bend w.im : ℂ) * Complex.I)) +
        Complex.imCLM.smulRight
          ((Real.exp w.re : ℂ) *
              (Complex.exp ((bend w.im : ℂ) * Complex.I) *
                (((deriv bend w.im : ℝ) : ℂ) * Complex.I)) +
            ((14 * (1 - deriv bend w.im) : ℝ) : ℂ) * Complex.I)) w := by
  have hb : HasDerivAt bend (deriv bend w.im) w.im :=
    (contDiff_bend.differentiable (by simp)).differentiableAt.hasDerivAt
  have ht : HasDerivAt turn (1 - deriv bend w.im) w.im := (hasDerivAt_id' _).sub hb
  exact hasFDerivAt_re_mul_im_add (A := fun x : ℝ => ((Real.exp x : ℝ) : ℂ))
    (B := fun y : ℝ => Complex.exp ((bend y : ℂ) * Complex.I))
    (C := fun y : ℝ => ((14 * turn y : ℝ) : ℂ) * Complex.I)
    (Real.hasDerivAt_exp w.re).ofReal_comp (hb.ofReal_comp.mul_const Complex.I).cexp
    ((ht.const_mul 14).ofReal_comp.mul_const Complex.I)

/-- In log-polar coordinates the unrolling is a local diffeomorphism within the radius `7`. -/
theorem injective_fderiv_unrollPolar {w : ℂ} (hw : |w.im| < Real.pi) (hr : Real.exp w.re < 7) :
    Function.Injective (fderiv ℝ unrollPolar w) := by
  rw [(hasFDerivAt_unrollPolar w).fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hψ := deriv_bend_le_one hw
  have hc := half_le_cos_bend hw.le
  have hpos := Real.exp_pos w.re
  have hre := congrArg Complex.re hv
  have him := congrArg Complex.im hv
  simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_re]
    at hre him
  have hD : 0 < Real.exp w.re * deriv bend w.im +
      14 * (1 - deriv bend w.im) * Real.cos (bend w.im) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hψ)
      (by linarith : 0 ≤ 14 * Real.cos (bend w.im) - Real.exp w.re)]
  have hb : v.im = 0 := by
    have : v.im * (Real.exp w.re * deriv bend w.im +
        14 * (1 - deriv bend w.im) * Real.cos (bend w.im)) = 0 := by
      linear_combination (-Real.sin (bend w.im)) * hre + Real.cos (bend w.im) * him -
        v.im * Real.exp w.re * deriv bend w.im * Real.sin_sq_add_cos_sq (bend w.im)
    exact (mul_eq_zero.1 this).resolve_right hD.ne'
  have ha : v.re = 0 := by
    rw [hb] at hre
    have : v.re * (Real.exp w.re * Real.cos (bend w.im)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (mul_pos hpos (by linarith)).ne'
  exact Complex.ext ha hb

/-- The unrolling is a local diffeomorphism on the slit plane within the radius `7`. -/
theorem injective_fderiv_unroll {ζ : ℂ} (h : ζ ∈ Complex.slitPlane) (hr : ‖ζ‖ < 7) :
    Function.Injective (fderiv ℝ unroll ζ) := by
  have hζ := Complex.slitPlane_ne_zero h
  have hlog : HasFDerivAt Complex.log
      (((1 : ℂ →L[ℂ] ℂ).smulRight ζ⁻¹).restrictScalars ℝ) ζ :=
    (Complex.hasStrictDerivAt_log h).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hw : |(Complex.log ζ).im| < Real.pi := by
    rw [Complex.log_im, abs_lt]
    exact ⟨Complex.neg_pi_lt_arg ζ,
      lt_of_le_of_ne (Complex.arg_le_pi ζ) (Complex.mem_slitPlane_iff_arg.1 h).1⟩
  have hr' : Real.exp (Complex.log ζ).re < 7 := by
    rwa [Complex.log_re, Real.exp_log (norm_pos_iff.2 hζ)]
  have hcomp : HasFDerivAt unroll ((fderiv ℝ unrollPolar (Complex.log ζ)).comp
      (((1 : ℂ →L[ℂ] ℂ).smulRight ζ⁻¹).restrictScalars ℝ)) ζ :=
    ((contDiff_unrollPolar.differentiable (by simp)).differentiableAt.hasFDerivAt.comp ζ
      hlog).congr_of_eventuallyEq
      ((eventually_ne_nhds hζ).mono fun _ hz => unroll_eq_unrollPolar_log hz)
  rw [hcomp.fderiv, ContinuousLinearMap.coe_comp]
  refine (injective_fderiv_unrollPolar hw hr').comp fun u v huv => ?_
  simpa [hζ] using huv

/-- The derivative of the unrolling of the left half plane in log-polar coordinates is
injective. -/
theorem injective_fderiv_unrollLeftPolar (w : ℂ) :
    Function.Injective (fderiv ℝ unrollLeftPolar w) := by
  have hC : HasDerivAt (fun y : ℝ => ((14 * (y + Real.pi) : ℝ) : ℂ) * Complex.I)
      (((14 * 1 : ℝ) : ℂ) * Complex.I) w.im :=
    (((hasDerivAt_id' w.im).add_const Real.pi).const_mul 14).ofReal_comp.mul_const Complex.I
  have h := (hasFDerivAt_re_mul_im_add (A := fun x : ℝ => ((Real.exp x : ℝ) : ℂ))
    (B := fun _ : ℝ => (1 : ℂ)) (Real.hasDerivAt_exp w.re).ofReal_comp
    (hasDerivAt_const w.im (1 : ℂ)) hC).congr_of_eventuallyEq
    (f₁ := unrollLeftPolar) (Filter.Eventually.of_forall fun z => by simp [unrollLeftPolar])
  rw [h.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hre := congrArg Complex.re hv
  have him := congrArg Complex.im hv
  simp [Complex.exp_ofReal_re] at hre him
  exact Complex.ext hre him

/-- The unrolling of the left half plane is a local diffeomorphism there. -/
theorem injective_fderiv_unrollLeft {ζ : ℂ} (h : ζ.re < 0) :
    Function.Injective (fderiv ℝ unrollLeft ζ) := by
  have hm : -ζ ∈ Complex.slitPlane := Or.inl (by simpa using h)
  have hζ : ζ ≠ 0 := by
    rintro rfl
    simp at h
  have hlog : HasFDerivAt (fun z : ℂ => Complex.log (-z))
      ((((1 : ℂ →L[ℂ] ℂ).smulRight (-ζ)⁻¹).restrictScalars ℝ).comp
        (-ContinuousLinearMap.id ℝ ℂ)) ζ :=
    ((Complex.hasStrictDerivAt_log hm).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp ζ
      (hasFDerivAt_id ζ).neg
  have hcomp : HasFDerivAt unrollLeft ((fderiv ℝ unrollLeftPolar (Complex.log (-ζ))).comp
      ((((1 : ℂ →L[ℂ] ℂ).smulRight (-ζ)⁻¹).restrictScalars ℝ).comp
        (-ContinuousLinearMap.id ℝ ℂ))) ζ :=
    ((contDiff_unrollLeftPolar.differentiable (by simp)).differentiableAt.hasFDerivAt.comp ζ
      hlog).congr_of_eventuallyEq
      ((eventually_ne_nhds hζ).mono fun _ hz => unrollLeft_eq_unrollLeftPolar_log hz)
  rw [hcomp.fderiv, ContinuousLinearMap.coe_comp]
  refine (injective_fderiv_unrollLeftPolar _).comp fun u v huv => ?_
  simpa [hζ] using huv

/-- A map `(h, ζ) ↦ (h + g ζ, F ζ)` of `ℝ × ℂ` has a bijective derivative wherever `g` is
differentiable and `F` is differentiable with an injective derivative. -/
theorem bijective_fderiv_shear {g : ℂ → ℝ} {F : ℂ → ℂ} {p : ℝ × ℂ}
    (hg : DifferentiableAt ℝ g p.2) (hF : DifferentiableAt ℝ F p.2)
    (hinj : Function.Injective (fderiv ℝ F p.2)) :
    Function.Bijective (fderiv ℝ (fun q : ℝ × ℂ => (q.1 + g q.2, F q.2)) p) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℂ => q.1 + g q.2)
      (ContinuousLinearMap.fst ℝ ℝ ℂ +
        (fderiv ℝ g p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    hasFDerivAt_fst.add (hg.hasFDerivAt.comp p hasFDerivAt_snd)
  have h2 : HasFDerivAt (fun q : ℝ × ℂ => F q.2)
      ((fderiv ℝ F p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    hF.hasFDerivAt.comp p hasFDerivAt_snd
  rw [(h1.prodMk h2).fderiv]
  have hi : Function.Injective ((ContinuousLinearMap.fst ℝ ℝ ℂ +
      (fderiv ℝ g p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).prod
        ((fderiv ℝ F p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv2 : v.2 = 0 := hinj (by simpa using congrArg Prod.snd hv)
    have hv1 := congrArg Prod.fst hv
    simp only [ContinuousLinearMap.prod_apply, add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_snd',
      Function.comp_apply, hv2, map_zero, add_zero, Prod.fst_zero] at hv1
    exact Prod.ext hv1 hv2
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := (((ContinuousLinearMap.fst ℝ ℝ ℂ +
      (fderiv ℝ g p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).prod
        ((fderiv ℝ F p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) :
          ℝ × ℂ →L[ℝ] ℝ × ℂ) : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ))).1 hi⟩

/-- If `U` has an injective derivative, so has `ζ ↦ c · (26/5 - U ζ)` for `c ≠ 0`. -/
theorem injective_fderiv_const_mul_sub {U : ℂ → ℂ} {ζ c : ℂ} (hc : c ≠ 0)
    (hU : DifferentiableAt ℝ U ζ) (hinj : Function.Injective (fderiv ℝ U ζ)) :
    Function.Injective (fderiv ℝ (fun z => c * (26 / 5 - U z)) ζ) := by
  rw [((hU.hasFDerivAt.const_sub (26 / 5)).const_mul c).fderiv]
  intro u v huv
  exact hinj (by simpa [hc] using huv)

/-- A map `(h, ζ) ↦ (h + g ζ, c · (26/5 - U ζ))` of `ℝ × ℂ`, with `c ≠ 0`, has a bijective
derivative wherever `g` is differentiable and `U` is differentiable with an injective
derivative. -/
theorem bijective_fderiv_leaf {g : ℂ → ℝ} {U : ℂ → ℂ} {c : ℂ} {p : ℝ × ℂ} (hc : c ≠ 0)
    (hg : DifferentiableAt ℝ g p.2) (hU : DifferentiableAt ℝ U p.2)
    (hinj : Function.Injective (fderiv ℝ U p.2)) :
    Function.Bijective
      (fderiv ℝ (fun q : ℝ × ℂ => (q.1 + g q.2, c * (26 / 5 - U q.2))) p) :=
  bijective_fderiv_shear hg ((hU.const_sub (26 / 5)).const_mul c)
    (injective_fderiv_const_mul_sub hc hU hinj)

/-- The dip is smooth on the slit plane. -/
theorem contDiffAt_dip {ζ : ℂ} (h : ζ ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ dip ζ :=
  Real.smoothTransition.contDiff.contDiffAt.comp ζ
    (contDiffAt_const.mul ((contDiff_turn.contDiffAt.comp ζ (contDiffAt_arg h)).pow 2))

/-- The argument of `-ζ` is a smooth function of `ζ` on the open left half plane. -/
theorem contDiffAt_arg_neg {ζ : ℂ} (h : ζ.re < 0) :
    ContDiffAt ℝ ∞ (fun z : ℂ => (-z).arg) ζ :=
  (contDiffAt_arg (ζ := -ζ) (Or.inl (by simpa using h))).comp ζ contDiff_neg.contDiffAt

/-! ### The leaf maps -/

/-- On the sector `Re ζ ≥ (11/20) |ζ|` the three leaf maps are the charts of the flat
Y-clasper. -/
theorem leafP_of_rigid {p : ℝ × ℂ} (h : 11 / 20 * ‖p.2‖ ≤ p.2.re) :
    leafP p = slotRot 0 (stdFlip false p) := by
  simp [leafP, dip_of_rigid h, unroll_of_rigid h, slotRot, stdFlip, slotDir]

/-- On the sector `Re ζ ≥ (11/20) |ζ|` the leaf map at slot `1` is the chart of the flat Y-clasper.
-/
theorem leafV_of_rigid {p : ℝ × ℂ} (h : 11 / 20 * ‖p.2‖ ≤ p.2.re) :
    leafV p = slotRot 1 (stdFlip false p) := by
  simp [leafV, turn_of_le_cos (le_cos_arg_of_rigid h), slotRot, stdFlip]

/-- On the sector `Re ζ ≥ (11/20) |ζ|` the leaf map at slot `2` is the chart of the flat Y-clasper.
-/
theorem leafS_of_rigid {p : ℝ × ℂ} (h : 11 / 20 * ‖p.2‖ ≤ p.2.re) :
    leafS p = slotRot 2 (stdFlip false p) := by
  simp [leafS, unroll_of_rigid h, slotRot, stdFlip]

/-- On the left half plane the leaf maps are the maps `leafPLeft`, `leafVLeft`, `leafSLeft`, up
to a period below the real axis. -/
theorem leafP_eq_leafPLeft {p : ℝ × ℂ} (h : p.2.re < 0) :
    leafP p = leafPLeft p +
      (0, if p.2.im < 0 then ((28 * Real.pi : ℝ) : ℂ) * Complex.I else 0) := by
  rw [leafP, leafPLeft, dip_of_re_neg h, unroll_eq_unrollLeft h]
  refine Prod.ext ?_ ?_
  · simp
  · simp
    ring

/-- On the left half plane the leaf map at slot `1` is `leafVLeft`, lowered by the period `16` below
the real axis. -/
theorem leafV_eq_leafVLeft {p : ℝ × ℂ} (h : p.2.re < 0) :
    leafV p = leafVLeft p - (if p.2.im < 0 then 16 else 0, 0) := by
  have hζ : p.2 ≠ 0 := by
    intro h0
    simp [h0] at h
  rw [leafV, leafVLeft, turn_of_cos_le (cos_arg_le_of_free hζ (by linarith [norm_nonneg p.2])),
    arg_neg_add_pi h]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub]
    split_ifs
    · field_simp
      ring
    · ring
  · simp

/-- On the left half plane the leaf map at slot `2` is `leafSLeft`, shifted below the real axis by
the period `e^{4πi/3} · 28πi`. -/
theorem leafS_eq_leafSLeft {p : ℝ × ℂ} (h : p.2.re < 0) :
    leafS p = leafSLeft p +
      (0, if p.2.im < 0 then slotDir 2 * (((28 * Real.pi : ℝ) : ℂ) * Complex.I) else 0) := by
  rw [leafS, leafSLeft, unroll_eq_unrollLeft h]
  refine Prod.ext ?_ ?_
  · simp
  · simp only [Prod.snd_add]
    split_ifs <;> ring

/-- The leaf maps are smooth local diffeomorphisms over the slit plane, within the radius `7`. -/
theorem contDiffAt_leafP {p : ℝ × ℂ} (h : p.2 ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ leafP p :=
  (contDiffAt_fst.sub (contDiffAt_const.mul ((contDiffAt_dip h).comp p contDiffAt_snd))).prodMk
    (contDiffAt_const.sub ((contDiffAt_unroll h).comp p contDiffAt_snd))

/-- The leaf map at slot `1` is smooth over the slit plane. -/
theorem contDiffAt_leafV {p : ℝ × ℂ} (h : p.2 ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ leafV p :=
  (contDiffAt_fst.add (contDiffAt_const.mul
    ((contDiff_turn.contDiffAt.comp p.2 (contDiffAt_arg h)).comp p contDiffAt_snd))).prodMk
    (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_snd))

/-- The leaf map at slot `2` is smooth over the slit plane. -/
theorem contDiffAt_leafS {p : ℝ × ℂ} (h : p.2 ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ leafS p :=
  contDiffAt_fst.prodMk
    (contDiffAt_const.mul (contDiffAt_const.sub ((contDiffAt_unroll h).comp p contDiffAt_snd)))

/-- The differential of the leaf map at slot `0` is bijective over the slit plane, within the radius
`7`. -/
theorem bijective_fderiv_leafP {p : ℝ × ℂ} (h : p.2 ∈ Complex.slitPlane) (hr : ‖p.2‖ < 7) :
    Function.Bijective (fderiv ℝ leafP p) := by
  have e : leafP = fun q : ℝ × ℂ => (q.1 + -(3 * dip q.2), 1 * (26 / 5 - unroll q.2)) := by
    funext q
    simp [leafP, sub_eq_add_neg]
  rw [e]
  exact bijective_fderiv_leaf one_ne_zero
    (((contDiffAt_dip h).differentiableAt (by simp)).const_mul 3).neg
    ((contDiffAt_unroll h).differentiableAt (by simp)) (injective_fderiv_unroll h hr)

/-- The differential of the leaf map at slot `1` is bijective over the slit plane. -/
theorem bijective_fderiv_leafV {p : ℝ × ℂ} (h : p.2 ∈ Complex.slitPlane) :
    Function.Bijective (fderiv ℝ leafV p) := by
  have e : leafV = fun q : ℝ × ℂ =>
      (q.1 + 8 / Real.pi * turn q.2.arg, slotDir 1 * (26 / 5 - q.2)) := rfl
  rw [e]
  refine bijective_fderiv_leaf (U := fun z => z) (Complex.exp_ne_zero _ : slotDir 1 ≠ 0)
    (((contDiff_turn.contDiffAt.comp p.2 (contDiffAt_arg h)).differentiableAt
      (by simp)).const_mul (8 / Real.pi)) differentiableAt_id ?_
  rw [fderiv_fun_id]
  exact Function.injective_id

/-- The differential of the leaf map at slot `2` is bijective over the slit plane, within the radius
`7`. -/
theorem bijective_fderiv_leafS {p : ℝ × ℂ} (h : p.2 ∈ Complex.slitPlane) (hr : ‖p.2‖ < 7) :
    Function.Bijective (fderiv ℝ leafS p) := by
  have e : leafS = fun q : ℝ × ℂ => (q.1 + 0, slotDir 2 * (26 / 5 - unroll q.2)) := by
    funext q
    simp [leafS]
  rw [e]
  exact bijective_fderiv_leaf (g := fun _ => 0) (Complex.exp_ne_zero _ : slotDir 2 ≠ 0)
    (differentiableAt_const 0)
    ((contDiffAt_unroll h).differentiableAt (by simp)) (injective_fderiv_unroll h hr)

/-- The leaf maps on the left half plane are smooth local diffeomorphisms there. -/
theorem contDiffAt_leafPLeft {p : ℝ × ℂ} (h : p.2.re < 0) : ContDiffAt ℝ ∞ leafPLeft p :=
  (contDiffAt_fst.sub contDiffAt_const).prodMk
    (contDiffAt_const.sub ((contDiffAt_unrollLeft h).comp p contDiffAt_snd))

/-- The leaf map at slot `1` on the left half plane is smooth there. -/
theorem contDiffAt_leafVLeft {p : ℝ × ℂ} (h : p.2.re < 0) : ContDiffAt ℝ ∞ leafVLeft p :=
  (contDiffAt_fst.add (contDiffAt_const.mul
    (((contDiffAt_arg_neg h).comp p contDiffAt_snd).add contDiffAt_const))).prodMk
    (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_snd))

/-- The leaf map at slot `2` on the left half plane is smooth there. -/
theorem contDiffAt_leafSLeft {p : ℝ × ℂ} (h : p.2.re < 0) : ContDiffAt ℝ ∞ leafSLeft p :=
  contDiffAt_fst.prodMk (contDiffAt_const.mul
    (contDiffAt_const.sub ((contDiffAt_unrollLeft h).comp p contDiffAt_snd)))

/-- The differential of the leaf map at slot `0` on the left half plane is bijective there. -/
theorem bijective_fderiv_leafPLeft {p : ℝ × ℂ} (h : p.2.re < 0) :
    Function.Bijective (fderiv ℝ leafPLeft p) := by
  have e : leafPLeft = fun q : ℝ × ℂ => (q.1 + -3, 1 * (26 / 5 - unrollLeft q.2)) := by
    funext q
    simp [leafPLeft, sub_eq_add_neg]
  rw [e]
  exact bijective_fderiv_leaf (g := fun _ => -3) one_ne_zero (differentiableAt_const _)
    ((contDiffAt_unrollLeft h).differentiableAt (by simp)) (injective_fderiv_unrollLeft h)

/-- The differential of the leaf map at slot `1` on the left half plane is bijective there. -/
theorem bijective_fderiv_leafVLeft {p : ℝ × ℂ} (h : p.2.re < 0) :
    Function.Bijective (fderiv ℝ leafVLeft p) := by
  have e : leafVLeft = fun q : ℝ × ℂ =>
      (q.1 + 8 / Real.pi * ((-q.2).arg + Real.pi), slotDir 1 * (26 / 5 - q.2)) := rfl
  rw [e]
  refine bijective_fderiv_leaf (g := fun z => 8 / Real.pi * ((-z).arg + Real.pi))
    (U := fun z => z) (Complex.exp_ne_zero _ : slotDir 1 ≠ 0)
    ((((contDiffAt_arg_neg h).differentiableAt (by simp)).add_const Real.pi).const_mul
      (8 / Real.pi)) differentiableAt_id ?_
  rw [fderiv_fun_id]
  exact Function.injective_id

/-- The differential of the leaf map at slot `2` on the left half plane is bijective there. -/
theorem bijective_fderiv_leafSLeft {p : ℝ × ℂ} (h : p.2.re < 0) :
    Function.Bijective (fderiv ℝ leafSLeft p) := by
  have e : leafSLeft = fun q : ℝ × ℂ => (q.1 + 0, slotDir 2 * (26 / 5 - unrollLeft q.2)) := by
    funext q
    simp [leafSLeft]
  rw [e]
  exact bijective_fderiv_leaf (g := fun _ => 0) (Complex.exp_ne_zero _ : slotDir 2 ≠ 0)
    (differentiableAt_const 0)
    ((contDiffAt_unrollLeft h).differentiableAt (by simp)) (injective_fderiv_unrollLeft h)

end Clasper.TorusY
