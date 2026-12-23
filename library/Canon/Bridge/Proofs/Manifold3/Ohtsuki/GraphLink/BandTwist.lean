/-
The twist of the disc that carries the straight middle segment of a band to the bent one.
-/
import Canon.Bridge.Proofs.Clasper.Model.Scalar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A radial Möbius twist of the plane

On the circle of radius `r` the map `u ↦ (u + iβ) / (1 - iβu)` of the unit circle fixes `±i` and
moves the angle by `2 arctan (β cos p / (1 + β sin p))`.  With `β` growing from `0` near the centre
to `b` away from it this is a diffeomorphism of the plane that keeps the distance from the centre
and the imaginary axis.

## Main definitions and results

* `Manifold3.GraphLink.mobiusAngle`, `Manifold3.GraphLink.endAngle`: the angle.
* `Manifold3.GraphLink.radialTwist`, `Manifold3.GraphLink.discTwist`: the twist.
* `Manifold3.GraphLink.radialTwist_neg_twist`, `Manifold3.GraphLink.norm_radialTwist`,
  `Manifold3.GraphLink.re_radialTwist`, `Manifold3.GraphLink.twistDet_pos`: its properties.
-/

open Set Function Real Filter
open scoped ContDiff Topology

noncomputable section

namespace Manifold3.GraphLink

open Clasper.ModelBridge (step)

/-- The cross product of two vectors of the plane. -/
def cross (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

/-- The angle into which the Möbius map with parameter `β` takes the angle `p`. -/
def mobiusAngle (β p : ℝ) : ℝ := p + 2 * arctan (β * cos p / (1 + β * sin p))

/-- The Möbius angle, turned back by its value at `p = 0`. -/
def endAngle (b p : ℝ) : ℝ := mobiusAngle b p - 2 * arctan b

/-- The Möbius map on each circle, with the parameter growing from `0` within the radius `r` to
`b` from the radius `2 r` on. -/
def radialTwist (r b : ℝ) (z : ℂ) : ℂ :=
  (z + Complex.I * ((b * step r (2 * r) ‖z‖ * ‖z‖ : ℝ) : ℂ)) /
    (1 - Complex.I * ((b * step r (2 * r) ‖z‖ : ℝ) : ℂ) * (z / (‖z‖ : ℂ)))

/-- The twist, turned back by the angle of the image of `1`. -/
def discTwist (r b : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((-2 * arctan b : ℝ) * Complex.I) * radialTwist r b z

/-! ### The angle -/

/-- For `|β| < 1` the denominator of the angle formula is positive. -/
theorem one_add_mul_sin_pos {β : ℝ} (h : |β| < 1) (p : ℝ) : 0 < 1 + β * sin p := by
  have : |β * sin p| < 1 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg β) (abs_sin_le_one p)) h
  linarith [(abs_lt.1 this).1]

/-- For `|β| < 1` the squared norm behind the angle formula is positive. -/
theorem mobiusAngle_normSq_pos {β : ℝ} (h : |β| < 1) (p : ℝ) :
    0 < 1 + 2 * β * sin p + β ^ 2 := by
  nlinarith [one_add_mul_sin_pos h p, Real.sin_sq_add_cos_sq p, sq_nonneg (β * cos p),
    mul_pos (one_add_mul_sin_pos h p) (one_add_mul_sin_pos h p)]

/-- The derivative of the Möbius angle. -/
theorem hasDerivAt_mobiusAngle {β : ℝ} (h : |β| < 1) (p : ℝ) :
    HasDerivAt (mobiusAngle β) ((1 - β ^ 2) / (1 + 2 * β * sin p + β ^ 2)) p := by
  have hd := (one_add_mul_sin_pos h p).ne'
  have hq := ((hasDerivAt_cos p).const_mul β).div (((hasDerivAt_sin p).const_mul β).const_add 1) hd
  refine ((hasDerivAt_id p).add (hq.arctan.const_mul 2)).congr_deriv ?_
  have hN := (mobiusAngle_normSq_pos h p).ne'
  have hsc := Real.sin_sq_add_cos_sq p
  have e : (1 : ℝ) + (β * cos p / (1 + β * sin p)) ^ 2 =
      (1 + 2 * β * sin p + β ^ 2) / (1 + β * sin p) ^ 2 := by
    field_simp
    linear_combination β ^ 2 * hsc
  simp only [Pi.div_apply]
  rw [e]
  field_simp
  linear_combination (-2 * β ^ 2) * hsc

/-- The Möbius angle is strictly increasing. -/
theorem strictMono_mobiusAngle {β : ℝ} (h : |β| < 1) : StrictMono (mobiusAngle β) :=
  strictMono_of_deriv_pos fun p => by
    rw [(hasDerivAt_mobiusAngle h p).deriv]
    exact div_pos (by nlinarith [(sq_lt_one_iff_abs_lt_one β).2 h]) (mobiusAngle_normSq_pos h p)

/-- At the angle zero the Möbius angle is twice the arctangent of the parameter. -/
theorem mobiusAngle_zero (β : ℝ) : mobiusAngle β 0 = 2 * arctan β := by simp [mobiusAngle]

/-- The Möbius angle fixes a quarter turn. -/
theorem mobiusAngle_half_pi (β : ℝ) : mobiusAngle β (π / 2) = π / 2 := by simp [mobiusAngle]

/-- The Möbius angle fixes the negative quarter turn. -/
theorem mobiusAngle_neg_half_pi (β : ℝ) : mobiusAngle β (-(π / 2)) = -(π / 2) := by
  simp [mobiusAngle]

/-- The Möbius angle keeps the open half circle between the quarter turns. -/
theorem mobiusAngle_mem {β p : ℝ} (h : |β| < 1) (hp : |p| < π / 2) :
    |mobiusAngle β p| < π / 2 := by
  rw [abs_lt] at hp ⊢
  exact ⟨mobiusAngle_neg_half_pi β ▸ strictMono_mobiusAngle h hp.1,
    mobiusAngle_half_pi β ▸ strictMono_mobiusAngle h hp.2⟩

/-- The Möbius angle is smooth. -/
theorem contDiff_mobiusAngle {β : ℝ} (h : |β| < 1) : ContDiff ℝ ∞ (mobiusAngle β) :=
  contDiff_id.add (contDiff_const.mul ((contDiff_const.mul contDiff_cos).div
    (contDiff_const.add (contDiff_const.mul contDiff_sin))
    fun p => (one_add_mul_sin_pos h p).ne').arctan)

/-- The unit complex number at twice the arctangent of `t` is `(1 + t i) / (1 - t i)`. -/
theorem exp_two_arctan (t : ℝ) :
    Complex.exp ((2 * arctan t : ℝ) * Complex.I) =
      (1 + (t : ℂ) * Complex.I) / (1 - (t : ℂ) * Complex.I) := by
  have hs : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hne : √(1 + t ^ 2) ≠ 0 := by positivity
  have h1 : Complex.exp ((arctan t : ℝ) * Complex.I) =
      (1 + (t : ℂ) * Complex.I) / (√(1 + t ^ 2) : ℂ) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_arctan,
      Real.sin_arctan]
    push_cast
    ring
  have hden : (1 - (t : ℂ) * Complex.I) ≠ 0 := fun e => by
    simpa using congrArg Complex.re e
  have hs' : ((√(1 + t ^ 2) : ℝ) : ℂ) ^ 2 = 1 + (t : ℂ) ^ 2 := by exact_mod_cast hs
  rw [show ((2 * arctan t : ℝ) : ℂ) * Complex.I = (arctan t : ℝ) * Complex.I +
      (arctan t : ℝ) * Complex.I by push_cast; ring, Complex.exp_add, h1, div_mul_div_comm,
    ← sq ((√(1 + t ^ 2) : ℝ) : ℂ), hs', div_eq_div_iff (by
      exact_mod_cast (show (1 : ℝ) + t ^ 2 ≠ 0 by positivity)) hden]
  linear_combination -((1 + (t : ℂ) * Complex.I) * (t : ℂ) ^ 2) * Complex.I_sq

/-- The Möbius map on the unit circle turns by the Möbius angle. -/
theorem mobius_exp {β : ℝ} (h : |β| < 1) (p : ℝ) :
    (Complex.exp (p * Complex.I) + Complex.I * β) /
        (1 - Complex.I * β * Complex.exp (p * Complex.I)) =
      Complex.exp (mobiusAngle β p * Complex.I) := by
  have hd := one_add_mul_sin_pos h p
  rw [mobiusAngle, Complex.ofReal_add, add_mul, Complex.exp_add, exp_two_arctan]
  set c := cos p
  set s := sin p
  set e := Complex.exp ((p : ℂ) * Complex.I) with he
  have he' : e = (c : ℂ) + (s : ℂ) * Complex.I := by
    rw [he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hsc : (s : ℂ) ^ 2 + (c : ℂ) ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq p
  have hd' : (1 + (β : ℂ) * s) ≠ 0 := by exact_mod_cast hd.ne'
  have k1 : 1 - Complex.I * β * e = (1 + (β : ℂ) * s) - (β : ℂ) * c * Complex.I := by
    rw [he']; linear_combination -(β : ℂ) * s * Complex.I_sq
  have k2 : e + Complex.I * β = e * ((1 + (β : ℂ) * s) + (β : ℂ) * c * Complex.I) := by
    rw [he']
    linear_combination -((β : ℂ) * Complex.I) * hsc - (β : ℂ) * s * c * Complex.I_sq
  have hden : (1 + (β : ℂ) * s) - (β : ℂ) * c * Complex.I ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0
    simp at this
    linarith
  rw [k1, k2, mul_div_assoc]
  congr 1
  push_cast
  field_simp

/-- On the unit circle the end angle is the Möbius map followed by a rotation. -/
theorem exp_endAngle {b : ℝ} (h : |b| < 1) (p : ℝ) :
    Complex.exp (endAngle b p * Complex.I) = Complex.exp ((-2 * arctan b : ℝ) * Complex.I) *
      ((Complex.exp (p * Complex.I) + Complex.I * b) /
        (1 - Complex.I * b * Complex.exp (p * Complex.I))) := by
  rw [mobius_exp h, ← Complex.exp_add, endAngle]
  push_cast
  ring_nf

/-! ### The twist -/

/-- The radial weight of the twist has absolute value below one. -/
theorem abs_twistWeight_lt {r b : ℝ} (hb : |b| < 1) (t : ℝ) : |b * step r (2 * r) t| < 1 := by
  rw [abs_mul, abs_of_nonneg Clasper.ModelBridge.step_nonneg]
  exact (mul_le_of_le_one_right (abs_nonneg b) Clasper.ModelBridge.step_le_one).trans_lt hb

/-- A complex number divided by its norm has norm at most one. -/
theorem norm_div_norm_le (z : ℂ) : ‖z / (‖z‖ : ℂ)‖ ≤ 1 := by
  rw [norm_div, Complex.norm_real, norm_norm]
  exact div_self_le_one _

/-- The denominator of the radial twist does not vanish. -/
theorem twist_den_ne {r b : ℝ} (hb : |b| < 1) (z : ℂ) :
    1 - Complex.I * ((b * step r (2 * r) ‖z‖ : ℝ) : ℂ) * (z / (‖z‖ : ℂ)) ≠ 0 := by
  intro e
  rw [sub_eq_zero] at e
  have := congrArg (‖·‖) e
  simp only [norm_one] at this
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at this
  nlinarith [mul_le_mul_of_nonneg_left (norm_div_norm_le z)
    (abs_nonneg (b * step r (2 * r) ‖z‖)), abs_twistWeight_lt (r := r) hb ‖z‖]

/-- The radial twist is the identity near the centre. -/
theorem radialTwist_of_norm_le {r : ℝ} (hr : 0 < r) (b : ℝ) {z : ℂ} (h : ‖z‖ ≤ r) :
    radialTwist r b z = z := by
  simp [radialTwist, Clasper.ModelBridge.step_eq_zero (by linarith : r < 2 * r) h]

/-- From the radius `2 r` on the twist turns by the Möbius angle. -/
theorem discTwist_polar {r b : ℝ} (hr : 0 < r) (hb : |b| < 1) {ρ : ℝ} (h : 2 * r ≤ ρ) (p : ℝ) :
    discTwist r b (ρ * Complex.exp (p * Complex.I)) =
      ρ * Complex.exp (endAngle b p * Complex.I) := by
  have hρ : (ρ : ℂ) ≠ 0 := by exact_mod_cast (show ρ ≠ 0 by linarith)
  have hn : ‖(ρ : ℂ) * Complex.exp (p * Complex.I)‖ = ρ := by
    simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos (show (0 : ℝ) < ρ by linarith)]
  rw [discTwist, radialTwist, hn, Clasper.ModelBridge.step_eq_one (by linarith) h, exp_endAngle hb,
    mul_div_cancel_left₀ _ hρ]
  push_cast
  ring

/-- Opposite parameters give twists conjugate by the antipodal map. -/
theorem radialTwist_neg (r b : ℝ) (z : ℂ) : radialTwist r (-b) (-z) = -radialTwist r b z := by
  simp only [radialTwist, norm_neg, neg_mul, Complex.ofReal_neg, mul_neg, neg_div, neg_neg]
  rw [← neg_add, neg_div]

/-- The radial twist keeps the distance from the centre. -/
theorem norm_radialTwist {r b : ℝ} (hb : |b| < 1) (z : ℂ) : ‖radialTwist r b z‖ = ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [radialTwist]
  have hp := Complex.norm_mul_exp_arg_mul_I z
  have hn : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  set s := b * step r (2 * r) ‖z‖ with hs
  have e : radialTwist r b z = (‖z‖ : ℂ) * Complex.exp (mobiusAngle s z.arg * Complex.I) := by
    rw [← mobius_exp (abs_twistWeight_lt hb _), radialTwist, ← hs]
    have hu : z / (‖z‖ : ℂ) = Complex.exp (z.arg * Complex.I) :=
      (eq_div_iff hn).2 (by rw [mul_comm]; exact hp) |>.symm
    rw [hu, show z + Complex.I * ((s * ‖z‖ : ℝ) : ℂ) =
      (‖z‖ : ℂ) * (Complex.exp (z.arg * Complex.I) + Complex.I * s) by
        push_cast; linear_combination -hp, mul_div_assoc]
  rw [e]
  simp [Complex.norm_exp_ofReal_mul_I]

/-- The twist with the opposite parameter undoes the twist. -/
theorem radialTwist_neg_twist {r b : ℝ} (hb : |b| < 1) (z : ℂ) :
    radialTwist r (-b) (radialTwist r b z) = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [radialTwist]
  have hn : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  have hT := norm_radialTwist (r := r) hb z
  have hden := twist_den_ne (r := r) hb z
  conv_lhs => rw [radialTwist, hT, radialTwist]
  have hq : (1 : ℂ) - ((b * step r (2 * r) ‖z‖ : ℝ) : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 (abs_twistWeight_lt hb _))).ne'
  push_cast at hden hq ⊢
  simp only [neg_mul] at hden hq ⊢
  set β := (b : ℂ) * (step r (2 * r) ‖z‖ : ℂ)
  set n := (‖z‖ : ℂ)
  set u := z / n
  have hz' : z = n * u := by rw [mul_div_cancel₀ _ hn]
  clear_value n u β
  rw [hz']
  have hden' : 1 - Complex.I * β * u ≠ 0 := hden
  have hA : (n * u + Complex.I * (β * n)) / (1 - Complex.I * β * u) / n =
      (u + Complex.I * β) / (1 - Complex.I * β * u) := by field_simp
  have e1 : 1 + Complex.I * β * ((u + Complex.I * β) / (1 - Complex.I * β * u)) =
      (1 - β ^ 2) / (1 - Complex.I * β * u) := by
    rw [eq_div_iff hden', add_mul, mul_assoc (Complex.I * β), div_mul_cancel₀ _ hden']
    linear_combination β ^ 2 * Complex.I_sq
  rw [hA, mul_neg Complex.I β, neg_mul, sub_neg_eq_add,
    e1, div_eq_iff (div_ne_zero hq hden'), mul_div_assoc', div_add' _ _ _ hden',
    div_left_inj' hden']
  linear_combination (n * β ^ 2 * u) * Complex.I_sq

/-- The radial twist is injective. -/
theorem radialTwist_injective {r b : ℝ} (hb : |b| < 1) : Injective (radialTwist r b) :=
  LeftInverse.injective (g := radialTwist r (-b)) (radialTwist_neg_twist hb)

/-- The twist keeps the side of the imaginary axis. -/
theorem re_radialTwist {r b : ℝ} (hb : |b| < 1) (z : ℂ) :
    ∃ k : ℝ, 0 < k ∧ (radialTwist r b z).re = k * z.re := by
  set β := b * step r (2 * r) ‖z‖ with hβ
  have h1 : 0 < 1 - β ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 (abs_twistWeight_lt hb _))
  have hden := twist_den_ne (r := r) hb z
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨1, one_pos, by simp [radialTwist]⟩
  have hn : ‖z‖ ≠ 0 := by simpa using hz
  refine ⟨(1 - β ^ 2) / Complex.normSq (1 - Complex.I * (β : ℂ) * (z / (‖z‖ : ℂ))),
    div_pos h1 (Complex.normSq_pos.2 hden), ?_⟩
  have hq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [radialTwist, ← hβ, Complex.div_re]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re,
    Complex.one_im, Complex.div_ofReal_re, Complex.div_ofReal_im]
  field_simp
  ring

/-- The radial twist is smooth. -/
theorem contDiff_radialTwist {r b : ℝ} (hr : 0 < r) (hb : |b| < 1) :
    ContDiff ℝ ∞ (radialTwist r b) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with w hw
    rw [radialTwist_of_norm_le hr b (mem_ball_zero_iff.1 hw).le, id]
  have hn : ContDiffAt ℝ ∞ (fun w : ℂ => (‖w‖ : ℝ)) z := contDiffAt_norm ℝ hz
  have hs : ContDiffAt ℝ ∞ (fun w : ℂ => b * step r (2 * r) ‖w‖) z :=
    contDiffAt_const.mul (Clasper.ModelBridge.contDiff_step.contDiffAt.comp z hn)
  have hu : ContDiffAt ℝ ∞ (fun w : ℂ => w / ((‖w‖ : ℝ) : ℂ)) z := by
    simp only [div_eq_mul_inv]
    exact contDiffAt_id.mul (((Complex.ofRealCLM.contDiff (n := ∞)).contDiffAt.comp z hn).inv
      (by simpa using hz))
  have hcast : ∀ {f : ℂ → ℝ}, ContDiffAt ℝ ∞ f z → ContDiffAt ℝ ∞ (fun w => (f w : ℂ)) z :=
    fun hf => (Complex.ofRealCLM.contDiff (n := ∞)).contDiffAt.comp z hf
  show ContDiffAt ℝ ∞ (fun w => radialTwist r b w) z
  simp only [radialTwist, div_eq_mul_inv (G := ℂ) (_ + _)]
  exact (contDiffAt_id.add (contDiffAt_const.mul (hcast (hs.mul hn)))).mul
    ((contDiffAt_const.sub ((contDiffAt_const.mul (hcast hs)).mul hu)).inv (twist_den_ne hb z))

/-- The twist of the disc is smooth. -/
theorem contDiff_discTwist {r b : ℝ} (hr : 0 < r) (hb : |b| < 1) :
    ContDiff ℝ ∞ (discTwist r b) :=
  contDiff_const.mul (contDiff_radialTwist hr hb)

/-- The twist of the disc is injective. -/
theorem discTwist_injective {r b : ℝ} (hb : |b| < 1) : Injective (discTwist r b) := fun _ _ h =>
  radialTwist_injective hb (mul_left_cancel₀ (Complex.exp_ne_zero _) h)

/-- The twist of the disc keeps the distance from the centre. -/
theorem norm_discTwist {r b : ℝ} (hb : |b| < 1) (z : ℂ) : ‖discTwist r b z‖ = ‖z‖ := by
  rw [discTwist, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_radialTwist hb, one_mul]

/-- A linear map multiplies cross products by the cross product of the images of `1` and `i`. -/
theorem cross_map (L : ℂ →L[ℝ] ℂ) (u v : ℂ) :
    cross (L u) (L v) = cross (L 1) (L Complex.I) * cross u v := by
  have e : ∀ w : ℂ, L w = w.re • L 1 + w.im • L Complex.I := fun w => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp [Complex.real_smul]
  rw [e u, e v]
  simp [cross]
  ring

/-- The Jacobian of the twist. -/
def twistDet (r b : ℝ) (z : ℂ) : ℝ :=
  cross (fderiv ℝ (discTwist r b) z 1) (fderiv ℝ (discTwist r b) z Complex.I)

/-- **The twist keeps the orientation.** -/
theorem twistDet_pos {r b : ℝ} (hr : 0 < r) (hb : |b| < 1) (z : ℂ) : 0 < twistDet r b z := by
  set e := Complex.exp ((-2 * arctan b : ℝ) * Complex.I) with he
  have hC := contDiff_discTwist hr hb
  have hne : ∀ w, twistDet r b w ≠ 0 := fun w h0 => by
    set L := fderiv ℝ (discTwist r b) w
    have hi : ContDiff ℝ ∞ fun v => radialTwist r (-b) (e⁻¹ * v) :=
      (contDiff_radialTwist hr (by rwa [abs_neg])).comp (contDiff_const.mul contDiff_id)
    have hl : (fun v => radialTwist r (-b) (e⁻¹ * v)) ∘ discTwist r b = id := funext fun v => by
      simp only [comp_apply, discTwist, id, ← he]
      rw [inv_mul_cancel_left₀ (he ▸ Complex.exp_ne_zero _), radialTwist_neg_twist hb]
    have hcomp := ((hi.differentiable (by simp) (discTwist r b w)).hasFDerivAt.comp w
      (hC.differentiable (by simp) w).hasFDerivAt).unique (hl ▸ hasFDerivAt_id w)
    have h1 : cross (1 : ℂ) Complex.I = 1 := by simp [cross]
    have a1 := DFunLike.congr_fun hcomp (1 : ℂ)
    have a2 := DFunLike.congr_fun hcomp Complex.I
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at a1 a2
    rw [← a1, ← a2, cross_map] at h1
    rw [twistDet] at h0
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  have hc : Continuous (twistDet r b) := by
    have h : ∀ v : ℂ, Continuous fun w => fderiv ℝ (discTwist r b) w v := fun v =>
      (hC.continuous_fderiv (by simp)).clm_apply continuous_const
    exact ((Complex.continuous_re.comp (h 1)).mul (Complex.continuous_im.comp (h Complex.I))).sub
      ((Complex.continuous_im.comp (h 1)).mul (Complex.continuous_re.comp (h Complex.I)))
  have h0 : 0 < twistDet r b 0 := by
    have hev : discTwist r b =ᶠ[𝓝 0] fun v => e * v := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with v hv
      rw [discTwist, radialTwist_of_norm_le hr b (mem_ball_zero_iff.1 hv).le]
    have hd : HasFDerivAt (fun v : ℂ => e * v) (ContinuousLinearMap.mul ℝ ℂ e) 0 :=
      (ContinuousLinearMap.mul ℝ ℂ e).hasFDerivAt
    rw [twistDet, hev.fderiv_eq, hd.fderiv]
    have : 0 < Complex.normSq e := Complex.normSq_pos.2 (he ▸ Complex.exp_ne_zero _)
    rw [Complex.normSq_apply] at this
    simp [cross]
    linarith
  by_contra hz
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (f := fun t : ℝ => twistDet r b (t • z)) zero_le_one
    (hc.comp (continuous_id.smul continuous_const)).continuousOn
    (show (0 : ℝ) ∈ Icc (twistDet r b ((1 : ℝ) • z)) (twistDet r b ((0 : ℝ) • z)) from
      ⟨by rw [one_smul]; exact not_lt.1 hz, by rw [zero_smul]; exact h0.le⟩)
  exact hne _ ht

end Manifold3.GraphLink
