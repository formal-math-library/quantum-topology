/-
The surface of a pointed matched circle with alternating pairs, mapped to the torus.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.SurfaceQuotient
import Mathlib.Tactic
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# The square with opposite sides glued

The disc is carried radially onto the square; when the pairs of a pointed matched circle with
four points alternate, two points of the polygon are one point of the surface exactly when their
images in the torus agree.

## Main results

* `BorderedFloer.TorusSurface.torusMap_glued`, `BorderedFloer.TorusSurface.mk_eq_of_torusMap`.
-/

open scoped Real
open Set BorderedFloer BorderedFloer.PointedMatchedCircle

namespace BorderedFloer.TorusSurface

variable {Z : PointedMatchedCircle 1}

/-- The relation joins points of the boundary circle only. -/
theorem norm_eq_one_of_isGlued {k : ℕ} {Z : PointedMatchedCircle k}
    {x y : Metric.closedBall (0 : ℂ) 1} (h : Z.IsGlued x y) :
    ‖(x : ℂ)‖ = 1 ∧ ‖(y : ℂ)‖ = 1 := by
  rcases h with ⟨p, u, -, hx, hy⟩ | ⟨hx, -, hy, -⟩
  · exact ⟨hx ▸ norm_sidePoint_eq p u, hy ▸ norm_sidePoint_eq _ _⟩
  · exact ⟨hx, hy⟩

/-- Along the sides of the square: a power of `i` times a point of the first quarter. -/
theorem square_side (p : Fin (4 * 1)) (u : ℝ) :
    sidePoint p u =
      Complex.I ^ (p : ℕ) * Complex.exp (((π * u / 2 : ℝ) : ℂ) * Complex.I) := by
  have h : ((2 * π * ((p : ℝ) + u) / ((4 * 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I =
      (p : ℕ) * (((π : ℝ) : ℂ) / 2 * Complex.I) +
        ((π * u / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [sidePoint, h, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]

/-- The radial map of the disc onto the square with the vertices `±1, ±I`. -/
noncomputable def toSquare (z : ℂ) : ℂ := (((‖z‖ / (|z.re| + |z.im|)) : ℝ) : ℂ) * z

/-- The two coordinates of the square along its sides. -/
noncomputable def squareCoord (z : ℂ) : ℝ × ℝ :=
  (((toSquare z).re + (toSquare z).im) / 2, ((toSquare z).re - (toSquare z).im) / 2)

/-- The taxicab norm of a non-zero number is positive. -/
theorem abs_add_abs_pos {z : ℂ} (hz : z ≠ 0) : 0 < |z.re| + |z.im| := by
  rcases eq_or_ne z.re 0 with h | h
  · have : z.im ≠ 0 := fun e => hz (Complex.ext h e)
    positivity
  · positivity

/-- The radial map is continuous. -/
theorem continuous_toSquare : Continuous toSquare := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · have hb : ∀ w : ℂ, ‖toSquare w‖ ≤ 1 * ‖w‖ := fun w => by
      rw [toSquare, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right
        (div_le_one_of_le₀ (Complex.norm_le_abs_re_add_abs_im w) (by positivity)) (norm_nonneg _)
    refine squeeze_zero_norm (fun w => ?_) (by simpa using (continuous_norm.tendsto (0 : ℂ))) |>
      (fun h => by simpa [ContinuousAt, toSquare] using h)
    simpa using hb w
  · unfold toSquare
    refine ContinuousAt.mul (Complex.continuous_ofReal.continuousAt.comp
      (ContinuousAt.div ?_ ?_ (abs_add_abs_pos hz).ne')) continuousAt_id <;> fun_prop

/-- The radial map carries the norm to the taxicab norm. -/
theorem toSquare_re_im (z : ℂ) : |(toSquare z).re| + |(toSquare z).im| = ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [toSquare]
  have h := abs_add_abs_pos hz
  simp only [toSquare, Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ ‖z‖ / (|z.re| + |z.im|) by positivity)]
  field_simp

/-- The radial map is injective. -/
theorem toSquare_injective : Function.Injective toSquare := by
  intro z w h
  have hn : ‖z‖ = ‖w‖ := by rw [← toSquare_re_im z, h, toSquare_re_im w]
  rcases eq_or_ne z 0 with rfl | hz
  · exact (norm_eq_zero.1 (by simpa using hn.symm)).symm
  have hw : w ≠ 0 := fun e => hz (norm_eq_zero.1 (by simpa [e] using hn))
  have hz' := abs_add_abs_pos hz
  have hw' := abs_add_abs_pos hw
  have hpz : 0 < ‖z‖ / (|z.re| + |z.im|) := div_pos (norm_pos_iff.2 hz) hz'
  have hpw : 0 < ‖w‖ / (|w.re| + |w.im|) := div_pos (norm_pos_iff.2 hw) hw'
  have he : ‖z‖ / (|z.re| + |z.im|) = ‖w‖ / (|w.re| + |w.im|) := by
    have := congrArg (fun v : ℂ => ‖v‖) h
    simp only [toSquare, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpw.le, hn] at this
    rw [Real.norm_of_nonneg (hn ▸ hpz).le] at this
    exact mul_right_cancel₀ (norm_pos_iff.2 hw).ne' (by rw [hn]; exact this)
  simp only [toSquare, ← he] at h
  exact mul_left_cancel₀ (by exact_mod_cast hpz.ne') h

/-- The radial map takes every value. -/
theorem toSquare_surjective (w : ℂ) : ∃ z, toSquare z = w := by
  rcases eq_or_ne w 0 with rfl | hw
  · exact ⟨0, by simp [toSquare]⟩
  have h := abs_add_abs_pos hw
  have hn := norm_pos_iff.2 hw
  refine ⟨((((|w.re| + |w.im|) / ‖w‖) : ℝ) : ℂ) * w, ?_⟩
  have ha : 0 < (|w.re| + |w.im|) / ‖w‖ := div_pos h hn
  rw [toSquare]
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_of_pos ha, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg ha.le]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← mul_add]
  convert one_mul w
  rw [← Complex.ofReal_one]
  congr 1
  field_simp

/-- The larger coordinate is half the norm. -/
theorem abs_squareCoord (z : ℂ) :
    max |(squareCoord z).1| |(squareCoord z).2| = ‖z‖ / 2 := by
  rw [← toSquare_re_im z, squareCoord]
  simp only
  rw [abs_div, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), max_div_div_right zero_le_two]
  congr 1
  rcases abs_cases (toSquare z).re with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases abs_cases (toSquare z).im with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
    rcases abs_cases ((toSquare z).re + (toSquare z).im) with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
    rcases abs_cases ((toSquare z).re - (toSquare z).im) with ⟨h4, h4'⟩ | ⟨h4, h4'⟩ <;>
    rw [h1, h2, h3, h4, max_def] <;> split_ifs <;> linarith

/-- The coordinates determine the point. -/
theorem squareCoord_injective : Function.Injective squareCoord := fun z w h => by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [squareCoord] at h1 h2
  exact toSquare_injective (Complex.ext (by linarith) (by linarith))

/-- The map of the disc onto the torus. -/
noncomputable def torusMap (x : Metric.closedBall (0 : ℂ) 1) : UnitAddCircle × UnitAddCircle :=
  (((squareCoord x).1 : UnitAddCircle), ((squareCoord x).2 : UnitAddCircle))

/-- A quarter turn turns the coordinates. -/
theorem squareCoord_mul_I (z : ℂ) :
    squareCoord (Complex.I * z) = ((squareCoord z).2, -(squareCoord z).1) := by
  have : toSquare (Complex.I * z) = Complex.I * toSquare z := by
    simp [toSquare, add_comm |z.re|]
    ring
  simp only [squareCoord, this, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ext <;> simp <;> ring

/-- The coordinates along the first side. -/
theorem squareCoord_exp {θ : ℝ} (hθ : θ ∈ Icc 0 (π / 2)) :
    squareCoord (Complex.exp ((θ : ℂ) * Complex.I)) =
      (1 / 2, (Real.cos θ - Real.sin θ) / (2 * (Real.cos θ + Real.sin θ))) := by
  have hc : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hs : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hp : 0 < Real.cos θ + Real.sin θ := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  simp only [squareCoord, toSquare, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.norm_exp_ofReal_mul_I,
    abs_of_nonneg hc, abs_of_nonneg hs]
  ext <;> simp only <;> field_simp

/-- The coordinates of the point at the proportion `u` of each side. -/
theorem squareCoord_side (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    let b := (Real.cos (π * u / 2) - Real.sin (π * u / 2)) /
      (2 * (Real.cos (π * u / 2) + Real.sin (π * u / 2)))
    squareCoord (sidePoint (0 : Fin (4 * 1)) u) = (1 / 2, b) ∧
      squareCoord (sidePoint (1 : Fin (4 * 1)) u) = (b, -(1 / 2)) ∧
      squareCoord (sidePoint (2 : Fin (4 * 1)) u) = (-(1 / 2), -b) ∧
      squareCoord (sidePoint (3 : Fin (4 * 1)) u) = (-b, 1 / 2) := by
  intro b
  have h := squareCoord_exp (θ := π * u / 2)
    ⟨by nlinarith [Real.pi_pos, hu.1], by nlinarith [Real.pi_pos, hu.2]⟩
  have h1 := squareCoord_mul_I (Complex.exp (((π * u / 2 : ℝ) : ℂ) * Complex.I))
  rw [h] at h1
  simp only [square_side]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using h
  · simpa using h1
  · have h2 := squareCoord_mul_I (Complex.I * Complex.exp (((π * u / 2 : ℝ) : ℂ) * Complex.I))
    rw [h1] at h2
    simpa [pow_succ, ← mul_assoc, Complex.I_mul_I] using h2
  · have h2 := squareCoord_mul_I (Complex.I * Complex.exp (((π * u / 2 : ℝ) : ℂ) * Complex.I))
    rw [h1] at h2
    have h3 := squareCoord_mul_I
      (Complex.I * (Complex.I * Complex.exp (((π * u / 2 : ℝ) : ℂ) * Complex.I)))
    rw [h2] at h3
    simpa [pow_succ, ← mul_assoc, Complex.I_mul_I, neg_mul] using h3

/-- The two halves are one point of the circle. -/
theorem coe_half : ((1 / 2 : ℝ) : UnitAddCircle) = ((-(1 / 2) : ℝ) : UnitAddCircle) := by
  rw [← AddCircle.coe_add_period (1 : ℝ) (-(1 / 2))]
  norm_num

/-- Numbers in the centred interval over one point of the circle. -/
theorem coe_eq_cases {a b : ℝ} (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2)
    (h : (a : UnitAddCircle) = b) :
    a = b ∨ a = 1 / 2 ∧ b = -(1 / 2) ∨ a = -(1 / 2) ∧ b = 1 / 2 := by
  obtain ⟨m, hm⟩ := (QuotientAddGroup.eq_iff_sub_mem.1 h :
    a - b ∈ AddSubgroup.zmultiples (1 : ℝ))
  simp only [zsmul_eq_mul, mul_one] at hm
  rw [abs_le] at ha hb
  have h1 : -1 ≤ m := by exact_mod_cast (show ((-1 : ℤ) : ℝ) ≤ m by push_cast; linarith)
  have h2 : m ≤ 1 := by exact_mod_cast
    (show (m : ℝ) ≤ ((1 : ℤ) : ℝ) by push_cast; linarith)
  interval_cases m <;> push_cast at hm
  · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)

/-- Both ends of the interval are over the half. -/
theorem coe_abs_half {a : ℝ} (h : |a| = 1 / 2) :
    (a : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
  rcases (abs_eq (by norm_num)).1 h with rfl | rfl
  · rfl
  · exact coe_half.symm

/-- The vertices of the square go to the vertices of the fundamental domain. -/
theorem abs_squareCoord_vertex {z : ℂ} (hn : ‖z‖ = 1) (h : z ^ (4 * 1) = 1) :
    |(squareCoord z).1| = 1 / 2 ∧ |(squareCoord z).2| = 1 / 2 := by
  have hri : z.re * z.im = 0 := by
    rcases eq_or_ne (z ^ 2) 1 with h' | h'
    · have := congrArg Complex.im h'
      simp [pow_two] at this
      linarith
    · have h2 : z ^ 2 = -1 := by
        have : (z ^ 2 - 1) * (z ^ 2 + 1) = 0 := by linear_combination h
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h'))
      have := congrArg Complex.im h2
      simp [pow_two] at this
      linarith
  have hs := toSquare_re_im z
  rw [hn] at hs
  have ht : (toSquare z).re * (toSquare z).im = 0 := by
    simp only [toSquare, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    linear_combination (‖z‖ / (|z.re| + |z.im|)) ^ 2 * hri
  simp only [squareCoord, abs_div, abs_two]
  rcases mul_eq_zero.1 ht with h0 | h0 <;> rw [h0] at hs ⊢ <;> simp at hs ⊢ <;> simp [hs]

/-- Glued points have the same image in the torus. -/
theorem torusMap_glued (hZ : ∀ p, Z.partner p = p + 2) (x y : Metric.closedBall (0 : ℂ) 1)
    (h : Z.IsGlued x y) : torusMap x = torusMap y := by
  rcases h with ⟨p, u, hu, hx, hy⟩ | ⟨hn, hx, hm, hy⟩
  · have hu' : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    obtain ⟨a0, a1, a2, a3⟩ := squareCoord_side u hu
    obtain ⟨b0, b1, b2, b3⟩ := squareCoord_side (1 - u) hu'
    have e : π * (1 - u) / 2 = π / 2 - π * u / 2 := by ring
    rw [hZ] at hy
    simp only [torusMap, hx, hy]
    have hb : ∀ c s : ℝ, (s - c) / (2 * (s + c)) = -((c - s) / (2 * (c + s))) := fun c s => by
      rw [add_comm s c, ← neg_div]; ring
    simp only [e, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub] at b0 b1 b2 b3
    rw [hb] at b0 b1 b2 b3
    obtain rfl | rfl | rfl | rfl :=
      (by decide : ∀ q : Fin (4 * 1), q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) p
    · simp only [a0, show (0 : Fin (4 * 1)) + 2 = 2 from rfl, b2, neg_neg, coe_half]
    · simp only [a1, show (1 : Fin (4 * 1)) + 2 = 3 from rfl, b3, neg_neg, coe_half]
    · simp only [a2, show (2 : Fin (4 * 1)) + 2 = 0 from rfl, b0, coe_half]
    · simp only [a3, show (3 : Fin (4 * 1)) + 2 = 1 from rfl, b1, coe_half]
  · obtain ⟨h1, h2⟩ := abs_squareCoord_vertex hn hx
    obtain ⟨h3, h4⟩ := abs_squareCoord_vertex hm hy
    simp only [torusMap, coe_abs_half h1, coe_abs_half h2, coe_abs_half h3, coe_abs_half h4]

/-- A point of the disc over the first side of the fundamental domain is on the first side. -/
theorem exists_side_zero {z : ℂ} (hz : ‖z‖ ≤ 1) (h : (squareCoord z).1 = 1 / 2) :
    ∃ u ∈ Icc (0 : ℝ) 1, z = sidePoint (0 : Fin (4 * 1)) u := by
  have hs := toSquare_re_im z
  have hsum : (toSquare z).re + (toSquare z).im = 1 := by
    simp only [squareCoord] at h
    linarith
  have hn : ‖z‖ = 1 := le_antisymm hz (by
    linarith [le_abs_self (toSquare z).re, le_abs_self (toSquare z).im])
  rw [hn] at hs
  have hre : 0 ≤ (toSquare z).re := abs_eq_self.1 (le_antisymm
    (by linarith [le_abs_self (toSquare z).im]) (le_abs_self _))
  have him : 0 ≤ (toSquare z).im := abs_eq_self.1 (le_antisymm
    (by linarith [le_abs_self (toSquare z).re]) (le_abs_self _))
  have hz0 : z ≠ 0 := fun e => by simp [e] at hn
  have hp : 0 < ‖z‖ / (|z.re| + |z.im|) := div_pos (norm_pos_iff.2 hz0) (abs_add_abs_pos hz0)
  simp only [toSquare, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at hre him
  have hre' : 0 ≤ z.re := nonneg_of_mul_nonneg_right hre hp
  have him' : 0 ≤ z.im := nonneg_of_mul_nonneg_right him hp
  have h1 : 0 ≤ z.arg := Complex.arg_nonneg_iff.2 him'
  have h2 : z.arg ≤ π / 2 := Complex.arg_le_pi_div_two_iff.2 (Or.inl hre')
  refine ⟨2 * z.arg / π, ⟨by positivity, (div_le_one Real.pi_pos).2 (by linarith)⟩, ?_⟩
  have e : π * (2 * z.arg / π) / 2 = z.arg := by field_simp
  have hmul := Complex.norm_mul_exp_arg_mul_I z
  rw [hn, Complex.ofReal_one, one_mul] at hmul
  rw [square_side, e]
  simpa using hmul.symm

/-- Two points over opposite points of the first and third sides are glued. -/
theorem mk_eq_of_fst (hZ : ∀ p, Z.partner p = p + 2) {x y : Metric.closedBall (0 : ℂ) 1}
    (ha : (squareCoord x).1 = 1 / 2) (ha' : (squareCoord y).1 = -(1 / 2))
    (hb : (squareCoord x).2 = (squareCoord y).2) :
    (Surface.mk x : Z.Surface) = Surface.mk y := by
  obtain ⟨u, hu, hx⟩ := exists_side_zero (mem_closedBall_zero_iff.1 x.2) ha
  refine Quot.sound (Or.inl ⟨0, u, hu, hx, ?_⟩)
  refine squareCoord_injective ?_
  have hu' : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  rw [hZ, show (0 : Fin (4 * 1)) + 2 = 2 from rfl,
    (squareCoord_side (1 - u) hu').2.2.1]
  rw [hx, (squareCoord_side u hu).1] at hb
  refine Prod.ext ha' (hb.symm.trans ?_)
  rw [show π * (1 - u) / 2 = π / 2 - π * u / 2 by ring, Real.cos_pi_div_two_sub,
    Real.sin_pi_div_two_sub, add_comm (Real.sin _), ← neg_div]
  ring

/-- Two points over opposite points of the second and fourth sides are glued. -/
theorem mk_eq_of_snd (hZ : ∀ p, Z.partner p = p + 2) {x y : Metric.closedBall (0 : ℂ) 1}
    (ha : (squareCoord x).2 = -(1 / 2)) (ha' : (squareCoord y).2 = 1 / 2)
    (hb : (squareCoord x).1 = (squareCoord y).1) :
    (Surface.mk x : Z.Surface) = Surface.mk y := by
  set w : ℂ := -Complex.I * x with hw
  have hxw : (x : ℂ) = Complex.I * w := by
    rw [hw, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  have hsq := squareCoord_mul_I w
  rw [← hxw] at hsq
  obtain ⟨u, hu, hu0⟩ := exists_side_zero (z := w)
    (by simpa [hw] using mem_closedBall_zero_iff.1 x.2) (by rw [hsq] at ha; simpa using ha)
  have hx : (x : ℂ) = sidePoint (1 : Fin (4 * 1)) u := by
    rw [hxw, hu0, square_side, square_side]
    simp
  refine Quot.sound (Or.inl ⟨1, u, hu, hx, ?_⟩)
  refine squareCoord_injective ?_
  have hu' : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  rw [hZ, show (1 : Fin (4 * 1)) + 2 = 3 from rfl,
    (squareCoord_side (1 - u) hu').2.2.2]
  rw [hx, (squareCoord_side u hu).2.1] at hb
  refine Prod.ext (hb.symm.trans ?_) ha'
  rw [show π * (1 - u) / 2 = π / 2 - π * u / 2 by ring, Real.cos_pi_div_two_sub,
    Real.sin_pi_div_two_sub, add_comm (Real.sin _), ← neg_div]
  ring

/-- A point over a corner of the fundamental domain is a vertex. -/
theorem vertex_of_abs_squareCoord {z : ℂ} (hz : ‖z‖ ≤ 1) (h1 : |(squareCoord z).1| = 1 / 2)
    (h2 : |(squareCoord z).2| = 1 / 2) : ‖z‖ = 1 ∧ z ^ (4 * 1) = 1 := by
  have hm := abs_squareCoord z
  rw [h1, h2, max_self] at hm
  have hn : ‖z‖ = 1 := by linarith
  refine ⟨hn, ?_⟩
  have hs := toSquare_re_im z
  rw [hn] at hs
  simp only [squareCoord, abs_div, abs_two] at h1 h2
  have ht : (toSquare z).re * (toSquare z).im = 0 := by
    have e1 := sq_abs ((toSquare z).re + (toSquare z).im)
    have e2 := sq_abs ((toSquare z).re - (toSquare z).im)
    rw [show |(toSquare z).re + (toSquare z).im| = 1 by linarith] at e1
    rw [show |(toSquare z).re - (toSquare z).im| = 1 by linarith] at e2
    linarith
  have hz0 : z ≠ 0 := fun e => by simp [e] at hn
  have hp : 0 < ‖z‖ / (|z.re| + |z.im|) := div_pos (norm_pos_iff.2 hz0) (abs_add_abs_pos hz0)
  simp only [toSquare, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at ht
  have hri : z.re * z.im = 0 := by
    have : (‖z‖ / (|z.re| + |z.im|)) ^ 2 * (z.re * z.im) = 0 := by linear_combination ht
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  have hsq : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn, one_pow]
  have h4 : z ^ 2 = ((z.re * z.re - z.im * z.im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [pow_two]; linarith
  rw [mul_one, show z ^ 4 = (z ^ 2) ^ 2 by ring, h4, ← Complex.ofReal_pow]
  exact_mod_cast show (z.re * z.re - z.im * z.im) ^ 2 = (1 : ℝ) by
    linear_combination (z.re * z.re + z.im * z.im + 1) * hsq - 4 * z.re * z.im * hri

/-- Points with the same image in the torus are glued. -/
theorem mk_eq_of_torusMap (hZ : ∀ p, Z.partner p = p + 2) {x y : Metric.closedBall (0 : ℂ) 1}
    (h : torusMap x = torusMap y) :
    (Surface.mk x : Z.Surface) = Surface.mk y := by
  have hle : ∀ z : Metric.closedBall (0 : ℂ) 1,
      |(squareCoord z).1| ≤ 1 / 2 ∧ |(squareCoord z).2| ≤ 1 / 2 := fun z => by
    have hm := abs_squareCoord (z : ℂ)
    have hz := mem_closedBall_zero_iff.1 z.2
    constructor <;>
      linarith [le_max_left |(squareCoord z).1| |(squareCoord z).2|,
        le_max_right |(squareCoord z).1| |(squareCoord z).2|]
  have h1 := coe_eq_cases (hle x).1 (hle y).1 (congrArg Prod.fst h)
  have h2 := coe_eq_cases (hle x).2 (hle y).2 (congrArg Prod.snd h)
  have hv : (|(squareCoord x).1| = 1 / 2 ∧ |(squareCoord x).2| = 1 / 2) →
      (|(squareCoord y).1| = 1 / 2 ∧ |(squareCoord y).2| = 1 / 2) →
      (Surface.mk x : Z.Surface) = Surface.mk y := fun hx hy => by
    obtain ⟨a, a'⟩ := vertex_of_abs_squareCoord (mem_closedBall_zero_iff.1 x.2) hx.1 hx.2
    obtain ⟨b, b'⟩ := vertex_of_abs_squareCoord (mem_closedBall_zero_iff.1 y.2) hy.1 hy.2
    exact Quot.sound (Or.inr ⟨a, a', b, b'⟩)
  rcases h1 with h1 | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases h2 with h2 | ⟨h2, h2'⟩ | ⟨h2, h2'⟩
  · exact congrArg _ (Subtype.ext (squareCoord_injective (Prod.ext h1 h2)))
  · exact (mk_eq_of_snd hZ h2' h2 h1.symm).symm
  · exact mk_eq_of_snd hZ h2 h2' h1
  · exact mk_eq_of_fst hZ h1 h1' h2
  · exact hv (by simp [h1, h2]) (by simp [h1', h2'])
  · exact hv (by simp [h1, h2]) (by simp [h1', h2'])
  · exact (mk_eq_of_fst hZ h1' h1 h2.symm).symm
  · exact hv (by simp [h1, h2]) (by simp [h1', h2'])
  · exact hv (by simp [h1, h2]) (by simp [h1', h2'])

end BorderedFloer.TorusSurface
