/-
A change of coordinates of space that straightens the rays at a point of the sphere.
-/
import Canon.Lemmas.CGP.UnitBall.Tube
import Canon.Lemmas.DefectTQFT.FRS.RoundSphere
import Canon.Lemmas.RibbonGraph.DiagramMap
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Straightening the rays at one point of the sphere

Two smooth maps of space for the filling of the disc with one boundary field.

* `twist`: turns about the third axis, by `π` near the origin and by `2 (r - 1)` at radius `r`
  near the sphere, so that it fixes the sphere and carries the curves `θ = 2 (1 - r)` of the
  horizontal plane to rays.
* `straight`: carries the rays through the cap around `(1, 0, 0)` to vertical segments of the cube
  that end on its top face, the point at radius `r` at the height `(1 + r) / 2`, and is affine
  where the first coordinate is at most `9 / 10`.

## Main results

* `DefectTQFT.FRS.SpiralFilling.cubeMap_injective`: their composite is injective.
* `DefectTQFT.FRS.SpiralFilling.straight_mem_openCube`: it takes the open ball into the open cube.
* `DefectTQFT.FRS.SpiralFilling.contDiffOn_unstraight`: the inverse is smooth on the image.
-/

open RibbonGraphB Set Real DefectTQFT.RoundSphere
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.SpiralFilling

/-- Space. -/
abbrev Space : Type := ℝ × ℝ × ℝ

/-- The open unit ball. -/
def openBall : Set Space := {p | sqLength p < 1}

theorem contDiff_sqLength : ContDiff ℝ ∞ sqLength := by
  unfold sqLength
  fun_prop

theorem isOpen_openBall : IsOpen openBall := isOpen_lt contDiff_sqLength.continuous continuous_const

/-- The derivative of a map of space along a line. -/
theorem hasDerivAt_line {f : Space → Space} {p : Space} (hf : DifferentiableAt ℝ f p) (v : Space) :
    HasDerivAt (fun t : ℝ => f (p + t • v)) (fderiv ℝ f p v) 0 := by
  have h : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h (by simp)

/-! ### The twist -/

/-- A smooth positive function of the square of a radius which is that square above `1 / 5`. -/
def softSq (s : ℝ) : ℝ := s + (1 - smoothTransition (10 * s - 1)) / 10

theorem softSq_pos {s : ℝ} (hs : 0 ≤ s) : 0 < softSq s := by
  unfold softSq
  rcases hs.eq_or_lt with h | h
  · subst h
    rw [smoothTransition.zero_of_nonpos (by norm_num)]
    norm_num
  · linarith [smoothTransition.le_one (10 * s - 1)]

theorem softSq_eq {s : ℝ} (hs : 1 / 5 ≤ s) : softSq s = s := by
  rw [softSq, smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The angle of the twist at the point `p`. -/
def angle (p : Space) : ℝ :=
  π + smoothTransition (20 * (sqLength p - 4 / 5)) * (2 * (sqrt (softSq (sqLength p)) - 1) - π)

theorem contDiff_angle : ContDiff ℝ ∞ angle := by
  have h0 : ∀ p, 0 ≤ sqLength p := fun p => by unfold sqLength; positivity
  have hs : ContDiff ℝ ∞ fun p => softSq (sqLength p) :=
    contDiff_sqLength.add ((contDiff_const.sub (smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_sqLength).sub contDiff_const))).div_const _)
  exact contDiff_const.add ((smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_sqLength.sub contDiff_const))).mul
      ((contDiff_const.mul ((hs.sqrt fun p => (softSq_pos (h0 p)).ne').sub contDiff_const)).sub
        contDiff_const))

theorem angle_of_le {p : Space} (h : sqLength p ≤ 4 / 5) : angle p = π := by
  rw [angle, smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem angle_of_ge {p : Space} (h : 17 / 20 ≤ sqLength p) :
    angle p = 2 * (sqrt (sqLength p) - 1) := by
  rw [angle, smoothTransition.one_of_one_le (by linarith), softSq_eq (by linarith)]
  ring

/-- The rotation about the third axis by the angle `a`. -/
def turn (a : ℝ) (p : Space) : Space :=
  (cos a * p.1 - sin a * p.2.1, sin a * p.1 + cos a * p.2.1, p.2.2)

theorem sqLength_turn (a : ℝ) (p : Space) : sqLength (turn a p) = sqLength p := by
  simp only [sqLength, turn]
  linear_combination (p.1 ^ 2 + p.2.1 ^ 2) * sin_sq_add_cos_sq a

theorem turn_turn (a b : ℝ) (p : Space) : turn a (turn b p) = turn (a + b) p := by
  simp only [turn, cos_add, sin_add, Prod.mk.injEq, and_true]
  constructor <;> ring

theorem turn_zero (p : Space) : turn 0 p = p := by
  simp [turn]

/-- The twist. -/
def twist (p : Space) : Space := turn (angle p) p

/-- The twist back. -/
def untwist (p : Space) : Space := turn (-angle p) p

theorem contDiff_turn {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun p => turn (f p) p := by
  unfold turn
  fun_prop

theorem contDiff_twist : ContDiff ℝ ∞ twist := contDiff_turn contDiff_angle

theorem contDiff_untwist : ContDiff ℝ ∞ untwist := contDiff_turn contDiff_angle.neg

theorem sqLength_twist (p : Space) : sqLength (twist p) = sqLength p := sqLength_turn _ p

theorem sqLength_untwist (p : Space) : sqLength (untwist p) = sqLength p := sqLength_turn _ p

theorem angle_congr {p q : Space} (h : sqLength p = sqLength q) : angle p = angle q := by
  simp only [angle, h]

theorem untwist_twist (p : Space) : untwist (twist p) = p := by
  rw [untwist, angle_congr (sqLength_twist p), twist, turn_turn, neg_add_cancel, turn_zero]

theorem twist_untwist (p : Space) : twist (untwist p) = p := by
  rw [twist, angle_congr (sqLength_untwist p), untwist, turn_turn, add_neg_cancel, turn_zero]

theorem untwist_of_sqLength_eq_one {p : Space} (h : sqLength p = 1) : untwist p = p := by
  rw [untwist, angle_of_ge (by linarith), h, sqrt_one, sub_self, mul_zero, neg_zero, turn_zero]

/-- The differential of a turn by a function of the length, in a direction. -/
theorem hasDerivAt_turn_sqLength (g : ℝ → ℝ) (p v : Space) {g' : ℝ}
    (hg : HasDerivAt g g' (sqLength p)) :
    HasDerivAt (fun t : ℝ => turn (g (sqLength (p + t • v))) (p + t • v))
      (turn (g (sqLength p)) v +
        (g' * (2 * (p.1 * v.1 + p.2.1 * v.2.1 + p.2.2 * v.2.2))) •
          ((-(sin (g (sqLength p)) * p.1) - cos (g (sqLength p)) * p.2.1,
            cos (g (sqLength p)) * p.1 - sin (g (sqLength p)) * p.2.1, 0) : Space)) 0 := by
  have h1 : ∀ a b : ℝ, HasDerivAt (fun t : ℝ => a + t * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have hs : HasDerivAt (fun t : ℝ => sqLength (p + t • v))
      (2 * (p.1 * v.1 + p.2.1 * v.2.1 + p.2.2 * v.2.2)) 0 := by
    refine ((((h1 p.1 v.1).pow 2).add ((h1 p.2.1 v.2.1).pow 2)).add
      ((h1 p.2.2 v.2.2).pow 2)).congr_deriv ?_
    simp
    ring
  have hg' : HasDerivAt g g' (sqLength (p + (0 : ℝ) • v)) := by simpa using hg
  have ha := hg'.comp (0 : ℝ) hs
  refine ((((ha.cos).mul (h1 p.1 v.1)).sub ((ha.sin).mul (h1 p.2.1 v.2.1))).prodMk
    ((((ha.sin).mul (h1 p.1 v.1)).add ((ha.cos).mul (h1 p.2.1 v.2.1))).prodMk
      (h1 p.2.2 v.2.2))).congr_deriv ?_
  simp only [turn, Function.comp_apply, zero_smul, add_zero, zero_mul, Prod.smul_mk, smul_eq_mul,
    Prod.mk_add_mk, mul_zero, Prod.mk.injEq, and_true]
  constructor <;> ring

/-- A turn by a function of the length keeps volume. -/
theorem det3_fderiv_turn_sqLength (g : ℝ → ℝ) (p : Space)
    (hg : DifferentiableAt ℝ g (sqLength p))
    (hf : DifferentiableAt ℝ (fun q => turn (g (sqLength q)) q) p) :
    det3 (fderiv ℝ (fun q => turn (g (sqLength q)) q) p (1, 0, 0))
      (fderiv ℝ (fun q => turn (g (sqLength q)) q) p (0, 1, 0))
      (fderiv ℝ (fun q => turn (g (sqLength q)) q) p (0, 0, 1)) = 1 := by
  have key : ∀ v, fderiv ℝ (fun q => turn (g (sqLength q)) q) p v = turn (g (sqLength p)) v +
      (deriv g (sqLength p) * (2 * (p.1 * v.1 + p.2.1 * v.2.1 + p.2.2 * v.2.2))) •
        ((-(sin (g (sqLength p)) * p.1) - cos (g (sqLength p)) * p.2.1,
          cos (g (sqLength p)) * p.1 - sin (g (sqLength p)) * p.2.1, 0) : Space) := fun v => by
    exact HasDerivAt.unique (hasDerivAt_line hf v)
      (hasDerivAt_turn_sqLength g p v hg.hasDerivAt)
  rw [key, key, key]
  simp only [det3, turn, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
  linear_combination sin_sq_add_cos_sq (g (sqLength p))

/-- The angle as a function of the square of the length. -/
def angleAt (s : ℝ) : ℝ :=
  π + smoothTransition (20 * (s - 4 / 5)) * (2 * (sqrt (softSq s) - 1) - π)

theorem differentiableAt_angleAt {s : ℝ} (hs : 0 ≤ s) : DifferentiableAt ℝ angleAt s := by
  have h : ContDiffAt ℝ ∞ softSq s := by
    unfold softSq
    exact (contDiff_id.add ((contDiff_const.sub (smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const))).div_const _)).contDiffAt
  have : ContDiffAt ℝ ∞ angleAt s :=
    contDiffAt_const.add ((smoothTransition.contDiffAt.comp s
      (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const))).mul
        ((contDiffAt_const.mul ((h.sqrt (softSq_pos hs).ne').sub contDiffAt_const)).sub
          contDiffAt_const))
  exact this.differentiableAt (by simp)

theorem det3_fderiv_untwist (p : Space) :
    det3 (fderiv ℝ untwist p (1, 0, 0)) (fderiv ℝ untwist p (0, 1, 0))
      (fderiv ℝ untwist p (0, 0, 1)) = 1 :=
  det3_fderiv_turn_sqLength (fun s => -angleAt s) p
    (differentiableAt_angleAt (by unfold sqLength; positivity)).neg
    (contDiff_untwist.differentiable (by simp) p)

/-! ### The straightening -/

/-- The cutoff: `0` up to `9 / 10` and `1` from `19 / 20`. -/
def cap (x : ℝ) : ℝ := smoothTransition (20 * (x - 9 / 10))

theorem contDiff_cap : ContDiff ℝ ∞ cap :=
  smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

theorem cap_of_le {x : ℝ} (h : x ≤ 9 / 10) : cap x = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem cap_of_ge {x : ℝ} (h : 19 / 20 ≤ x) : cap x = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem cap_nonneg (x : ℝ) : 0 ≤ cap x := smoothTransition.nonneg _

theorem cap_le_one (x : ℝ) : cap x ≤ 1 := smoothTransition.le_one _

/-- The width of the cone at first coordinate `x`. -/
def width (x : ℝ) : ℝ := 1 + cap x * (x - 1)

theorem le_width (x : ℝ) : 9 / 10 ≤ width x := by
  by_cases h : x ≤ 9 / 10
  · rw [width, cap_of_le h]
    norm_num
  · rw [width]
    nlinarith [cap_nonneg x, cap_le_one x]

theorem width_pos (x : ℝ) : 0 < width x := lt_of_lt_of_le (by norm_num) (le_width x)

theorem contDiff_width : ContDiff ℝ ∞ width :=
  contDiff_const.add (contDiff_cap.mul (contDiff_id.sub contDiff_const))

/-- The first step: the two small coordinates divided by the width. -/
def shear (p : Space) : Space := (p.2.1 / width p.1, p.2.2 / width p.1, p.1)

theorem contDiff_shear : ContDiff ℝ ∞ shear := by
  have hw : ContDiff ℝ ∞ fun p : Space => width p.1 := contDiff_width.comp contDiff_fst
  exact ((contDiff_fst.comp contDiff_snd).div hw fun p => (width_pos _).ne').prodMk
    (((contDiff_snd.comp contDiff_snd).div hw fun p => (width_pos _).ne').prodMk contDiff_fst)

/-- The secant of the direction `(1, a, b)`. -/
def secant (a b : ℝ) : ℝ := sqrt (1 + a ^ 2 + b ^ 2)

theorem one_le_secant (a b : ℝ) : 1 ≤ secant a b := by
  rw [secant, one_le_sqrt]
  nlinarith

/-- The height of the point `x` of the line of direction `(a, b)`. -/
def level3 (a b x : ℝ) : ℝ := x * (1 + cap x * (secant a b - 1))

theorem level3_strictMono (a b : ℝ) : StrictMono (level3 a b) := by
  intro x y hxy
  have hk : 0 ≤ secant a b - 1 := sub_nonneg.2 (one_le_secant a b)
  have hm : cap x ≤ cap y := smoothTransition.monotone (by linarith)
  have h1 : 0 < 1 + cap x * (secant a b - 1) := by nlinarith [cap_nonneg x]
  unfold level3
  by_cases hy : y ≤ 9 / 10
  · rw [cap_of_le hy, cap_of_le (hxy.le.trans hy)]
    linarith
  · have : 0 ≤ y * ((cap y - cap x) * (secant a b - 1)) :=
      mul_nonneg (by linarith) (mul_nonneg (sub_nonneg.2 hm) hk)
    nlinarith [mul_pos (sub_pos.2 hxy) h1]

/-- The second step: the heights, and the scaling into the cube. -/
def lift3 (q : Space) : Space :=
  (1 / 2 + q.1 / 4, 1 / 2 + q.2.1 / 4, (1 + level3 q.1 q.2.1 q.2.2) / 2)

theorem contDiff_lift3 : ContDiff ℝ ∞ lift3 := by
  have hs : ContDiff ℝ ∞ fun q : Space => secant q.1 q.2.1 :=
    ContDiff.sqrt (f := fun q : Space => 1 + q.1 ^ 2 + q.2.1 ^ 2) (by fun_prop)
      fun q => by positivity
  have hc : ContDiff ℝ ∞ fun q : Space => cap q.2.2 :=
    contDiff_cap.comp (contDiff_snd.comp contDiff_snd)
  unfold lift3 level3
  fun_prop

/-- The straightening. -/
def straight (p : Space) : Space := lift3 (shear p)

theorem contDiff_straight : ContDiff ℝ ∞ straight := contDiff_lift3.comp contDiff_shear

theorem straight_injective : Function.Injective straight := by
  intro p q h
  simp only [straight, lift3, shear, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : p.2.1 / width p.1 = q.2.1 / width q.1 := by linarith
  have e2 : p.2.2 / width p.1 = q.2.2 / width q.1 := by linarith
  rw [e1, e2] at h3
  have e : p.1 = q.1 := (level3_strictMono _ _).injective (by linarith)
  rw [e] at e1 e2
  have hw := (width_pos q.1).ne'
  exact Prod.ext e (Prod.ext ((div_left_inj' hw).1 e1) ((div_left_inj' hw).1 e2))

/-- Where the first coordinate is small the straightening is affine. -/
theorem straight_of_le {p : Space} (h : p.1 ≤ 9 / 10) :
    straight p = (1 / 2 + p.2.1 / 4, 1 / 2 + p.2.2 / 4, (1 + p.1) / 2) := by
  simp [straight, lift3, shear, level3, width, cap_of_le h]

/-- The ray through `(1, a, b)` becomes the vertical line over its direction. -/
theorem straight_ray {a b x : ℝ} (h : 19 / 20 ≤ x) :
    straight (x, x * a, x * b) = (1 / 2 + a / 4, 1 / 2 + b / 4, (1 + x * secant a b) / 2) := by
  have hx : x ≠ 0 := by linarith
  simp [straight, lift3, shear, level3, width, cap_of_ge h, mul_div_cancel_left₀ _ hx]

/-- The open ball goes into the open cube. -/
theorem straight_mem_openCube {p : Space} (hp : p ∈ openBall) : straight p ∈ openCube := by
  obtain ⟨x, y, t⟩ := p
  have hp' : x ^ 2 + y ^ 2 + t ^ 2 < 1 := hp
  have hw := le_width x
  have ha : ∀ z, z ^ 2 < 1 → |z / width x| < 2 := fun z hz => by
    rw [abs_div, abs_of_pos (width_pos x), div_lt_iff₀ (width_pos x)]
    nlinarith [sq_abs z, abs_nonneg z]
  obtain ⟨ha1, ha2⟩ := abs_lt.1 (ha y (by nlinarith))
  obtain ⟨hb1, hb2⟩ := abs_lt.1 (ha t (by nlinarith))
  have hlev : -1 < level3 (y / width x) (t / width x) x ∧
      level3 (y / width x) (t / width x) x < 1 := by
    by_cases hx : x ≤ 9 / 10
    · rw [level3, cap_of_le hx]
      constructor <;> nlinarith
    · have hk : 0 ≤ secant (y / width x) (t / width x) - 1 := sub_nonneg.2 (one_le_secant _ _)
      have hup : level3 (y / width x) (t / width x) x ≤ x * secant (y / width x) (t / width x) := by
        unfold level3
        nlinarith [cap_le_one x, cap_nonneg x,
          mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ x by linarith) (sub_nonneg.2 (cap_le_one x))) hk]
      have hlow : 0 ≤ level3 (y / width x) (t / width x) x :=
        mul_nonneg (by linarith) (by nlinarith [cap_nonneg x])
      refine ⟨by linarith, hup.trans_lt ?_⟩
      have hwx : x ≤ width x := by
        unfold width
        nlinarith [cap_le_one x]
      have hsq : (x * secant (y / width x) (t / width x)) ^ 2 < 1 := by
        rw [mul_pow, secant, sq_sqrt (by positivity)]
        have h1 : ∀ z, x ^ 2 * (z / width x) ^ 2 ≤ z ^ 2 := fun z => by
          rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos (width_pos x) 2)]
          have : x ^ 2 ≤ width x ^ 2 := pow_le_pow_left₀ (by linarith) hwx 2
          nlinarith [sq_nonneg z]
        nlinarith [h1 y, h1 t]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ x by linarith)
        (zero_le_one.trans (one_le_secant (y / width x) (t / width x)))]
  simp only [straight, lift3, shear, openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> linarith [hlev.1, hlev.2]

/-- The differential of the straightening, up to what the determinant does not see. -/
theorem det3_fderiv_straight_pos (p : Space) :
    0 < det3 (fderiv ℝ straight p (1, 0, 0)) (fderiv ℝ straight p (0, 1, 0))
      (fderiv ℝ straight p (0, 0, 1)) := by
  have hs : ∀ v, fderiv ℝ straight p v = fderiv ℝ lift3 (shear p) (fderiv ℝ shear p v) :=
    fun v => by
      rw [show straight = lift3 ∘ shear from rfl,
        fderiv_comp p (contDiff_lift3.differentiable (by simp) _)
          (contDiff_shear.differentiable (by simp) p)]
      rfl
  rw [hs, hs, hs, det3_map]
  refine mul_pos ?_ ?_
  · set q := shear p
    have hline : ∀ v : Space,
        HasDerivAt (fun t : ℝ => lift3 (q + t • v)) (fderiv ℝ lift3 q v) 0 := fun v =>
      hasDerivAt_line (contDiff_lift3.differentiable (by simp) q) v
    have hlev : ∀ a b, ContDiff ℝ ∞ (level3 a b) := fun a b =>
      contDiff_id.mul (contDiff_const.add (contDiff_cap.mul contDiff_const))
    have hd : ∀ v : Space, v.2.2 = 0 →
        (fderiv ℝ lift3 q v).1 = v.1 / 4 ∧ (fderiv ℝ lift3 q v).2.1 = v.2.1 / 4 := fun v _ => by
      have h := hline v
      have e1 : HasDerivAt (fun t : ℝ => 1 / 2 + (q.1 + t * v.1) / 4) (v.1 / 4) 0 := by
        simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add q.1).div_const
          4).const_add (1 / 2)
      have e2 : HasDerivAt (fun t : ℝ => 1 / 2 + (q.2.1 + t * v.2.1) / 4) (v.2.1 / 4) 0 := by
        simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const v.2.1).const_add q.2.1).div_const
          4).const_add (1 / 2)
      exact ⟨HasDerivAt.unique (hasFDerivAt_fst.comp_hasDerivAt (0 : ℝ) h) e1,
        HasDerivAt.unique (hasFDerivAt_fst.comp_hasDerivAt (0 : ℝ)
          (hasFDerivAt_snd.comp_hasDerivAt (0 : ℝ) h)) e2⟩
    have h3 : fderiv ℝ lift3 q (0, 0, 1) = (0, 0, deriv (level3 q.1 q.2.1) q.2.2 / 2) := by
      have h' : HasDerivAt (fun t : ℝ => lift3 (q + t • ((0, 0, 1) : Space)))
          (0, 0, deriv (level3 q.1 q.2.1) q.2.2 / 2) 0 := by
        have hx : HasDerivAt (fun t : ℝ => level3 q.1 q.2.1 (q.2.2 + t))
            (deriv (level3 q.1 q.2.1) q.2.2) 0 := by
          have := ((hlev q.1 q.2.1).differentiable (by simp) (q.2.2 + 0)).hasDerivAt.comp
            (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add q.2.2)
          simpa [Function.comp_def] using this
        refine ((hasDerivAt_const (0 : ℝ) (1 / 2 + q.1 / 4)).prodMk
          ((hasDerivAt_const (0 : ℝ) (1 / 2 + q.2.1 / 4)).prodMk
            ((hx.const_add 1).div_const 2))).congr_of_eventuallyEq (Filter.Eventually.of_forall
              fun t => ?_)
        simp [lift3]
      exact (hline _).unique h'
    have hpos : 0 < deriv (level3 q.1 q.2.1) q.2.2 := by
      set a := q.1
      set b := q.2.1
      set x := q.2.2
      have hd : HasDerivAt (level3 a b)
          (1 + cap x * (secant a b - 1) + x * (deriv cap x * (secant a b - 1))) x := by
        refine ((hasDerivAt_id x).mul ((((contDiff_cap.differentiable (by simp) x).hasDerivAt
          ).mul_const (secant a b - 1)).const_add 1)).congr_deriv ?_
        simp
      rw [hd.deriv]
      have hk : 0 ≤ secant a b - 1 := sub_nonneg.2 (one_le_secant a b)
      have hcap : Monotone cap := fun u w h => smoothTransition.monotone (by linarith)
      by_cases hx : 0 ≤ x
      · have := mul_nonneg hx (mul_nonneg (hcap.deriv_nonneg (x := x)) hk)
        nlinarith [cap_nonneg x]
      · have e : deriv cap x = 0 := by
          have : cap =ᶠ[𝓝 x] fun _ => 0 := by
            filter_upwards [Iio_mem_nhds (show x < 9 / 10 by linarith)] with u hu
            exact cap_of_le hu.le
          rw [this.deriv_eq, deriv_const]
        rw [e, cap_of_le (by linarith)]
        simp
    obtain ⟨a1, a2⟩ := hd (1, 0, 0) rfl
    obtain ⟨b1, b2⟩ := hd (0, 1, 0) rfl
    simp only [det3, a1, a2, b1, b2, h3]
    linarith
  · have hline : ∀ v : Space,
        HasDerivAt (fun t : ℝ => shear (p + t • v)) (fderiv ℝ shear p v) 0 := fun v =>
      hasDerivAt_line (contDiff_shear.differentiable (by simp) p) v
    have h2 : fderiv ℝ shear p (0, 1, 0) = (1 / width p.1, 0, 0) := by
      refine (hline _).unique ?_
      refine (((((hasDerivAt_id (0 : ℝ)).const_add p.2.1).div_const (width p.1)).prodMk
        ((hasDerivAt_const (0 : ℝ) (p.2.2 / width p.1)).prodMk
          (hasDerivAt_const (0 : ℝ) p.1))).congr_of_eventuallyEq (Filter.Eventually.of_forall
            fun t => ?_))
      simp [shear]
    have h3 : fderiv ℝ shear p (0, 0, 1) = (0, 1 / width p.1, 0) := by
      refine (hline _).unique ?_
      refine ((((hasDerivAt_const (0 : ℝ) (p.2.1 / width p.1)).prodMk
        ((((hasDerivAt_id (0 : ℝ)).const_add p.2.2).div_const (width p.1)).prodMk
          (hasDerivAt_const (0 : ℝ) p.1)))).congr_of_eventuallyEq (Filter.Eventually.of_forall
            fun t => ?_))
      simp [shear]
    have h1 : (fderiv ℝ shear p (1, 0, 0)).2.2 = 1 := by
      refine HasDerivAt.unique (hasFDerivAt_snd.comp_hasDerivAt (0 : ℝ)
        (hasFDerivAt_snd.comp_hasDerivAt (0 : ℝ) (hline ((1, 0, 0) : Space)))) ?_
      simpa [shear, Function.comp_def] using (hasDerivAt_id (0 : ℝ)).const_add p.1
    simp only [det3, h2, h3, h1]
    have := mul_pos (one_div_pos.2 (width_pos p.1)) (one_div_pos.2 (width_pos p.1))
    nlinarith

/-- The inverse of the straightening on the image of the open ball. -/
def unstraight : Space → Space := Function.invFunOn straight openBall

theorem unstraight_straight {p : Space} (hp : p ∈ openBall) : unstraight (straight p) = p :=
  straight_injective.injOn.leftInvOn_invFunOn hp

/-- The image of the open ball. -/
def chartNhd : Set Space := straight '' openBall

theorem hasStrictFDerivAt_straight (p : Space) :
    HasStrictFDerivAt straight ((LinearEquiv.ofInjectiveEndo
      (fderiv ℝ straight p : Space →ₗ[ℝ] Space)
        (injective_of_det3_pos _ (det3_fderiv_straight_pos p))).toContinuousLinearEquiv :
          Space →L[ℝ] Space) p := by
  have e : ((LinearEquiv.ofInjectiveEndo (fderiv ℝ straight p : Space →ₗ[ℝ] Space)
      (injective_of_det3_pos _ (det3_fderiv_straight_pos p))).toContinuousLinearEquiv :
        Space →L[ℝ] Space) = fderiv ℝ straight p := ContinuousLinearMap.ext fun _ => rfl
  rw [e]
  exact contDiff_straight.contDiffAt.hasStrictFDerivAt (by simp)

theorem isOpen_chartNhd : IsOpen chartNhd := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hp, rfl⟩
  rw [← (hasStrictFDerivAt_straight p).map_nhds_eq_of_equiv]
  exact Filter.image_mem_map (isOpen_openBall.mem_nhds hp)

theorem unstraight_mem {q : Space} (hq : q ∈ chartNhd) :
    unstraight q ∈ openBall ∧ straight (unstraight q) = q := by
  obtain ⟨p, hp, rfl⟩ := hq
  rw [unstraight_straight hp]
  exact ⟨hp, rfl⟩

theorem contDiffOn_unstraight : ContDiffOn ℝ ∞ unstraight chartNhd := by
  rintro _ ⟨p, hp, rfl⟩
  have hs := hasStrictFDerivAt_straight p
  have hg := contDiff_straight.contDiffAt.to_localInverse hs.hasFDerivAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  refine (hg.congr_of_eventuallyEq ?_).contDiffWithinAt
  have hmem : ∀ᶠ q in 𝓝 (straight p), hs.localInverse straight _ p q ∈ openBall :=
    hs.localInverse_continuousAt (by
      rw [hs.localInverse_apply_image]
      exact isOpen_openBall.mem_nhds hp)
  filter_upwards [hmem, hs.eventually_right_inverse] with q hq hq'
  conv_lhs => rw [← hq']
  exact unstraight_straight hq

/-- The twist followed by the straightening. -/
def cubeMap (p : Space) : Space := straight (twist p)

theorem contDiff_cubeMap : ContDiff ℝ ∞ cubeMap := contDiff_straight.comp contDiff_twist

theorem cubeMap_injective : Function.Injective cubeMap :=
  straight_injective.comp (Function.LeftInverse.injective untwist_twist)

theorem untwist_unstraight_cubeMap {p : Space} (hp : p ∈ openBall) :
    untwist (unstraight (cubeMap p)) = p := by
  rw [cubeMap, unstraight_straight (by rwa [openBall, mem_ofPred_eq, sqLength_twist]),
    untwist_twist]

theorem cubeMap_mem {p : Space} (hp : p ∈ openBall) : cubeMap p ∈ chartNhd :=
  mem_image_of_mem straight (by rwa [openBall, mem_ofPred_eq, sqLength_twist])

/-- The middle plane. -/
theorem cubeMap_middle (x y : ℝ) : (cubeMap (x, y, 0)).2.1 = 1 / 2 := by
  simp [cubeMap, straight, lift3, shear, twist, turn]

/-- Near the middle of space the composite is affine. -/
theorem cubeMap_of_le {p : Space} (h : sqLength p ≤ 4 / 5) :
    cubeMap p = (1 / 2 - p.2.1 / 4, 1 / 2 + p.2.2 / 4, (1 - p.1) / 2) := by
  have e : twist p = (-p.1, -p.2.1, p.2.2) := by simp [twist, turn, angle_of_le h]
  rw [cubeMap, e, straight_of_le]
  · simp [sub_eq_add_neg, neg_div]
  · show -p.1 ≤ 9 / 10
    have : p.1 ^ 2 ≤ 4 / 5 := by unfold sqLength at h; nlinarith
    nlinarith

end DefectTQFT.FRS.SpiralFilling

end
