/-
The closed three-ball as the union of two solid tori that meet in a torus with one hole.
-/
import Canon.BorderedFloer.Models.BallModel
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-!
# Two solid tori in the ball

The open ball is the three-sphere `‖a‖² + ‖b‖² = 2` in the complex plane times itself, without the
point `(1, 1)`.  The torus `‖a‖ = ‖b‖`, with the equator of the ball in place of this point, cuts
the ball into an upper piece `‖a‖ ≤ ‖b‖`, which contains the upper half of the sphere, and a lower
one.  When points are pushed away from `(1, 1)`, the upper piece fills the solid torus
`‖a‖ ≤ ‖b‖`; a half turn exchanges the pieces.

## Main results

* `BorderedFloer.CliffordBall.point_spec`: the point of the open ball with given coordinates.
* `BorderedFloer.CliffordBall.exists_homeomorph_upper`,
  `BorderedFloer.CliffordBall.exists_homeomorph_lower`: the two pieces are solid tori.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Manifold.ClosedBall BorderedFloer.BallModel

noncomputable section

namespace BorderedFloer.CliffordBall

/-- Pulling the point `(x', y')` of the unit circle towards the horizontal axis moves it to the
side by a bounded amount. -/
theorem sub_le_of_stretched {x y x' y' m l : ℝ} (h : x ^ 2 + y ^ 2 = 1) (h' : x' ^ 2 + y' ^ 2 = 1)
    (hm : 0 < m) (hl : 0 ≤ l) (hl1 : l ≤ 1) (hx : x = m * x') (hy : y = m * (l * y')) :
    x - l ^ 2 * x' ≤ 1 - l ^ 2 := by
  have hk : 0 ≤ l ^ 2 := sq_nonneg l
  have hk1 : l ^ 2 ≤ 1 := by nlinarith
  have hx1 : x' ≤ 1 := by nlinarith [sq_nonneg y']
  have hx2 : -1 ≤ x' := by nlinarith [sq_nonneg y']
  have hm2 : m ^ 2 * (l ^ 2 + (1 - l ^ 2) * x' ^ 2) = 1 := by
    rw [hx, hy] at h
    linear_combination h - m ^ 2 * l ^ 2 * h'
  rcases le_or_gt x' 0 with h0 | h0
  · have hm1 : 1 ≤ m := by
      by_contra hlt
      have : m ^ 2 < 1 := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.2 hk1) (sub_nonneg.2 (show x' ^ 2 ≤ 1 by nlinarith))]
    nlinarith
  · set s := l ^ 2 + (1 - l ^ 2) * x' with hs
    have hs0 : 0 ≤ s := by positivity
    have h1 : m * s ≤ 1 := by
      refine abs_le_one_iff_mul_self_le_one.2 ?_ |>.trans' (le_abs_self _)
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg m) (mul_nonneg hk (sub_nonneg.2 hk1)))
        (sq_nonneg (1 - x'))]
    have h2 : x' ≤ (1 - l ^ 2 + l ^ 2 * x') * s := by
      nlinarith [mul_nonneg (mul_nonneg hk (sub_nonneg.2 hk1)) (sq_nonneg (1 - x'))]
    have h3 : 0 ≤ 1 - l ^ 2 + l ^ 2 * x' := by positivity
    rw [hx]
    nlinarith [mul_le_mul_of_nonneg_left h1 h3, mul_le_mul_of_nonneg_left h2 hm.le]

/-! ### The two coordinates -/

/-- The distance of a point of the ball from the sphere, on the hemisphere above it. -/
def depth (y : ClosedBall 3) : ℝ := √(1 - ‖y.val‖ ^ 2)

/-- The first of two complex coordinates, which carry the open ball onto a three-sphere of radius
`√2` without the point `(1, 1)`. -/
def left (y : ClosedBall 3) : ℂ :=
  ⟨1 - 2 * depth y ^ 2 - 2 * depth y * y.val 0, 2 * depth y * (y.val 1 + y.val 2)⟩

/-- The second of the two complex coordinates. -/
def right (y : ClosedBall 3) : ℂ :=
  ⟨1 - 2 * depth y ^ 2 + 2 * depth y * y.val 0, 2 * depth y * (y.val 1 - y.val 2)⟩

/-- The function that is positive where the second coordinate is the longer one, and on the upper
half of the sphere. -/
def side (y : ClosedBall 3) : ℝ :=
  (1 - 2 * depth y ^ 2) * y.val 0 - 2 * depth y * (y.val 1 * y.val 2)

/-- The depth and the coordinates of a point. -/
theorem depth_spec (y : ClosedBall 3) : 0 ≤ depth y ∧
    depth y ^ 2 + y.val 0 ^ 2 + y.val 1 ^ 2 + y.val 2 ^ 2 = 1 := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  have h : ‖y.val‖ ^ 2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).2 y.norm_val_le
  rw [depth, Real.sq_sqrt (by linarith), norm_sq_eq]
  ring

/-- The depth is continuous. -/
theorem continuous_depth : Continuous depth :=
  Real.continuous_sqrt.comp (continuous_const.sub ((continuous_norm.comp continuous_val).pow 2))

/-- The coordinates of a point are continuous. -/
theorem continuous_coord (i : Fin 3) : Continuous fun y : ClosedBall 3 => y.val i :=
  (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp continuous_val

/-- Only the points of the sphere have depth zero. -/
theorem depth_eq_zero {y : ClosedBall 3} : depth y = 0 ↔ ‖y.val‖ = 1 := by
  have h : ‖y.val‖ ^ 2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).2 y.norm_val_le
  rw [depth, Real.sqrt_eq_zero (by linarith), sub_eq_zero, eq_comm,
    pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

/-- The squares of the norms of the coordinates. -/
theorem norm_spec (y : ClosedBall 3) : ‖left y‖ ^ 2 + ‖right y‖ ^ 2 = 2 ∧
    ‖right y‖ ^ 2 - ‖left y‖ ^ 2 = 8 * depth y * side y := by
  obtain ⟨-, h⟩ := depth_spec y
  simp only [Complex.sq_norm, Complex.normSq_apply, left, right, side]
  constructor
  · linear_combination (8 * depth y ^ 2) * h
  · ring

/-- The point of three-space with two given coordinates. -/
def spacePoint (a b : ℂ) : E3 :=
  (2 - a.re - b.re)⁻¹ • vec (b.re - a.re) (a.im + b.im) (a.im - b.im)

/-- The point of the open ball with two given coordinates. -/
def point (a b : ℂ) : ClosedBall 3 := ballPoint (spacePoint a b)

/-- The depth of a point of the open ball. -/
theorem depth_ballPoint (w : E3) : depth (ballPoint w) = factor w := by
  have hp : 0 < 1 + ‖w‖ ^ 2 := by positivity
  have h : 1 - ‖(ballPoint w).val‖ ^ 2 = factor w ^ 2 := by
    change 1 - ‖factor w • w‖ ^ 2 = _
    rw [norm_smul, Real.norm_of_nonneg (factor_pos w).le, mul_pow, factor, inv_pow,
      Real.sq_sqrt hp.le]
    field_simp
    ring
  rw [depth, h, Real.sqrt_sq (factor_pos w).le]

/-- The coordinates of a point given by its coordinates. -/
theorem point_spec {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 2) (hab : a.re + b.re < 2) :
    4 * depth (point a b) ^ 2 = 2 - a.re - b.re ∧ left (point a b) = a ∧ right (point a b) = b := by
  have hD : 0 < 2 - a.re - b.re := by linarith
  have hw : 1 + ‖spacePoint a b‖ ^ 2 = 4 / (2 - a.re - b.re) := by
    simp only [Complex.sq_norm, Complex.normSq_apply] at h
    rw [norm_sq_eq]
    simp only [spacePoint, PiLp.smul_apply, vec_apply, smul_eq_mul]
    field_simp
    linear_combination 2 * h
  have hf : factor (spacePoint a b) ^ 2 = (2 - a.re - b.re) / 4 := by
    rw [factor, inv_pow, Real.sq_sqrt (by positivity), hw, inv_div]
  have hd : depth (point a b) ^ 2 = (2 - a.re - b.re) / 4 := by rw [point, depth_ballPoint, hf]
  have hv : ∀ i, depth (point a b) * (point a b).val i =
      (2 - a.re - b.re) / 4 * spacePoint a b i := fun i => by
    change _ * (factor (spacePoint a b) * spacePoint a b i) = _
    rw [point, depth_ballPoint, ← hf]
    ring
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  simp only [spacePoint, PiLp.smul_apply, vec_apply, smul_eq_mul] at h0 h1 h2
  field_simp at h0 h1 h2
  refine ⟨by rw [hd]; ring, Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩ <;> simp only [left, right]
  · linear_combination -2 * hd - (1 / 2) * h0
  · linear_combination (1 / 2) * h1 + (1 / 2) * h2
  · linear_combination -2 * hd + (1 / 2) * h0
  · linear_combination (1 / 2) * h1 - (1 / 2) * h2

/-- A point of the open ball is given by its coordinates. -/
theorem point_left_right {y : ClosedBall 3} (hy : ‖y.val‖ < 1) : point (left y) (right y) = y := by
  have hd : 0 < depth y := (depth_spec y).1.lt_of_ne fun h => hy.ne (depth_eq_zero.1 h.symm)
  have h : spacePoint (left y) (right y) = (depth y)⁻¹ • y.val := by
    have e : 2 - (left y).re - (right y).re = 4 * depth y ^ 2 := by simp only [left, right]; ring
    rw [spacePoint, e]
    ext i
    fin_cases i <;> simp [left, right, vec] <;> field_simp <;> ring
  rw [point, h]
  exact ballPoint_grow hy

/-- The upper piece of the ball. -/
def upper : Set (ClosedBall 3) := {y | 0 ≤ side y}

/-- In the upper piece the second coordinate is not the shorter one. -/
theorem norm_left_le {y : ClosedBall 3} (hy : y ∈ upper) : ‖left y‖ ≤ 1 ∧ 1 ≤ ‖right y‖ := by
  obtain ⟨h0, -⟩ := depth_spec y
  obtain ⟨h1, h2⟩ := norm_spec y
  have h3 : 0 ≤ 8 * depth y * side y := mul_nonneg (by positivity) hy
  constructor <;> nlinarith [norm_nonneg (left y), norm_nonneg (right y)]

/-- In the upper piece the two coordinates have the same norm on the surface and on the sphere. -/
theorem norm_left_eq_one_iff {y : ClosedBall 3} :
    ‖left y‖ = 1 ↔ side y = 0 ∨ ‖y.val‖ = 1 := by
  obtain ⟨h1, h2⟩ := norm_spec y
  rw [← depth_eq_zero, or_comm, ← mul_eq_zero]
  constructor
  · intro h
    rw [h] at h1 h2
    linarith
  · intro h
    have : ‖left y‖ ^ 2 = 1 := by linarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

/-! ### The solid torus -/

/-- The first coordinate pushed away from the point `(1, 1)`. -/
def wideLeft (y : ClosedBall 3) : ℂ :=
  ⟨1 - 2 * depth y ^ 2 - 2 * depth y * y.val 0, (2 * depth y + 1) * (y.val 1 + y.val 2)⟩

/-- The second coordinate pushed away from the point `(1, 1)`. -/
def wideRight (y : ClosedBall 3) : ℂ :=
  ⟨1 - 2 * depth y ^ 2 + 2 * depth y * y.val 0, (2 * depth y + 1) * (y.val 1 - y.val 2)⟩

/-- The coordinates and those pushed away vanish together. -/
theorem wide_eq_zero (y : ClosedBall 3) :
    (wideLeft y = 0 ↔ left y = 0) ∧ (wideRight y = 0 ↔ right y = 0) := by
  obtain ⟨h0, -⟩ := depth_spec y
  have h1 : 2 * depth y + 1 ≠ 0 := by positivity
  simp only [Complex.ext_iff, left, right, wideLeft, wideRight, Complex.zero_re, Complex.zero_im,
    mul_eq_zero, h1, false_or]
  constructor <;> refine and_congr_right fun h => ⟨fun h' => Or.inr h', fun h' =>
    h'.resolve_left fun h2 => ?_⟩ <;>
  · have h3 : depth y = 0 := by simpa using h2
    simp [h3] at h

/-- The bound of `sub_le_of_stretched` on a circle of any radius. -/
theorem re_sub_le {a a' : ℂ} {l : ℝ} (hn : ‖a‖ = ‖a'‖) (hl : 0 ≤ l) (hl1 : l ≤ 1)
    (h : a ≠ 0 → ∃ m > 0, a.re = m * a'.re ∧ a.im = m * (l * a'.im)) :
    a.re - l ^ 2 * a'.re ≤ ‖a‖ * (1 - l ^ 2) := by
  by_cases ha : a = 0
  · have ha' : a' = 0 := norm_eq_zero.1 (by rw [← hn, ha, norm_zero])
    simp [ha, ha']
  obtain ⟨m, hm, h1, h2⟩ := h ha
  have hA : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hsq : ∀ b : ℂ, ‖b‖ = ‖a‖ → (b.re / ‖a‖) ^ 2 + (b.im / ‖a‖) ^ 2 = 1 := fun b hb => by
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity), ← hb, Complex.sq_norm,
      Complex.normSq_apply]
    ring
  have := sub_le_of_stretched (hsq a rfl) (hsq a' hn.symm) hm hl hl1 (by rw [h1]; ring)
    (by rw [h2]; ring)
  have h3 := mul_le_mul_of_nonneg_left this hA.le
  have h4 : ‖a‖ * (a.re / ‖a‖ - l ^ 2 * (a'.re / ‖a‖)) = a.re - l ^ 2 * a'.re := by field_simp
  linarith

/-- Two points of the upper piece with the same image are equally deep. -/
theorem not_depth_lt {y y' : ClosedBall 3} (hn : ‖left y‖ = ‖left y'‖)
    (hl : left y ≠ 0 → ∃ m > 0, wideLeft y = (m : ℝ) * wideLeft y')
    (hr : right y ≠ 0 → ∃ m > 0, wideRight y = (m : ℝ) * wideRight y') :
    ¬ depth y < depth y' := by
  intro hlt
  obtain ⟨h0, hy⟩ := depth_spec y
  obtain ⟨h0', hy'⟩ := depth_spec y'
  have hn2 : ‖right y‖ = ‖right y'‖ := by
    have h1 := (norm_spec y).1
    have h2 := (norm_spec y').1
    rw [hn] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
  have hc' : 0 < depth y' := h0.trans_lt hlt
  rcases h0.eq_or_lt with hc | hc
  · -- the first point is on the sphere
    have key : ∀ {m x z t : ℝ}, 0 < m → m * x = 1 → x ^ 2 + z ^ 2 = 1 →
        2 * depth y' * t = m * ((2 * depth y' + 1) * z) →
        2 * (1 - x) * (2 * depth y' + 1) ^ 2 ≤ (2 * depth y' * t) ^ 2 := by
      intro m x z t hm hx hxz ht
      have h1 : 2 * (1 - x) ≤ (m * z) ^ 2 := by
        have h2 : (m * z) ^ 2 = m ^ 2 - 1 := by
          linear_combination m ^ 2 * hxz - (m * x + 1) * hx
        have h3 : m * (2 * (1 - x)) ≤ m * (m * z) ^ 2 := by
          rw [h2]
          nlinarith [mul_nonneg (sq_nonneg (m - 1)) (show 0 ≤ m + 2 by linarith)]
        exact le_of_mul_le_mul_left h3 hm
      rw [ht]
      nlinarith [sq_nonneg (2 * depth y' + 1), mul_le_mul_of_nonneg_right h1
        (sq_nonneg (2 * depth y' + 1))]
    have e1 : left y = 1 := by simp [left, ← hc, Complex.ext_iff]
    have e2 : right y = 1 := by simp [right, ← hc, Complex.ext_iff]
    obtain ⟨m, hm, h1⟩ := hl (by simp [e1])
    obtain ⟨n, hn', h2⟩ := hr (by simp [e2])
    have u1 : (left y').re ^ 2 + (left y').im ^ 2 = 1 := by
      have h := Complex.sq_norm (left y')
      rw [← hn, e1, norm_one, Complex.normSq_apply] at h
      linarith
    have u2 : (right y').re ^ 2 + (right y').im ^ 2 = 1 := by
      have h := Complex.sq_norm (right y')
      rw [← hn2, e2, norm_one, Complex.normSq_apply] at h
      linarith
    have h1r := congrArg Complex.re h1
    have h1i := congrArg Complex.im h1
    have h2r := congrArg Complex.re h2
    have h2i := congrArg Complex.im h2
    simp only [wideLeft, wideRight, ← hc, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at *
    have k1 := key (t := y.val 1 + y.val 2) hm (by simp only [left]; linarith) u1 (by
      simp only [left]; linear_combination 2 * depth y' * h1i)
    have k2 := key (t := y.val 1 - y.val 2) hn' (by simp only [right]; linarith) u2 (by
      simp only [right]; linear_combination 2 * depth y' * h2i)
    simp only [left, right] at k1 k2
    nlinarith [sq_nonneg (y.val 0), mul_pos hc' hc', mul_pos (mul_pos hc' hc') hc']
  · -- both points are inside
    set l : ℝ := (2 * depth y' + 1) * depth y / ((2 * depth y + 1) * depth y') with hldef
    have hl0 : 0 ≤ l := by positivity
    have hl1 : l ≤ 1 := by
      rw [hldef, div_le_one (by positivity)]
      nlinarith
    have hlc : l * depth y' * (2 * depth y + 1) = (2 * depth y' + 1) * depth y := by
      rw [hldef]; field_simp
    have b1 := re_sub_le hn hl0 hl1 fun h => by
      obtain ⟨m, hm, h1⟩ := hl h
      have h1r := congrArg Complex.re h1
      have h1i := congrArg Complex.im h1
      simp only [wideLeft, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at h1r h1i
      refine ⟨m, hm, by simpa [left] using h1r, ?_⟩
      have h3 : (2 * depth y + 1) ≠ 0 := by positivity
      refine mul_left_cancel₀ h3 ?_
      simp only [left]
      linear_combination 2 * depth y * h1i - 2 * m * (y'.val 1 + y'.val 2) * hlc
    have b2 := re_sub_le hn2 hl0 hl1 fun h => by
      obtain ⟨m, hm, h1⟩ := hr h
      have h1r := congrArg Complex.re h1
      have h1i := congrArg Complex.im h1
      simp only [wideRight, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at h1r h1i
      refine ⟨m, hm, by simpa [right] using h1r, ?_⟩
      have h3 : (2 * depth y + 1) ≠ 0 := by positivity
      refine mul_left_cancel₀ h3 ?_
      simp only [right]
      linear_combination 2 * depth y * h1i - 2 * m * (y'.val 1 - y'.val 2) * hlc
    have hAB : ‖left y‖ + ‖right y‖ ≤ 2 := by
      nlinarith [(norm_spec y).1, sq_nonneg (‖left y‖ - ‖right y‖), norm_nonneg (left y),
        norm_nonneg (right y)]
    have b3 : l * depth y' ≤ depth y := by
      have h3 : 0 ≤ 1 - l ^ 2 := by nlinarith
      have h4 := mul_le_mul_of_nonneg_right hAB h3
      have r1 : (left y).re + (right y).re = 2 - 4 * depth y ^ 2 := by simp only [left, right]; ring
      have r2 : (left y').re + (right y').re = 2 - 4 * depth y' ^ 2 := by
        simp only [left, right]; ring
      refine (sq_le_sq₀ (by positivity) hc.le).1 ?_
      have h5 : l ^ 2 * ((left y').re + (right y').re) = l ^ 2 * (2 - 4 * depth y' ^ 2) := by
        rw [r2]
      rw [mul_pow]
      linarith
    have h6 : (2 * depth y' + 1) * depth y ≤ depth y * (2 * depth y + 1) :=
      hlc ▸ mul_le_mul_of_nonneg_right b3 (by positivity)
    have h7 := mul_pos hc (sub_pos.2 hlt)
    linarith

/-- Two points of the upper piece with the same image are equal. -/
theorem eq_of_wide {y y' : ClosedBall 3} (hy : y ∈ upper) (hy' : y' ∈ upper)
    (hn : ‖left y‖ = ‖left y'‖)
    (hl : left y ≠ 0 → ∃ m > 0, wideLeft y = (m : ℝ) * wideLeft y')
    (hr : right y ≠ 0 → ∃ m > 0, wideRight y = (m : ℝ) * wideRight y') : y = y' := by
  have hn2 : ‖right y‖ = ‖right y'‖ := by
    have h1 := (norm_spec y).1
    have h2 := (norm_spec y').1
    rw [hn] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
  have hinv : ∀ {a b : ℂ}, (∃ m > 0, a = (m : ℝ) * b) → ∃ m > 0, b = (m : ℝ) * a := by
    rintro a b ⟨m, hm, rfl⟩
    refine ⟨m⁻¹, inv_pos.2 hm, ?_⟩
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hm.ne', Complex.ofReal_one, one_mul]
  have hz : ∀ {a b : ℂ}, ‖a‖ = ‖b‖ → b ≠ 0 → a ≠ 0 := fun h hb ha =>
    hb (norm_eq_zero.1 (by rw [← h, ha, norm_zero]))
  have hd : depth y = depth y' := le_antisymm
    (not_lt.1 (not_depth_lt hn.symm (fun h => hinv (hl (hz hn h))) fun h => hinv (hr (hz hn2 h))))
    (not_lt.1 (not_depth_lt hn hl hr))
  obtain ⟨h0, hs⟩ := depth_spec y
  obtain ⟨-, hs'⟩ := depth_spec y'
  have hc : 2 * depth y + 1 ≠ 0 := by positivity
  have e1 : wideLeft y = wideLeft y' := by
    by_cases h : left y = 0
    · rw [(wide_eq_zero y).1.2 h,
        (wide_eq_zero y').1.2 (norm_eq_zero.1 (by rw [← hn, h, norm_zero]))]
    obtain ⟨m, hm, e⟩ := hl h
    have hre := congrArg Complex.re e
    have him := congrArg Complex.im e
    simp only [wideLeft, Complex.re_ofReal_mul, Complex.im_ofReal_mul, ← hd] at hre him
    have e' : left y = (m : ℝ) * left y' := by
      refine Complex.ext ?_ ?_
      · simpa only [left, Complex.re_ofReal_mul, ← hd] using hre
      · refine mul_left_cancel₀ hc ?_
        simp only [left, Complex.im_ofReal_mul, ← hd]
        linear_combination 2 * depth y * him
    have hm1 : m = 1 := by
      have h1 := congrArg norm e'
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hm.le, ← hn] at h1
      have h2 : 0 < ‖left y‖ := norm_pos_iff.2 h
      exact mul_right_cancel₀ h2.ne' (by linarith)
    rw [e, hm1, Complex.ofReal_one, one_mul]
  have e2 : wideRight y = wideRight y' := by
    have h : right y ≠ 0 := fun h => by
      have := (norm_left_le hy).2
      rw [h, norm_zero] at this
      linarith
    obtain ⟨m, hm, e⟩ := hr h
    have hre := congrArg Complex.re e
    have him := congrArg Complex.im e
    simp only [wideRight, Complex.re_ofReal_mul, Complex.im_ofReal_mul, ← hd] at hre him
    have e' : right y = (m : ℝ) * right y' := by
      refine Complex.ext ?_ ?_
      · simpa only [right, Complex.re_ofReal_mul, ← hd] using hre
      · refine mul_left_cancel₀ hc ?_
        simp only [right, Complex.im_ofReal_mul, ← hd]
        linear_combination 2 * depth y * him
    have hm1 : m = 1 := by
      have h1 := congrArg norm e'
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hm.le, ← hn2] at h1
      have h2 : 0 < ‖right y‖ := norm_pos_iff.2 h
      exact mul_right_cancel₀ h2.ne' (by linarith)
    rw [e, hm1, Complex.ofReal_one, one_mul]
  have h1r := congrArg Complex.re e1
  have h1i := congrArg Complex.im e1
  have h2i := congrArg Complex.im e2
  simp only [wideLeft, wideRight, ← hd] at h1r h1i h2i
  have s1 := mul_left_cancel₀ hc h1i
  have s2 := mul_left_cancel₀ hc h2i
  have c1 : y.val 1 = y'.val 1 := by linarith
  have c2 : y.val 2 = y'.val 2 := by linarith
  have c0 : y.val 0 = y'.val 0 := by
    rcases h0.eq_or_lt with h | h
    · have p : 0 ≤ side y := hy
      have p' : 0 ≤ side y' := hy'
      simp only [side, ← hd, ← h] at p p'
      refine (sq_eq_sq₀ (by linarith) (by linarith)).1 ?_
      rw [← hd, ← c1, ← c2] at hs'
      linarith
    · refine mul_left_cancel₀ (show 2 * depth y ≠ 0 by positivity) ?_
      linarith
  refine ClosedBall.ext (PiLp.ext fun i => ?_)
  fin_cases i
  exacts [c0, c1, c2]

/-- A complex number moved towards the real axis. -/
def flat (l : ℝ) (a : ℂ) : ℂ := ⟨a.re, l * a.im⟩

/-- Only zero is moved to zero. -/
theorem flat_ne_zero {l : ℝ} (hl : 0 < l) {a : ℂ} (ha : a ≠ 0) : flat l a ≠ 0 := fun h =>
  ha (Complex.ext (congrArg Complex.re h :) ((mul_eq_zero.1 (congrArg Complex.im h :)).resolve_left
    hl.ne'))

/-- A complex number pulled towards the real axis, with the same norm. -/
def pull (l : ℝ) (a : ℂ) : ℂ := ((‖a‖ / ‖flat l a‖ : ℝ) : ℂ) * flat l a

/-- The norm of a number that is pulled. -/
theorem norm_pull {l : ℝ} (hl : 0 < l) (a : ℂ) : ‖pull l a‖ = ‖a‖ := by
  by_cases ha : a = 0
  · simp [pull, ha]
  rw [pull, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 (flat_ne_zero hl ha))]

/-- The real part of a number that is pulled is bounded by its norm. -/
theorem re_pull_le (l : ℝ) (a : ℂ) : (pull l a).re ≤ ‖a‖ := by
  refine (Complex.re_le_norm _).trans ?_
  rw [pull, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rcases eq_or_ne ‖flat l a‖ 0 with h | h
  · simp [h]
  · rw [div_mul_cancel₀ _ h]

/-- The real part of a number that is pulled depends continuously on the factor. -/
theorem continuous_re_pull (a : ℂ) : Continuous fun l : ℝ => (pull l a).re := by
  by_cases ha : a.re = 0
  · have h : (fun l : ℝ => (pull l a).re) = fun _ => 0 := funext fun l => by
      simp only [pull, flat, Complex.re_ofReal_mul, ha, mul_zero]
    rw [h]
    exact continuous_const
  · have hf : Continuous fun l : ℝ => flat l a := Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_const.prodMk (continuous_id.mul continuous_const))
    simp only [pull, Complex.re_ofReal_mul]
    exact (continuous_const.div hf.norm fun l h => ha
      (congrArg Complex.re (norm_eq_zero.1 h) :)).mul continuous_const

/-- Every pair of numbers of different norms comes from a point of the open ball pushed away from
`(1, 1)`. -/
theorem exists_wide {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 2) (hab : ‖a‖ < ‖b‖) :
    ∃ y ∈ upper, ‖left y‖ = ‖a‖ ∧ (a ≠ 0 → ∃ m > 0, wideLeft y = (m : ℝ) * a) ∧
      ∃ m > 0, wideRight y = (m : ℝ) * b := by
  have hsum : ‖a‖ + ‖b‖ < 2 := by
    nlinarith [norm_nonneg a, norm_nonneg b, sq_pos_of_pos (sub_pos.2 hab)]
  let c : ℝ → ℝ := fun l => √((2 - (pull l a).re - (pull l b).re) / 4)
  have hlt : ∀ l, (pull l a).re + (pull l b).re < 2 := fun l => by
    linarith [re_pull_le l a, re_pull_le l b]
  have hc : ∀ l, 0 < c l := fun l => Real.sqrt_pos.2 (by linarith [hlt l])
  have hcont : Continuous fun l => l * (2 * c l + 1) - 2 * c l := by
    have h1 : Continuous c := Real.continuous_sqrt.comp
      (((continuous_const.sub (continuous_re_pull a)).sub (continuous_re_pull b)).div_const _)
    fun_prop
  obtain ⟨l, ⟨hl0, hl1⟩, hl⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn
    (show (0 : ℝ) ∈ Icc (0 * (2 * c 0 + 1) - 2 * c 0) (1 * (2 * c 1 + 1) - 2 * c 1) from
      ⟨by linarith [hc 0], by linarith⟩)
  replace hl0 : 0 < l := hl0.lt_of_ne fun h0 => by
    subst h0
    have := hc 0
    simp only [zero_mul, zero_sub] at hl
    linarith
  have hp : ‖pull l a‖ ^ 2 + ‖pull l b‖ ^ 2 = 2 := by rw [norm_pull hl0, norm_pull hl0, h]
  obtain ⟨h1, h2, h3⟩ := point_spec hp (hlt l)
  set y := point (pull l a) (pull l b)
  have hd : depth y = c l := by
    refine (sq_eq_sq₀ (depth_spec y).1 (hc l).le).1 ?_
    rw [Real.sq_sqrt (by linarith [hlt l])]
    linarith
  have hl' : l * (2 * depth y + 1) = 2 * depth y := by rw [hd]; linarith
  have key : ∀ {w z a : ℂ}, w.re = z.re → z.im = l * w.im → z = pull l a → a ≠ 0 →
      ∃ m > 0, w = (m : ℝ) * a := by
    intro w z a hre him hz ha
    have hf := norm_pos_iff.2 (flat_ne_zero hl0 ha)
    refine ⟨‖a‖ / ‖flat l a‖, div_pos (norm_pos_iff.2 ha) hf, Complex.ext ?_ ?_⟩
    · rw [hre, hz, pull, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      rfl
    · refine mul_left_cancel₀ hl0.ne' ?_
      rw [← him, hz, pull, Complex.im_ofReal_mul, Complex.im_ofReal_mul, flat]
      ring
  refine ⟨y, ?_, by rw [h2, norm_pull hl0], key (z := left y) rfl ?_ h2,
    key (z := right y) rfl ?_ h3 ?_⟩
  · have h4 := (norm_spec y).2
    rw [h2, h3, norm_pull hl0, norm_pull hl0] at h4
    have h5 : 0 < ‖b‖ ^ 2 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    exact (pos_of_mul_pos_right (h4 ▸ h5) (by rw [hd]; linarith [hc l])).le
  · simp only [left, wideLeft]
    linear_combination -(y.val 1 + y.val 2) * hl'
  · simp only [right, wideRight]
    linear_combination -(y.val 1 - y.val 2) * hl'
  · exact norm_pos_iff.1 ((norm_nonneg a).trans_lt hab)

/-- The place of a point in the meridian disc. -/
def discPart (y : ClosedBall 3) : ℂ := ((‖left y‖ / ‖wideLeft y‖ : ℝ) : ℂ) * wideLeft y

/-- The place in the disc is as far from the centre as the first coordinate is long. -/
theorem norm_discPart (y : ClosedBall 3) : ‖discPart y‖ = ‖left y‖ := by
  rw [discPart, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rcases eq_or_ne ‖wideLeft y‖ 0 with h | h
  · rw [h, mul_zero, (wide_eq_zero y).1.1 (norm_eq_zero.1 h), norm_zero]
  · rw [div_mul_cancel₀ _ h]

/-- The coordinates and those pushed away are continuous. -/
theorem continuous_coordinates : (Continuous left ∧ Continuous right) ∧
    Continuous wideLeft ∧ Continuous wideRight := by
  have hd := continuous_depth
  have h0 := continuous_coord 0
  have h1 := continuous_coord 1
  have h2 := continuous_coord 2
  have hm : ∀ {f g : ClosedBall 3 → ℝ}, Continuous f → Continuous g →
      Continuous fun y => (⟨f y, g y⟩ : ℂ) := fun hf hg =>
    Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)
  refine ⟨⟨hm ?_ ?_, hm ?_ ?_⟩, hm ?_ ?_, hm ?_ ?_⟩ <;> fun_prop

/-- The place in the disc is continuous. -/
theorem continuous_discPart : Continuous discPart := by
  obtain ⟨⟨hl, -⟩, hw, -⟩ := continuous_coordinates
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases h : wideLeft y = 0
  · have h0 : left y = 0 := (wide_eq_zero y).1.1 h
    have h1 : discPart y = 0 := by rw [discPart, h, mul_zero]
    rw [ContinuousAt, h1]
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simp only [norm_discPart]
    simpa [h0] using (hl.norm.tendsto y)
  · exact (Complex.continuous_ofReal.continuousAt.comp (hl.norm.continuousAt.div
      hw.norm.continuousAt (norm_ne_zero_iff.2 h))).mul hw.continuousAt

/-- In the upper piece the second coordinate pushed away has a direction. -/
theorem direction_mem {y : ClosedBall 3} (hy : y ∈ upper) :
    ((‖wideRight y‖⁻¹ : ℝ) : ℂ) * wideRight y ∈ Submonoid.unitSphere ℂ := by
  have h : wideRight y ≠ 0 := fun h => by
    have := (norm_left_le hy).2
    rw [(wide_eq_zero y).2.1 h, norm_zero] at this
    linarith
  refine mem_sphere_zero_iff_norm.2 ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

/-- The upper piece of the ball is a solid torus, bounded by the surface and the upper half of the
sphere. -/
theorem exists_homeomorph_upper : ∃ f : upper ≃ₜ Manifold3.handlebody 1, ∀ y : upper,
    (side y = 0 ∨ ‖(y : ClosedBall 3).val‖ = 1) ↔
      (f y : ℂ × ℝ) ∈ frontier (Manifold3.handlebody 1) := by
  let g : upper → Metric.closedBall (0 : ℂ) 1 × Circle := fun y =>
    (⟨discPart y, mem_closedBall_zero_iff.2 ((norm_discPart y).trans_le (norm_left_le y.2).1)⟩,
      ⟨_, direction_mem y.2⟩)
  have hg : Continuous g := by
    have hw := continuous_coordinates.2.2
    refine ((continuous_discPart.comp continuous_subtype_val).subtype_mk _).prodMk
      (Continuous.subtype_mk ?_ _)
    refine (Complex.continuous_ofReal.comp ((hw.norm.comp continuous_subtype_val).inv₀
      fun y h => ?_)).mul (hw.comp continuous_subtype_val)
    have := mem_sphere_zero_iff_norm.1 (direction_mem y.2)
    rw [norm_mul, show ‖wideRight y‖ = 0 from h, mul_zero] at this
    exact zero_ne_one this
  have hcl : IsClosed upper := by
    have hs : Continuous side := by
      have hd := continuous_depth
      have h0 := continuous_coord 0
      have h1 := continuous_coord 1
      have h2 := continuous_coord 2
      unfold side
      fun_prop
    exact isClosed_le continuous_const hs
  have : CompactSpace upper := isCompact_iff_compactSpace.1 hcl.isCompact
  have hquot : ∀ {a b : ℂ}, a ≠ 0 → b ≠ 0 → ∀ {r s : ℝ}, 0 < r → 0 < s →
      (r : ℂ) * a = (s : ℂ) * b → ∃ m > 0, a = (m : ℝ) * b := fun {a b} _ _ {r s} hr hs h => by
    refine ⟨s / r, div_pos hs hr, ?_⟩
    refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') ?_
    rw [h, ← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ hr.ne']
  have hinj : Function.Injective g := by
    intro y y' h
    have h1 : discPart y = discPart y' := congrArg (fun x => (x.1 : ℂ)) h
    have h2 : ((‖wideRight y‖⁻¹ : ℝ) : ℂ) * wideRight y =
      ((‖wideRight y'‖⁻¹ : ℝ) : ℂ) * wideRight y' := congrArg (fun x => (x.2 : ℂ)) h
    have hn : ‖left (y : ClosedBall 3)‖ = ‖left (y' : ClosedBall 3)‖ := by
      rw [← norm_discPart, h1, norm_discPart]
    refine Subtype.ext (eq_of_wide y.2 y'.2 hn (fun hl => ?_) fun hr => ?_)
    · have hl' : left (y' : ClosedBall 3) ≠ 0 := fun h0 => hl (norm_eq_zero.1 (by
        rw [hn, h0, norm_zero]))
      have w1 := fun h => hl ((wide_eq_zero (y : ClosedBall 3)).1.1 h)
      have w2 := fun h => hl' ((wide_eq_zero (y' : ClosedBall 3)).1.1 h)
      exact hquot w1 w2 (div_pos (norm_pos_iff.2 hl) (norm_pos_iff.2 w1))
        (div_pos (norm_pos_iff.2 hl') (norm_pos_iff.2 w2)) h1
    · have w : ∀ y : upper, wideRight (y : ClosedBall 3) ≠ 0 := fun y h => by
        have := mem_sphere_zero_iff_norm.1 (direction_mem y.2)
        rw [h, mul_zero, norm_zero] at this
        exact zero_ne_one this
      exact hquot (w y) (w y') (inv_pos.2 (norm_pos_iff.2 (w y)))
        (inv_pos.2 (norm_pos_iff.2 (w y'))) h2
  have hopen : ∀ x : Metric.closedBall (0 : ℂ) 1 × Circle, ‖(x.1 : ℂ)‖ < 1 → x ∈ range g := by
    rintro ⟨⟨a, ha⟩, θ⟩ (hlt : ‖a‖ < 1)
    have h1 : (0 : ℝ) < 2 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    have hs := Real.sqrt_pos.2 h1
    set b : ℂ := (√(2 - ‖a‖ ^ 2) : ℝ) * (θ : ℂ) with hbdef
    have hb : ‖b‖ = √(2 - ‖a‖ ^ 2) := by
      rw [hbdef, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, Circle.norm_coe, mul_one]
    have hb2 : ‖b‖ ^ 2 = 2 - ‖a‖ ^ 2 := by rw [hb, Real.sq_sqrt h1.le]
    obtain ⟨y, hy, hn, hl, m, hm, hr⟩ := exists_wide (a := a) (b := b) (by rw [hb2]; ring)
      (by nlinarith [norm_nonneg a, norm_nonneg b])
    refine ⟨⟨y, hy⟩, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change discPart y = a
      by_cases h0 : a = 0
      · exact (norm_eq_zero.1 ((norm_discPart y).trans (by rw [hn, h0, norm_zero]))).trans h0.symm
      obtain ⟨n, hn', h2⟩ := hl h0
      rw [discPart, h2, hn, norm_mul, Complex.norm_real, Real.norm_of_nonneg hn'.le, ← mul_assoc,
        ← Complex.ofReal_mul, show ‖a‖ / (n * ‖a‖) * n = 1 by
          have := norm_pos_iff.2 h0
          field_simp, Complex.ofReal_one, one_mul]
    · change ((‖wideRight y‖⁻¹ : ℝ) : ℂ) * wideRight y = θ
      rw [hr, norm_mul, Complex.norm_real, Real.norm_of_nonneg hm.le, hb, hbdef, ← mul_assoc,
        ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        show (m * √(2 - ‖a‖ ^ 2))⁻¹ * m * √(2 - ‖a‖ ^ 2) = 1 by field_simp, Complex.ofReal_one,
        one_mul]
  have hsurj : Function.Surjective g := by
    rintro ⟨⟨a, ha⟩, θ⟩
    have ha' : ‖a‖ ≤ 1 := mem_closedBall_zero_iff.1 ha
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * a ∈ Metric.closedBall (0 : ℂ) 1 := fun t ht => by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      nlinarith [norm_nonneg a, ht.2]
    let p : Icc (0 : ℝ) 1 → Metric.closedBall (0 : ℂ) 1 × Circle := fun t =>
      (⟨((t : ℝ) : ℂ) * a, hmem t t.2⟩, θ)
    have hp : Continuous p := (Continuous.subtype_mk (by fun_prop) _).prodMk continuous_const
    have h1 : p ⟨1, by simp⟩ = (⟨a, ha⟩, θ) := by simp [p]
    change _ ∈ range g
    rw [← h1]
    have hclosed : IsClosed (p ⁻¹' range g) := (isCompact_range hg).isClosed.preimage hp
    have hdense : (⟨1, by simp⟩ : Icc (0 : ℝ) 1) ∈ closure {t : Icc (0 : ℝ) 1 | (t : ℝ) < 1} := by
      have hsub : Ico (0 : ℝ) 1 ⊆ Subtype.val '' {t : Icc (0 : ℝ) 1 | (t : ℝ) < 1} :=
        fun t ht => ⟨⟨t, ht.1, ht.2.le⟩, ht.2, rfl⟩
      rw [closure_subtype]
      refine closure_mono hsub ?_
      rw [closure_Ico zero_ne_one]
      simp
    refine hclosed.closure_subset_iff.2 (fun t ht => hopen _ ?_) hdense
    change ‖((t : ℝ) : ℂ) * a‖ < 1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg t.2.1]
    have : (t : ℝ) < 1 := ht
    nlinarith [norm_nonneg a, t.2.1]
  let e : upper ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hinj, hsurj⟩) hg
  obtain ⟨k, hk⟩ := Manifold3.exists_homeomorph_handlebody_one
  refine ⟨e.trans k.symm, fun y => ?_⟩
  rw [hk, Homeomorph.trans_apply, k.apply_symm_apply, ← norm_left_eq_one_iff]
  change _ ↔ ‖discPart y‖ = 1
  rw [norm_discPart]

/-- The half turn of three-space that exchanges the two pieces. -/
def halfTurn (v : E3) : E3 := vec (-v 0) (v 1) (-v 2)

/-- The half turn keeps the norm. -/
theorem norm_halfTurn (v : E3) : ‖halfTurn v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  simp only [norm_sq_eq, halfTurn, vec_apply]
  ring

/-- The half turn of the ball. -/
def turn : ClosedBall 3 ≃ₜ ClosedBall 3 where
  toFun y := ClosedBall.mk (halfTurn y.val) ((norm_halfTurn _).trans_le y.norm_val_le)
  invFun y := ClosedBall.mk (halfTurn y.val) ((norm_halfTurn _).trans_le y.norm_val_le)
  left_inv y := ClosedBall.ext (by
    change halfTurn (halfTurn y.val) = y.val
    ext i
    fin_cases i <;> simp [halfTurn, vec])
  right_inv y := ClosedBall.ext (by
    change halfTurn (halfTurn y.val) = y.val
    ext i
    fin_cases i <;> simp [halfTurn, vec])
  continuous_toFun := by
    have h0 := continuous_coord 0
    have h1 := continuous_coord 1
    have h2 := continuous_coord 2
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).comp
      (continuous_pi fun i => ?_)) _
    fin_cases i
    exacts [h0.neg, h1, h2.neg]
  continuous_invFun := by
    have h0 := continuous_coord 0
    have h1 := continuous_coord 1
    have h2 := continuous_coord 2
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).comp
      (continuous_pi fun i => ?_)) _
    fin_cases i
    exacts [h0.neg, h1, h2.neg]

/-- The half turn keeps the distance from the centre and exchanges the sides and the two
coordinates. -/
theorem turn_spec (y : ClosedBall 3) : ‖(turn y).val‖ = ‖y.val‖ ∧ side (turn y) = -side y ∧
    left (turn y) = right y ∧ right (turn y) = left y := by
  have hn : ‖(turn y).val‖ = ‖y.val‖ := norm_halfTurn _
  have hd : depth (turn y) = depth y := by rw [depth, hn, depth]
  have h0 : (turn y).val 0 = -y.val 0 := rfl
  have h1 : (turn y).val 1 = y.val 1 := rfl
  have h2 : (turn y).val 2 = -y.val 2 := rfl
  refine ⟨hn, ?_, Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩ <;>
    simp only [side, left, right, hd, h0, h1, h2] <;> ring

/-- The lower piece of the ball. -/
def lower : Set (ClosedBall 3) := {y | side y ≤ 0}

/-- The lower piece of the ball is a solid torus, bounded by the surface and the lower half of the
sphere. -/
theorem exists_homeomorph_lower : ∃ f : lower ≃ₜ Manifold3.handlebody 1, ∀ y : lower,
    (side y = 0 ∨ ‖(y : ClosedBall 3).val‖ = 1) ↔
      (f y : ℂ × ℝ) ∈ frontier (Manifold3.handlebody 1) := by
  obtain ⟨f, hf⟩ := exists_homeomorph_upper
  have hpre : lower = turn ⁻¹' upper := by
    ext y
    change side y ≤ 0 ↔ 0 ≤ side (turn y)
    rw [(turn_spec y).2.1, neg_nonneg]
  let k : lower ≃ₜ upper := turn.sets hpre
  refine ⟨k.trans f, fun y => ?_⟩
  have hk : (k y : ClosedBall 3) = turn y := rfl
  rw [Homeomorph.trans_apply, ← hf, hk, (turn_spec y).1, (turn_spec y).2.1, neg_eq_zero]

end BorderedFloer.CliffordBall
