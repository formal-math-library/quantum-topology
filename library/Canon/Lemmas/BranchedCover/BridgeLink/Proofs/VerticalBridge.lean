/-
Vertical bridges over the plane become radial bridges in the two hemispheres of the 3-sphere.
-/
import Canon.Lemmas.BranchedCover.BridgeModel.Proofs.LinkSet
import Canon.Lemmas.Knot.SphereBridge
import Canon.Lemmas.Knot.Stereographic
import Mathlib.Analysis.Real.Sqrt

/-!
# Vertical bridges and radial bridges

Read by stereographic projection, the great half circles of the sphere through the poles of an
equatorial 2-sphere are the circles through `(0, 0, ±1)`.  A homeomorphism of space that keeps all
heights carries the vertical segment over a point of the plane into the circle through that point.
So the link of data of arcs in bridge position is, up to a homeomorphism of the sphere, the
stereographic image of the graph of a height over the upper arcs and of minus this height over
the lower ones.

## Main definitions

* `BranchedCover.BridgeLink.circleShear`, `planeSquash`, `verticalHeight`, `verticalLink`.

## Main statements

* `BranchedCover.BridgeLink.exists_homeomorph_verticalLink`.
-/

open Set Metric Manifold

noncomputable section

namespace BranchedCover.BridgeLink

open BridgeModel

/-- The positive root of `a k² + b k = c`. -/
def quadRoot (a b c : ℝ) : ℝ :=
  2 * c / (b + √(b ^ 2 + 4 * a * c))

variable {a b c k : ℝ}

theorem quadRoot_den_pos (hc : 0 < c) (hab : 0 < a ∨ 0 < b) :
    0 < b + √(b ^ 2 + 4 * a * c) := by
  rcases hab with h | h
  · have : |b| < √(b ^ 2 + 4 * a * c) := by
      rw [Real.lt_sqrt (abs_nonneg b), sq_abs]
      nlinarith [mul_pos h hc]
    linarith [neg_abs_le b]
  · linarith [Real.sqrt_nonneg (b ^ 2 + 4 * a * c)]

theorem quadRoot_pos (hc : 0 < c) (hab : 0 < a ∨ 0 < b) : 0 < quadRoot a b c :=
  div_pos (mul_pos two_pos hc) (quadRoot_den_pos hc hab)

theorem quadRoot_spec (ha : 0 ≤ a) (hc : 0 < c) (hab : 0 < a ∨ 0 < b) :
    a * quadRoot a b c ^ 2 + b * quadRoot a b c = c := by
  have hs : √(b ^ 2 + 4 * a * c) ^ 2 = b ^ 2 + 4 * a * c :=
    Real.sq_sqrt (by nlinarith [sq_nonneg b, mul_nonneg ha hc.le])
  have hne := (quadRoot_den_pos hc hab).ne'
  rw [quadRoot]
  generalize √(b ^ 2 + 4 * a * c) = s at hs hne ⊢
  field_simp
  linear_combination -hs

theorem quadRoot_eq (ha : 0 ≤ a) (hc : 0 < c) (hab : 0 < a ∨ 0 < b) (hk : 0 < k)
    (h : a * k ^ 2 + b * k = c) : quadRoot a b c = k := by
  have h0 := quadRoot_spec ha hc hab
  have hq := quadRoot_pos hc hab
  have hlin : 0 < a * k + b := by
    by_contra hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hk.le (not_lt.1 hn)]
  have : (quadRoot a b c - k) * (a * (quadRoot a b c + k) + b) = 0 := by linear_combination h0 - h
  rcases mul_eq_zero.1 this with h1 | h1
  · linarith
  · nlinarith [mul_nonneg ha hq.le]

/-- One minus the square of a height, kept positive. -/
def heightFactor (z : ℝ) : ℝ :=
  max (1 / 5) (1 - z ^ 2)

theorem heightFactor_pos (z : ℝ) : 0 < heightFactor z :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem heightFactor_eq {z : ℝ} (hz : |z| ≤ 7 / 8) : heightFactor z = 1 - z ^ 2 := by
  refine max_eq_right ?_
  nlinarith [sq_abs z, abs_nonneg z]

/-- The square of the distance from the vertical axis. -/
def axisSq (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  x 0 ^ 2 + x 1 ^ 2

theorem axisSq_nonneg (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ axisSq x := by
  unfold axisSq; positivity

/-- The factor by which the point over a point of the plane moves away from the axis. -/
def axisFactor (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  quadRoot (axisSq x) (1 - axisSq x) (heightFactor (x 2))

/-- The factor by which a point moves back. -/
def backFactor (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  quadRoot (axisSq x) (heightFactor (x 2) - axisSq x) 1

theorem axisFactor_cond (x : EuclideanSpace ℝ (Fin 3)) : 0 < axisSq x ∨ 0 < 1 - axisSq x :=
  (lt_or_ge 0 (axisSq x)).imp_right fun h => by linarith

theorem backFactor_cond (x : EuclideanSpace ℝ (Fin 3)) :
    0 < axisSq x ∨ 0 < heightFactor (x 2) - axisSq x :=
  (lt_or_ge 0 (axisSq x)).imp_right fun h => by linarith [heightFactor_pos (x 2)]

theorem axisFactor_pos (x : EuclideanSpace ℝ (Fin 3)) : 0 < axisFactor x :=
  quadRoot_pos (heightFactor_pos _) (axisFactor_cond x)

theorem backFactor_pos (x : EuclideanSpace ℝ (Fin 3)) : 0 < backFactor x :=
  quadRoot_pos one_pos (backFactor_cond x)

/-- A point moved horizontally away from the axis by a factor. -/
def scaleOut (k : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[k * x 0, k * x 1, x 2]

theorem continuous_scaleOut {Z : Type*} [TopologicalSpace Z] {k : Z → ℝ}
    {x : Z → EuclideanSpace ℝ (Fin 3)} (hk : Continuous k) (hx : Continuous x) :
    Continuous fun z => scaleOut (k z) (x z) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact hk.mul ((PiLp.continuous_apply 2 _ 0).comp hx)
  · exact hk.mul ((PiLp.continuous_apply 2 _ 1).comp hx)
  · exact (PiLp.continuous_apply 2 _ 2).comp hx

theorem axisSq_scaleOut (k : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    axisSq (scaleOut k x) = k ^ 2 * axisSq x := by
  simp [axisSq, scaleOut]
  ring

theorem scaleOut_scaleOut (k l : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    scaleOut k (scaleOut l x) = scaleOut (k * l) x := by
  ext i
  fin_cases i <;> simp [scaleOut, mul_assoc]

theorem scaleOut_one (x : EuclideanSpace ℝ (Fin 3)) : scaleOut 1 x = x := by
  ext i
  fin_cases i <;> simp [scaleOut]

theorem continuous_quadRoot {Z : Type*} [TopologicalSpace Z] {a b c : Z → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c)
    (h : ∀ z, 0 ≤ a z ∧ 0 < c z ∧ (0 < a z ∨ 0 < b z)) :
    Continuous fun z => quadRoot (a z) (b z) (c z) :=
  (continuous_const.mul hc).div (hb.add ((((hb.pow 2).add ((continuous_const.mul ha).mul hc))).sqrt))
    fun z => (quadRoot_den_pos (h z).2.1 (h z).2.2).ne'

theorem continuous_axisSq : Continuous axisSq := by
  unfold axisSq; fun_prop

theorem continuous_heightFactor_apply :
    Continuous fun x : EuclideanSpace ℝ (Fin 3) => heightFactor (x 2) := by
  unfold heightFactor; fun_prop

/-- The homeomorphism of space, keeping all heights, that carries the vertical segment over each
point of the plane into the circle through this point and `(0, 0, ±1)`. -/
def circleShear : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun x := scaleOut (axisFactor x) x
  invFun x := scaleOut (backFactor x) x
  left_inv x := by
    have hk := axisFactor_pos x
    have h := quadRoot_spec (axisSq_nonneg x) (heightFactor_pos (x 2)) (axisFactor_cond x)
    have h2 : (scaleOut (axisFactor x) x) 2 = x 2 := rfl
    have hb : backFactor (scaleOut (axisFactor x) x) = (axisFactor x)⁻¹ := by
      refine quadRoot_eq (axisSq_nonneg _) one_pos (backFactor_cond _) (inv_pos.2 hk) ?_
      rw [axisSq_scaleOut, h2]
      change axisSq x * axisFactor x ^ 2 + (1 - axisSq x) * axisFactor x = _ at h
      field_simp
      linear_combination -h
    simp only
    rw [hb, scaleOut_scaleOut, inv_mul_cancel₀ hk.ne', scaleOut_one]
  right_inv x := by
    have hk := backFactor_pos x
    have h := quadRoot_spec (axisSq_nonneg x) one_pos (backFactor_cond x)
    have h2 : (scaleOut (backFactor x) x) 2 = x 2 := rfl
    have hb : axisFactor (scaleOut (backFactor x) x) = (backFactor x)⁻¹ := by
      refine quadRoot_eq (axisSq_nonneg _) (heightFactor_pos _) (axisFactor_cond _)
        (inv_pos.2 hk) ?_
      rw [axisSq_scaleOut, h2]
      change axisSq x * backFactor x ^ 2 + (heightFactor (x 2) - axisSq x) * backFactor x = _ at h
      field_simp
      linear_combination -h
    simp only
    rw [hb, scaleOut_scaleOut, inv_mul_cancel₀ hk.ne', scaleOut_one]
  continuous_toFun := continuous_scaleOut (continuous_quadRoot continuous_axisSq
    (continuous_const.sub continuous_axisSq) continuous_heightFactor_apply
    fun x => ⟨axisSq_nonneg x, heightFactor_pos _, axisFactor_cond x⟩) continuous_id
  continuous_invFun := continuous_scaleOut (continuous_quadRoot continuous_axisSq
    (continuous_heightFactor_apply.sub continuous_axisSq) continuous_const
    fun x => ⟨axisSq_nonneg x, one_pos, backFactor_cond x⟩) continuous_id

/-- The point of space over a point of the plane at a given height. -/
def atHeight (p : ℝ × ℝ) (z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.1, p.2, z]

theorem continuous_atHeight {Z : Type*} [TopologicalSpace Z] {p : Z → ℝ × ℝ} {h : Z → ℝ}
    (hp : Continuous p) (hh : Continuous h) : Continuous fun z => atHeight (p z) (h z) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  exacts [continuous_fst.comp hp, continuous_snd.comp hp, hh]

/-- The point of the plane with the coordinates of a complex number. -/
def toPlane (z : ℂ) : ℝ × ℝ :=
  (z.re, z.im)

theorem continuous_toPlane : Continuous toPlane :=
  Complex.continuous_re.prodMk Complex.continuous_im

/-! ### Squashing the plane into the disc -/

/-- The factor by which a point at the distance `r` from the origin is squashed. -/
def squashFactor (R r : ℝ) : ℝ :=
  (1 + √(1 + min r R ^ 2))⁻¹

/-- The factor by which a squashed point moves back. -/
def unsquashFactor (R r : ℝ) : ℝ :=
  2 / (1 - min r (R * squashFactor R R) ^ 2)

theorem squashFactor_pos (R r : ℝ) : 0 < squashFactor R r := by
  unfold squashFactor; positivity

theorem squash_lt_one {r : ℝ} (hr : 0 ≤ r) : r * (1 + √(1 + r ^ 2))⁻¹ < 1 := by
  rw [← div_eq_mul_inv, div_lt_one (by positivity)]
  have : r ≤ √(1 + r ^ 2) := by
    rw [Real.le_sqrt hr (by positivity)]; linarith
  linarith

theorem squash_spec (r : ℝ) :
    2 * (1 + √(1 + r ^ 2))⁻¹ = 1 - (r * (1 + √(1 + r ^ 2))⁻¹) ^ 2 := by
  have hs : √(1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
  have : 1 + √(1 + r ^ 2) ≠ 0 := by positivity
  field_simp
  linear_combination -hs

theorem squash_monotone {r r' : ℝ} (hr : 0 ≤ r) (h : r ≤ r') :
    r * (1 + √(1 + r ^ 2))⁻¹ ≤ r' * (1 + √(1 + r' ^ 2))⁻¹ := by
  by_contra hn
  have e := squash_spec r
  have e' := squash_spec r'
  set u := r * (1 + √(1 + r ^ 2))⁻¹
  set u' := r' * (1 + √(1 + r' ^ 2))⁻¹
  have hu := squash_lt_one hr
  have hu0 : 0 ≤ u' := by have := hr.trans h; positivity
  have h1 : r * (1 - u ^ 2) = 2 * u := by rw [← e]; ring
  have h2 : r' * (1 - u' ^ 2) = 2 * u' := by rw [← e']; ring
  have p1 : 0 < 1 - u ^ 2 := by rw [← e]; positivity
  have p2 : 0 < 1 - u' ^ 2 := by rw [← e']; positivity
  have h3 : 2 * u * (1 - u' ^ 2) ≤ 2 * u' * (1 - u ^ 2) := by
    rw [← h1, ← h2]
    nlinarith [mul_le_mul_of_nonneg_right h (mul_pos p1 p2).le]
  nlinarith [mul_pos (sub_pos.2 (not_le.1 hn))
    (show 0 < 1 + u * u' by nlinarith [mul_nonneg (hu0.trans (not_le.1 hn).le) hu0])]

theorem unsquashFactor_squash {R r : ℝ} (hr : 0 ≤ r) :
    unsquashFactor R (r * squashFactor R r) * squashFactor R r = 1 := by
  have key : min (r * squashFactor R r) (R * squashFactor R R) =
      min r R * squashFactor R r := by
    rcases le_total r R with h | h
    · rw [min_eq_left h, min_eq_left]
      simp only [squashFactor, min_eq_left h, min_self]
      exact squash_monotone hr h
    · rw [min_eq_right h]
      simp only [squashFactor, min_eq_right h, min_self]
      exact min_eq_right (mul_le_mul_of_nonneg_right h (by positivity))
  rw [unsquashFactor, key]
  simp only [squashFactor]
  rw [← squash_spec]
  have : 1 + √(1 + min r R ^ 2) ≠ 0 := by positivity
  field_simp

theorem squashFactor_unsquash {R r : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r) :
    squashFactor R (r * unsquashFactor R r) * unsquashFactor R r = 1 := by
  set R' := R * squashFactor R R with hR'
  have hR'0 : 0 ≤ R' := mul_nonneg hR (squashFactor_pos R R).le
  have hR'1 : R' < 1 := by
    rw [hR', squashFactor, min_self]; exact squash_lt_one hR
  set u := min r R' with hu
  have hu0 : 0 ≤ u := le_min hr hR'0
  have hu1 : u < 1 := (min_le_right _ _).trans_lt hR'1
  have hd : 0 < 1 - u ^ 2 := by nlinarith
  have hd' : 0 < 1 - R' ^ 2 := by nlinarith
  have hRR : R * (1 - R' ^ 2) = 2 * R' := by
    have e := squash_spec R
    rw [hR', squashFactor, min_self, ← e]; ring
  have hm : min (r * unsquashFactor R r) R = 2 * u / (1 - u ^ 2) := by
    rw [unsquashFactor, ← hR', ← hu]
    rcases le_total r R' with h | h
    · rw [show u = r from min_eq_left h] at hd ⊢
      rw [show r * (2 / (1 - r ^ 2)) = 2 * r / (1 - r ^ 2) by ring, min_eq_left]
      rw [div_le_iff₀ hd]
      nlinarith [mul_le_mul_of_nonneg_left (show r ^ 2 ≤ R' ^ 2 by nlinarith) hR]
    · rw [show u = R' from min_eq_right h, show 2 * R' / (1 - R' ^ 2) = R by
        rw [div_eq_iff hd'.ne', hRR], min_eq_right]
      rw [← mul_div_assoc, le_div_iff₀ hd', hRR]
      linarith
  have hs : √(1 + (2 * u / (1 - u ^ 2)) ^ 2) = (1 + u ^ 2) / (1 - u ^ 2) := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    field_simp
    ring
  rw [squashFactor, hm, hs, unsquashFactor, ← hR', ← hu]
  field_simp
  ring

/-- The homeomorphism of the plane that squashes the disc of radius `R` into the unit disc, as
the stereographic image of the directions `(re, im, -1)`. -/
def planeSquash {R : ℝ} (hR : 0 ≤ R) : ℂ ≃ₜ ℂ where
  toFun z := (squashFactor R ‖z‖ : ℂ) * z
  invFun z := (unsquashFactor R ‖z‖ : ℂ) * z
  left_inv z := by
    have hn : ‖(squashFactor R ‖z‖ : ℂ) * z‖ = ‖z‖ * squashFactor R ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (squashFactor_pos R _).le, mul_comm]
    simp only [hn]
    rw [← mul_assoc, ← Complex.ofReal_mul, unsquashFactor_squash (norm_nonneg z),
      Complex.ofReal_one, one_mul]
  right_inv z := by
    have h1 : 0 < 1 - min ‖z‖ (R * squashFactor R R) ^ 2 := by
      have h1 : R * squashFactor R R < 1 := by
        rw [squashFactor, min_self]; exact squash_lt_one hR
      have h0 : 0 ≤ min ‖z‖ (R * squashFactor R R) :=
        le_min (norm_nonneg z) (mul_nonneg hR (squashFactor_pos R R).le)
      nlinarith [min_le_right ‖z‖ (R * squashFactor R R)]
    have hn : ‖(unsquashFactor R ‖z‖ : ℂ) * z‖ = ‖z‖ * unsquashFactor R ‖z‖ := by
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (show 0 ≤ unsquashFactor R ‖z‖ from div_nonneg zero_le_two h1.le),
        mul_comm]
    simp only [hn]
    rw [← mul_assoc, ← Complex.ofReal_mul, squashFactor_unsquash hR (norm_nonneg z),
      Complex.ofReal_one, one_mul]
  continuous_toFun := by
    refine (Complex.continuous_ofReal.comp ?_).mul continuous_id
    exact (continuous_const.add ((continuous_const.add
      ((continuous_norm.min continuous_const).pow 2)).sqrt)).inv₀ fun z =>
        (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)).ne'
  continuous_invFun := by
    refine (Complex.continuous_ofReal.comp ?_).mul continuous_id
    refine continuous_const.div (continuous_const.sub
      ((continuous_norm.min continuous_const).pow 2)) fun z => ?_
    have h1 : R * squashFactor R R < 1 := by
      rw [squashFactor, min_self]; exact squash_lt_one hR
    have h0 : 0 ≤ min ‖z‖ (R * squashFactor R R) :=
      le_min (norm_nonneg z) (mul_nonneg hR (squashFactor_pos R R).le)
    have := min_le_right ‖z‖ (R * squashFactor R R)
    exact (show (0 : ℝ) < 1 - min ‖z‖ (R * squashFactor R R) ^ 2 by nlinarith).ne'

/-- The point of the unit sphere of space whose stereographic image is a point of the plane. -/
def planePoint (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (p.1 ^ 2 + p.2 ^ 2 + 1)⁻¹ • !₂[2 * p.1, 2 * p.2, p.1 ^ 2 + p.2 ^ 2 - 1]

theorem planePoint_planeSquash {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    planePoint (toPlane (planeSquash hR z)) = dir z := by
  have hn : ‖(!₂[z.re, z.im, -1] : EuclideanSpace ℝ (Fin 3))‖ = √(1 + ‖z‖ ^ 2) := by
    have hsq : ‖(!₂[z.re, z.im, -1] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 + ‖z‖ ^ 2 := by
      rw [Knot.norm_sq_eq_sum_three, Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hS : squashFactor R ‖z‖ = (1 + √(1 + ‖z‖ ^ 2))⁻¹ := by
    rw [squashFactor, min_eq_left hz]
  have hre : (planeSquash hR z).re = squashFactor R ‖z‖ * z.re := by
    show ((squashFactor R ‖z‖ : ℂ) * z).re = _
    simp
  have him : (planeSquash hR z).im = squashFactor R ‖z‖ * z.im := by
    show ((squashFactor R ‖z‖ : ℂ) * z).im = _
    simp
  set s := √(1 + ‖z‖ ^ 2) with hs
  have hs0 : 0 < s := by positivity
  have hsz : s ^ 2 = 1 + (z.re * z.re + z.im * z.im) := by
    rw [hs, Real.sq_sqrt (by positivity), Complex.sq_norm, Complex.normSq_apply]
  have hden : (squashFactor R ‖z‖ * z.re) ^ 2 + (squashFactor R ‖z‖ * z.im) ^ 2 + 1 =
      2 * s / (1 + s) := by
    rw [hS]
    have : 1 + s ≠ 0 := by linarith
    field_simp
    linear_combination -hsz
  have h1 : 1 + s ≠ 0 := by linarith
  unfold planePoint dir toPlane
  rw [hn, hre, him]
  simp only
  rw [hden, hS]
  ext i
  fin_cases i
  · simp; field_simp
  · simp; field_simp
  · simp
    field_simp
    linear_combination -hsz

/-! ### The points over one point of the plane -/

/-- The three coordinates of a point of the sphere other than the third. -/
def ballPoint (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[y 0, y 1, y 3]

/-- The vertical height of the point at the depth `h` in a ball, over a direction with last
coordinate `q`. -/
def stereoHeight (q h : ℝ) : ℝ :=
  √(1 - (1 - h) ^ 2) / (1 - (1 - h) * q)

theorem stereoHeight_mem {q h : ℝ} (hq : q ≤ 0) (h0 : 0 ≤ h) (h1 : h ≤ 1 / 2) :
    0 ≤ stereoHeight q h ∧ stereoHeight q h ≤ 7 / 8 ∧ (stereoHeight q h = 0 ↔ h = 0) := by
  have hd : 1 ≤ 1 - (1 - h) * q := by nlinarith
  have hs : √(1 - (1 - h) ^ 2) ≤ 7 / 8 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  refine ⟨div_nonneg (Real.sqrt_nonneg _) (by linarith), ?_, ?_⟩
  · exact (div_le_self (Real.sqrt_nonneg _) hd).trans hs
  · rw [stereoHeight, div_eq_zero_iff, Real.sqrt_eq_zero (by nlinarith)]
    constructor
    · rintro (e | e)
      · nlinarith
      · linarith
    · rintro rfl
      simp

/-- **One bridge.**  After the shear the point at the stereographic height over `p` lies in its
ball at the depth `h` over the direction of `p`. -/
theorem stereoInv_circleShear_atHeight (p : ℝ × ℝ) (hp : planePoint p 2 ≤ 0) {ε h : ℝ}
    (hε : ε = 1 ∨ ε = -1) (h0 : 0 ≤ h) (h1 : h ≤ 1 / 2) :
    ballPoint (Knot.stereoInv (circleShear (atHeight p (ε * stereoHeight (planePoint p 2) h)))) =
      (1 - h) • planePoint p ∧
    (Knot.stereoInv (circleShear (atHeight p (ε * stereoHeight (planePoint p 2) h))) :
      EuclideanSpace ℝ (Fin 4)) 2 = ε * √(1 - (1 - h) ^ 2) := by
  set q := planePoint p 2 with hq
  set z := ε * stereoHeight q h with hzdef
  obtain ⟨hz0, hz1, -⟩ := stereoHeight_mem hp h0 h1
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hz : |z| ≤ 7 / 8 := by
    rw [hzdef, abs_mul, abs_of_nonneg hz0]
    rcases hε with rfl | rfl <;> simpa using hz1
  set x := atHeight p z
  set K := axisFactor x
  set r := p.1 ^ 2 + p.2 ^ 2 with hr
  have hK : 0 < K := axisFactor_pos x
  have hsq : axisSq x = r := rfl
  have hh : heightFactor (x 2) = 1 - z ^ 2 := heightFactor_eq hz
  have hspec : r * K ^ 2 + (1 - r) * K = 1 - z ^ 2 := by
    have hs := quadRoot_spec (axisSq_nonneg x) (heightFactor_pos (x 2)) (axisFactor_cond x)
    have hK' : K = quadRoot r (1 - r) (1 - z ^ 2) := by
      show axisFactor x = _
      rw [axisFactor, hsq, hh]
    rw [hsq, hh] at hs
    rw [hK']
    exact hs
  have hN : ‖circleShear x‖ ^ 2 = K ^ 2 * r + z ^ 2 := by
    show ‖scaleOut K x‖ ^ 2 = _
    rw [Knot.norm_sq_eq_sum_three]
    simp [scaleOut, x, atHeight, hr]
    ring
  set N := K ^ 2 * r + z ^ 2 + 1 with hNdef
  have hr0 : 0 ≤ r := by positivity
  have hN0 : 0 < N := by positivity
  set M := K * (r + 1) / N with hM
  have hM0 : 0 < M := by positivity
  have hval : (Knot.stereoInv (circleShear x) : EuclideanSpace ℝ (Fin 4)) =
      !₂[2 * (K * p.1) / N, 2 * (K * p.2) / N, 2 * z / N, (K ^ 2 * r + z ^ 2 - 1) / N] := by
    rw [Knot.stereoInv_apply, hN]
    rfl
  have hrne : r + 1 ≠ 0 := by positivity
  have hball : ballPoint (Knot.stereoInv (circleShear x)) = M • planePoint p := by
    rw [hval]
    ext i
    fin_cases i
    · simp [ballPoint, planePoint, hM, ← hr]
      field_simp
    · simp [ballPoint, planePoint, hM, ← hr]
      field_simp
    · simp [ballPoint, planePoint, hM, ← hr]
      field_simp
      linear_combination hspec
  have hq' : q = (r - 1) / (r + 1) := by
    simp [hq, planePoint, ← hr]
    field_simp
  have hz' : 2 * z / N = z * (1 - M * q) := by
    rw [hM, hq']
    field_simp
    rw [hNdef]
    linear_combination -z * hspec
  have hMsq : M ^ 2 + (2 * z / N) ^ 2 = 1 := by
    have hy : ‖(Knot.stereoInv (circleShear x) : EuclideanSpace ℝ (Fin 4))‖ = 1 :=
      mem_sphere_zero_iff_norm.1 (Subtype.mem _)
    have hu : planePoint p 0 ^ 2 + planePoint p 1 ^ 2 + planePoint p 2 ^ 2 = 1 := by
      simp [planePoint, ← hr]
      field_simp
      rw [hr]; ring
    have h4 := Knot.norm_sq_eq_sum_four (Knot.stereoInv (circleShear x) : EuclideanSpace ℝ (Fin 4))
    have e : ∀ i : Fin 3, ballPoint (Knot.stereoInv (circleShear x)) i = M * planePoint p i :=
      fun i => by rw [hball]; rfl
    have e0 : (Knot.stereoInv (circleShear x) : EuclideanSpace ℝ (Fin 4)) 0 = M * planePoint p 0 :=
      e 0
    have e1 : (Knot.stereoInv (circleShear x) : EuclideanSpace ℝ (Fin 4)) 1 = M * planePoint p 1 :=
      e 1
    have e3 : (Knot.stereoInv (circleShear x) : EuclideanSpace ℝ (Fin 4)) 3 = M * planePoint p 2 :=
      e 2
    have e2 : (Knot.stereoInv (circleShear x) : EuclideanSpace ℝ (Fin 4)) 2 = 2 * z / N := by
      rw [hval]; rfl
    rw [hy, e0, e1, e2, e3, one_pow] at h4
    linear_combination -h4 - M ^ 2 * hu
  have hd : 1 ≤ 1 - (1 - h) * q := by nlinarith
  have hzh : z * (1 - (1 - h) * q) = ε * √(1 - (1 - h) ^ 2) := by
    rw [hzdef, stereoHeight, mul_assoc, div_mul_cancel₀ _ (by linarith : (1 : ℝ) - (1 - h) * q ≠ 0)]
  have hμ : (1 - h) ^ 2 + (z * (1 - (1 - h) * q)) ^ 2 = 1 := by
    rw [hzh, mul_pow, hε2, one_mul, Real.sq_sqrt (by nlinarith)]
    ring
  have hMh : M = 1 - h := by
    rw [hz'] at hMsq
    have : (M - (1 - h)) * ((M + (1 - h)) * (1 + z ^ 2 * q ^ 2) - 2 * z ^ 2 * q) = 0 := by
      linear_combination hMsq - hμ
    rcases mul_eq_zero.1 this with e | e
    · linarith
    · exfalso
      linarith [mul_nonneg (sq_nonneg z) (neg_nonneg.2 hp),
        mul_pos (show 0 < M + (1 - h) by linarith) (show (0 : ℝ) < 1 + z ^ 2 * q ^ 2 by positivity)]
  refine ⟨by rw [hball, hMh], ?_⟩
  rw [hval]
  show 2 * z / N = _
  rw [hz', hMh, hzh]

/-- The sphere with its third coordinate put first. -/
def sphereTurn : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toFun y := ⟨!₂[y.1 2, y.1 0, y.1 1, y.1 3], by
    have h := Knot.norm_sq_eq_sum_four y.1
    rw [mem_sphere_zero_iff_norm.1 y.2, one_pow] at h
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      Knot.norm_sq_eq_sum_four]
    simp
    linarith⟩
  invFun y := ⟨!₂[y.1 1, y.1 2, y.1 0, y.1 3], by
    have h := Knot.norm_sq_eq_sum_four y.1
    rw [mem_sphere_zero_iff_norm.1 y.2, one_pow] at h
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      Knot.norm_sq_eq_sum_four]
    simp
    linarith⟩
  left_inv y := by ext i; fin_cases i <;> rfl
  right_inv y := by ext i; fin_cases i <;> rfl
  continuous_toFun := by
    refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)).subtype_mk _
    fin_cases i
    exacts [(PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val,
      (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val,
      (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val,
      (PiLp.continuous_apply 2 _ 3).comp continuous_subtype_val]
  continuous_invFun := by
    refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)).subtype_mk _
    fin_cases i
    exacts [(PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val,
      (PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val,
      (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val,
      (PiLp.continuous_apply 2 _ 3).comp continuous_subtype_val]

/-- A homeomorphism of the plane, at every height. -/
def liftPlane (e : ℂ ≃ₜ ℂ) : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun x := atHeight (toPlane (e (Complex.equivRealProdCLM.symm (x 0, x 1)))) (x 2)
  invFun x := atHeight (toPlane (e.symm (Complex.equivRealProdCLM.symm (x 0, x 1)))) (x 2)
  left_inv x := by
    have h : ∀ w : ℂ, Complex.equivRealProdCLM.symm (w.re, w.im) = w :=
      Complex.equivRealProdCLM.symm_apply_apply
    ext i
    fin_cases i <;> simp [atHeight, toPlane, h]
  right_inv x := by
    have h : ∀ w : ℂ, Complex.equivRealProdCLM.symm (w.re, w.im) = w :=
      Complex.equivRealProdCLM.symm_apply_apply
    ext i
    fin_cases i <;> simp [atHeight, toPlane, h]
  continuous_toFun := continuous_atHeight (continuous_toPlane.comp (e.continuous.comp
    (Complex.equivRealProdCLM.symm.continuous.comp
      ((PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)))))
    (PiLp.continuous_apply 2 _ 2)
  continuous_invFun := continuous_atHeight (continuous_toPlane.comp (e.symm.continuous.comp
    (Complex.equivRealProdCLM.symm.continuous.comp
      ((PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)))))
    (PiLp.continuous_apply 2 _ 2)

theorem liftPlane_atHeight (e : ℂ ≃ₜ ℂ) (z : ℂ) (t : ℝ) :
    liftPlane e (atHeight (toPlane z) t) = atHeight (toPlane (e z)) t := by
  show atHeight (toPlane (e (Complex.equivRealProdCLM.symm (z.re, z.im)))) t = _
  congr 3

/-! ### The link of data -/

variable {n : ℕ} (D : BridgeData n)

/-- The height over the plane of the bridges of the data. -/
def verticalHeight (z : ℂ) : ℝ :=
  stereoHeight (dir z 2) (bridgeHeight D.points (dir z))

theorem bridgeHeight_le_half (P : Set (EuclideanSpace ℝ (Fin 3)))
    (σ : EuclideanSpace ℝ (Fin 3)) : bridgeHeight P σ ≤ 1 / 2 := by
  rw [bridgeHeight]
  linarith [min_le_left (1 : ℝ) (infDist σ P)]

theorem verticalHeight_nonneg (z : ℂ) : 0 ≤ verticalHeight D z :=
  (stereoHeight_mem (dir_two_neg z).le (bridgeHeight_mem_Ico _ _).1 (bridgeHeight_le_half _ _)).1

theorem verticalHeight_eq_zero_iff (hn : 0 < n) (z : ℂ) :
    verticalHeight D z = 0 ↔ ∃ i b, z = D.upperEnd i b := by
  have hfin : D.points.Finite := finite_range _
  rw [verticalHeight, (stereoHeight_mem (dir_two_neg z).le (bridgeHeight_mem_Ico _ _).1
    (bridgeHeight_le_half _ _)).2.2,
    bridgeHeight_eq_zero_iff hfin.isClosed ⟨_, ⟨(⟨0, hn⟩, true), rfl⟩⟩]
  simp only [BridgeData.points, mem_range, Prod.exists, dir_injective.eq_iff, @eq_comm _ z]

theorem continuous_verticalHeight : Continuous (verticalHeight D) := by
  have hb : Continuous fun z => bridgeHeight D.points (dir z) :=
    (continuous_bridgeHeight _).comp continuous_dir
  have hq : Continuous fun z => dir z 2 := (PiLp.continuous_apply 2 _ 2).comp continuous_dir
  refine ((continuous_const.sub ((continuous_const.sub hb).pow 2)).sqrt).div
    (continuous_const.sub ((continuous_const.sub hb).mul hq)) fun z => ne_of_gt ?_
  nlinarith [dir_two_neg z, bridgeHeight_le_half D.points (dir z)]

/-- The link of the data as graphs over the plane. -/
def verticalLink : Set (EuclideanSpace ℝ (Fin 3)) :=
  (fun z => atHeight (toPlane z) (verticalHeight D z)) '' (⋃ i, D.upper i) ∪
    (fun z => atHeight (toPlane z) (-verticalHeight D z)) '' ⋃ i, D.lower i

/-- **The link of data is the link of graphs over the plane.** -/
theorem exists_homeomorph_verticalLink :
    ∃ Ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Ψ '' (Knot.stereoInv '' verticalLink D) = D.carrier := by
  obtain ⟨R, hR⟩ := ((isCompact_iUnion fun i => (D.isArc_upper i).isCompact).union
    (isCompact_iUnion fun i => (D.isArc_lower i).isCompact)).isBounded.exists_norm_le
  set R' := max R 0
  have hR' : 0 ≤ R' := le_max_right _ _
  obtain ⟨Ψ₁, hΨ₁, -⟩ := Knot.exists_homeomorph_sphere_stereoInv (liftPlane (planeSquash hR'))
  obtain ⟨Ψ₂, hΨ₂, -⟩ := Knot.exists_homeomorph_sphere_stereoInv circleShear
  let inBall (z : ℂ) : ClosedBall 3 := ⟨(1 - bridgeHeight D.points (dir z)) • dir z, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_dir, mul_one, Real.norm_eq_abs, abs_le]
    obtain ⟨a, b⟩ := bridgeHeight_mem_Ico D.points (dir z)
    constructor <;> linarith⟩
  have key : ∀ (u : ℤˣ) (z : ℂ), ‖z‖ ≤ R' →
      ((Ψ₁.trans Ψ₂).trans sphereTurn)
        (Knot.stereoInv (atHeight (toPlane z) (((u : ℤ) : ℝ) * verticalHeight D z))) =
      ClosedBall.hemisphere u (inBall z) := by
    intro u z hz
    have hu : ((u : ℤ) : ℝ) = 1 ∨ ((u : ℤ) : ℝ) = -1 := by
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    simp only [Homeomorph.trans_apply, hΨ₁, hΨ₂, liftPlane_atHeight]
    obtain ⟨hb, h2⟩ := stereoInv_circleShear_atHeight (toPlane (planeSquash hR' z))
      (by rw [planePoint_planeSquash hR' hz]; exact (dir_two_neg z).le) hu
      (bridgeHeight_mem_Ico D.points (dir z)).1 (bridgeHeight_le_half _ _)
    rw [planePoint_planeSquash hR' hz] at hb h2
    have hsq : ‖(inBall z).val‖ ^ 2 = (1 - bridgeHeight D.points (dir z)) ^ 2 := by
      show ‖(1 - bridgeHeight D.points (dir z)) • dir z‖ ^ 2 = _
      rw [norm_smul, norm_dir, mul_one, Real.norm_eq_abs, sq_abs]
    refine Subtype.ext (PiLp.ext fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [ClosedBall.hemisphere_apply_zero, hsq]
      exact h2
    · rw [ClosedBall.hemisphere_apply_succ]
      show _ = ((1 - bridgeHeight D.points (dir z)) • dir z) j
      rw [← hb]
      fin_cases j <;> rfl
  refine ⟨(Ψ₁.trans Ψ₂).trans sphereTurn, ?_⟩
  have part : ∀ (u : ℤˣ) (A : Fin n → Set ℂ), (∀ z ∈ ⋃ i, A i, ‖z‖ ≤ R') →
      ((Ψ₁.trans Ψ₂).trans sphereTurn) '' (Knot.stereoInv ''
        ((fun z => atHeight (toPlane z) (((u : ℤ) : ℝ) * verticalHeight D z)) '' ⋃ i, A i)) =
      ClosedBall.hemisphere u '' {x | x.val ∈ D.bridges A} := by
    intro u A hA
    rw [image_image, image_image, image_congr fun z hz => key u z (hA z hz),
      ← image_image (ClosedBall.hemisphere u) inBall]
    congr 1
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨dir z, ⟨z, hz, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, hx⟩
      exact ⟨z, hz, ClosedBall.ext hx⟩
  have hup := part 1 D.upper fun z hz => (hR z (Or.inl hz)).trans (le_max_left _ _)
  have hlo := part (-1) D.lower fun z hz => (hR z (Or.inr hz)).trans (le_max_left _ _)
  simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul] at hup hlo
  rw [verticalLink, image_union, image_union, hup, hlo]
  rfl

end BranchedCover.BridgeLink
