import Canon.Lemmas.Bordism.Torus.HandlePolynomial
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Coordinates on the slabs of the functions containing the handles

Outside the sphere of radius `1/2` a point `(v, w)` of `(ℝ × U) × W` is given by the direction
`ξ` of `v`, by `a = |v|² - 1` and by `w`, and `ringFun 1 0` is `a² + |w|² + ξ₀ / 16`.  This
identifies its levels near `1/4` with products of two spheres and its levels near `0` with
spheres, and turns it into `1/16 - |p|² + a² + |w|²` near the north pole.  All maps are
restrictions of smooth maps of the ambient spaces.

## Main results

* `HigherBord.TorusHandle.sphereMap`, `HigherBord.TorusHandle.sphereInv`: the coordinates.
* `HigherBord.TorusHandle.middleMap`, `HigherBord.TorusHandle.middleInv`: levels near `1/4`.
* `HigherBord.TorusHandle.bottomMap`, `HigherBord.TorusHandle.bottomInv`: levels near `0`.
* `HigherBord.TorusHandle.poleMap`, `HigherBord.TorusHandle.poleInv`: the chart at the pole.
-/

open Set
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace HigherBord.TorusHandle

variable {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W]

/-! ### Polar coordinates -/

/-- The direction, the radial coordinate and the last coordinate. -/
def sphereMap (v : ℝ × U × W) : (ℝ × U) × (ℝ × W) :=
  (invSqrt (1 / 4) (sqRadius v) • (v.1, v.2.1), (sqRadius v - 1, v.2.2))

/-- The point with given direction, radial coordinate and last coordinate. -/
def sphereInv (q : (ℝ × U) × (ℝ × W)) : ℝ × U × W :=
  (sqrtExt (1 / 4) (1 + q.2.1) * q.1.1, sqrtExt (1 / 4) (1 + q.2.1) • q.1.2, q.2.2)

theorem contDiff_sphereMap : ContDiff ℝ ∞ (sphereMap (U := U) (W := W)) :=
  (((contDiff_invSqrt (by norm_num)).comp contDiff_sqRadius).smul
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
    ((contDiff_sqRadius.sub contDiff_const).prodMk (contDiff_snd.comp contDiff_snd))

theorem contDiff_sphereInv : ContDiff ℝ ∞ (sphereInv (U := U) (W := W)) := by
  have h : ContDiff ℝ ∞ fun q : (ℝ × U) × (ℝ × W) => sqrtExt (1 / 4) (1 + q.2.1) :=
    (contDiff_sqrtExt (by norm_num)).comp
      (contDiff_const.add (contDiff_fst.comp contDiff_snd))
  exact (h.mul (contDiff_fst.comp contDiff_fst)).prodMk
    ((h.smul (contDiff_snd.comp contDiff_fst)).prodMk (contDiff_snd.comp contDiff_snd))

variable {v : ℝ × U × W} {q : (ℝ × U) × (ℝ × W)}

omit [NormedAddCommGroup W] [InnerProductSpace ℝ W] in
theorem sphereMap_mem (hv : 1 / 4 ≤ sqRadius v) :
    (sphereMap v).1.1 ^ 2 + ‖(sphereMap v).1.2‖ ^ 2 = 1 := by
  have hx : 0 < sqRadius v := lt_of_lt_of_le (by norm_num) hv
  simp only [sphereMap, Prod.smul_mk, smul_eq_mul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    invSqrt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hv, inv_pow, Real.sq_sqrt hx.le]
  rw [← mul_add]
  exact inv_mul_cancel₀ hx.ne'

omit [NormedAddCommGroup W] [InnerProductSpace ℝ W] in
theorem sphereInv_sphereMap (hv : 1 / 4 ≤ sqRadius v) : sphereInv (sphereMap v) = v := by
  have hx : 0 < sqRadius v := lt_of_lt_of_le (by norm_num) hv
  simp only [sphereInv, sphereMap, add_sub_cancel, Prod.smul_mk, smul_eq_mul, smul_smul,
    ← mul_assoc, invSqrt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hv,
    sqrtExt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hv, mul_inv_cancel₀ (Real.sqrt_pos.2 hx).ne',
    one_mul, one_smul]

omit [NormedAddCommGroup W] [InnerProductSpace ℝ W] in
theorem sqRadius_sphereInv (hξ : q.1.1 ^ 2 + ‖q.1.2‖ ^ 2 = 1) (ha : 1 / 4 ≤ 1 + q.2.1) :
    sqRadius (sphereInv q) = 1 + q.2.1 := by
  have hx : 0 ≤ 1 + q.2.1 := le_trans (by norm_num) ha
  simp only [sqRadius, sphereInv, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    sqrtExt_of_le (by norm_num : (0 : ℝ) < 1 / 4) ha, Real.sq_sqrt hx]
  rw [← mul_add, hξ, mul_one]

omit [NormedAddCommGroup W] [InnerProductSpace ℝ W] in
theorem sphereMap_sphereInv (hξ : q.1.1 ^ 2 + ‖q.1.2‖ ^ 2 = 1) (ha : 1 / 4 ≤ 1 + q.2.1) :
    sphereMap (sphereInv q) = q := by
  have hx : 0 < 1 + q.2.1 := lt_of_lt_of_le (by norm_num) ha
  rw [sphereMap, sqRadius_sphereInv hξ ha]
  simp only [sphereInv, invSqrt_of_le (by norm_num : (0 : ℝ) < 1 / 4) ha,
    sqrtExt_of_le (by norm_num : (0 : ℝ) < 1 / 4) ha, Prod.smul_mk, smul_eq_mul, smul_smul,
    ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 hx).ne', one_mul, one_smul, add_sub_cancel_left,
    Prod.mk.eta]

omit [InnerProductSpace ℝ U] [InnerProductSpace ℝ W] in
theorem quarter_lt_sqRadius (hv : ringFun 1 0 v ≤ 3 / 8) : 1 / 4 < sqRadius v := by
  refine lt_of_not_ge fun h => ?_
  linarith [half_le_ringFun (s := 0) ⟨le_rfl, zero_le_one⟩ h]

omit [InnerProductSpace ℝ W] in
theorem ringFun_eq_sphereMap :
    ringFun 1 0 v =
      (sphereMap v).2.1 ^ 2 + ‖(sphereMap v).2.2‖ ^ 2 + (sphereMap v).1.1 / 16 := by
  simp only [ringFun, sphereMap, ringWeight, Prod.smul_mk, smul_eq_mul, sub_zero, one_mul,
    add_zero]
  ring

omit [InnerProductSpace ℝ W] in
theorem ringFun_sphereInv (hξ : q.1.1 ^ 2 + ‖q.1.2‖ ^ 2 = 1) (ha : 1 / 4 ≤ 1 + q.2.1) :
    ringFun 1 0 (sphereInv q) = q.2.1 ^ 2 + ‖q.2.2‖ ^ 2 + q.1.1 / 16 := by
  rw [ringFun_eq_sphereMap, sphereMap_sphereInv hξ ha]

/-! ### The two stereographic charts of the sphere -/

/-- The chart of the unit sphere of `ℝ × U` at the pole `τ`. -/
def capMap (τ : ℝ) (ξ : ℝ × U) : U := invSqrt (1 / 8) (1 + τ * ξ.1) • ξ.2

/-- The point of the unit sphere with the coordinate `p` in the chart at the pole `τ`. -/
def capInv (τ : ℝ) (p : U) : ℝ × U :=
  (τ * (1 - ‖p‖ ^ 2), sqrtExt (1 / 8) (2 - ‖p‖ ^ 2) • p)

theorem contDiff_capMap (τ : ℝ) : ContDiff ℝ ∞ (capMap (U := U) τ) :=
  ((contDiff_invSqrt (by norm_num)).comp
    (contDiff_const.add (contDiff_const.mul contDiff_fst))).smul contDiff_snd

theorem contDiff_capInv (τ : ℝ) : ContDiff ℝ ∞ (capInv (U := U) τ) :=
  (contDiff_const.mul (contDiff_const.sub (contDiff_id.norm_sq ℝ))).prodMk
    (((contDiff_sqrtExt (by norm_num)).comp (contDiff_const.sub (contDiff_id.norm_sq ℝ))).smul
      contDiff_id)

variable {τ : ℝ} {ξ : ℝ × U} {p : U}

theorem one_sub_sq_norm_capMap (hτ : τ ^ 2 = 1) (hξ : ξ.1 ^ 2 + ‖ξ.2‖ ^ 2 = 1)
    (h : 1 / 8 ≤ 1 + τ * ξ.1) : 1 - ‖capMap τ ξ‖ ^ 2 = τ * ξ.1 := by
  have hx : 0 < 1 + τ * ξ.1 := lt_of_lt_of_le (by norm_num) h
  simp only [capMap, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    invSqrt_of_le (by norm_num : (0 : ℝ) < 1 / 8) h, inv_pow, Real.sq_sqrt hx.le]
  field_simp
  linear_combination -hξ - (ξ.1 ^ 2) * hτ

theorem capInv_capMap (hτ : τ ^ 2 = 1) (hξ : ξ.1 ^ 2 + ‖ξ.2‖ ^ 2 = 1)
    (h : 1 / 8 ≤ 1 + τ * ξ.1) : capInv τ (capMap τ ξ) = ξ := by
  have hx : 0 < 1 + τ * ξ.1 := lt_of_lt_of_le (by norm_num) h
  have h1 := one_sub_sq_norm_capMap hτ hξ h
  rw [capInv, h1, show (2 : ℝ) - ‖capMap τ ξ‖ ^ 2 = 1 + τ * ξ.1 by linarith]
  simp only [capMap, smul_smul, invSqrt_of_le (by norm_num : (0 : ℝ) < 1 / 8) h,
    sqrtExt_of_le (by norm_num : (0 : ℝ) < 1 / 8) h, mul_inv_cancel₀ (Real.sqrt_pos.2 hx).ne',
    one_smul]
  exact Prod.ext (by simp only; linear_combination ξ.1 * hτ) rfl

theorem capInv_mem (hτ : τ ^ 2 = 1) (hp : ‖p‖ ^ 2 ≤ 15 / 8) :
    (capInv τ p).1 ^ 2 + ‖(capInv τ p).2‖ ^ 2 = 1 := by
  have h : 1 / 8 ≤ 2 - ‖p‖ ^ 2 := by linarith
  simp only [capInv, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hτ, one_mul,
    sqrtExt_of_le (by norm_num : (0 : ℝ) < 1 / 8) h, Real.sq_sqrt (by linarith : 0 ≤ 2 - ‖p‖ ^ 2)]
  ring

theorem capMap_capInv (hτ : τ ^ 2 = 1) (hp : ‖p‖ ^ 2 ≤ 15 / 8) :
    capMap τ (capInv τ p) = p := by
  have h : 1 / 8 ≤ 2 - ‖p‖ ^ 2 := by linarith
  have h' : 1 + τ * (capInv τ p).1 = 2 - ‖p‖ ^ 2 := by
    simp only [capInv]; linear_combination (1 - ‖p‖ ^ 2) * hτ
  rw [capMap, h']
  simp only [capInv, smul_smul, invSqrt_of_le (by norm_num : (0 : ℝ) < 1 / 8) h,
    sqrtExt_of_le (by norm_num : (0 : ℝ) < 1 / 8) h,
    inv_mul_cancel₀ (Real.sqrt_pos.2 (by linarith : 0 < 2 - ‖p‖ ^ 2)).ne', one_smul]

/-! ### The levels near `1/4` -/

/-- A level near `1/4` as a product of two spheres, with the value of the function. -/
def middleMap (v : ℝ × U × W) : ((ℝ × U) × (ℝ × W)) × ℝ :=
  (((sphereMap v).1,
    invSqrt (1 / 32) (ringFun 1 0 v - (sphereMap v).1.1 / 16) • (sphereMap v).2), ringFun 1 0 v)

/-- The inverse of `middleMap`. -/
def middleInv (q : ((ℝ × U) × (ℝ × W)) × ℝ) : ℝ × U × W :=
  sphereInv (q.1.1, sqrtExt (1 / 32) (q.2 - q.1.1.1 / 16) • q.1.2)

theorem contDiff_middleMap : ContDiff ℝ ∞ (middleMap (U := U) (W := W)) := by
  have h : ContDiff ℝ ∞ fun v : ℝ × U × W => (sphereMap v).1 := contDiff_sphereMap.fst
  exact (h.prodMk (((contDiff_invSqrt (by norm_num)).comp
    ((contDiff_ringFun_apply 1 0).sub (h.fst.div_const 16))).smul contDiff_sphereMap.snd)).prodMk
    (contDiff_ringFun_apply 1 0)

theorem contDiff_middleInv : ContDiff ℝ ∞ (middleInv (U := U) (W := W)) := by
  have h : ContDiff ℝ ∞ fun q : ((ℝ × U) × (ℝ × W)) × ℝ => q.1.1 := contDiff_fst.fst
  exact contDiff_sphereInv.comp (h.prodMk (((contDiff_sqrtExt (by norm_num)).comp
    (contDiff_snd.sub (h.fst.div_const 16))).smul contDiff_fst.snd))

omit [NormedAddCommGroup W] [InnerProductSpace ℝ W] in
theorem abs_fst_sphereMap_le (hv : 1 / 4 ≤ sqRadius v) : |(sphereMap v).1.1| ≤ 1 :=
  abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sphereMap_mem hv, norm_nonneg (sphereMap v).1.2])

theorem middleMap_mem (h1 : 1 / 8 ≤ ringFun 1 0 v) (h2 : ringFun 1 0 v ≤ 3 / 8) :
    (middleMap v).1.1.1 ^ 2 + ‖(middleMap v).1.1.2‖ ^ 2 = 1 ∧
      (middleMap v).1.2.1 ^ 2 + ‖(middleMap v).1.2.2‖ ^ 2 = 1 ∧
      (middleMap v).2 = ringFun 1 0 v := by
  have hR := (quarter_lt_sqRadius h2).le
  have hξ := abs_le.1 (abs_fst_sphereMap_le hR)
  have hc : 1 / 32 ≤ ringFun 1 0 v - (sphereMap v).1.1 / 16 := by linarith
  refine ⟨sphereMap_mem hR, ?_, rfl⟩
  simp only [middleMap, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, invSqrt_of_le (by norm_num : (0 : ℝ) < 1 / 32) hc, inv_pow,
    Real.sq_sqrt (le_trans (by norm_num) hc)]
  rw [← mul_add, inv_mul_eq_div, div_eq_one_iff_eq (by linarith)]
  linarith [ringFun_eq_sphereMap (v := v)]

theorem middleInv_middleMap (h1 : 1 / 8 ≤ ringFun 1 0 v) (h2 : ringFun 1 0 v ≤ 3 / 8) :
    middleInv (middleMap v) = v := by
  have hR := (quarter_lt_sqRadius h2).le
  have hξ := abs_le.1 (abs_fst_sphereMap_le hR)
  have hc : 1 / 32 ≤ ringFun 1 0 v - (sphereMap v).1.1 / 16 := by linarith
  simp only [middleInv, middleMap, smul_smul, invSqrt_of_le (by norm_num : (0 : ℝ) < 1 / 32) hc,
    sqrtExt_of_le (by norm_num : (0 : ℝ) < 1 / 32) hc,
    mul_inv_cancel₀ (Real.sqrt_pos.2 (lt_of_lt_of_le (by norm_num) hc)).ne', one_smul,
    Prod.mk.eta]
  exact sphereInv_sphereMap hR

variable {c : ℝ} {b : ℝ × W}

/-- A point of the product of spheres gives a point of the level `c`. -/
theorem middleInv_spec (hξ : ξ.1 ^ 2 + ‖ξ.2‖ ^ 2 = 1) (hb : b.1 ^ 2 + ‖b.2‖ ^ 2 = 1)
    (h1 : 1 / 8 ≤ c) (h2 : c ≤ 3 / 8) :
    ringFun 1 0 (middleInv ((ξ, b), c)) = c ∧
      middleMap (middleInv ((ξ, b), c)) = ((ξ, b), c) := by
  have hξ' : |ξ.1| ≤ 1 :=
    abs_le_one_iff_mul_self_le_one.2 (by nlinarith [norm_nonneg ξ.2])
  obtain ⟨h3, h4⟩ := abs_le.1 hξ'
  have hc : 1 / 32 ≤ c - ξ.1 / 16 := by linarith
  set ρ := √(c - ξ.1 / 16) with hρdef
  have hρ : 0 < ρ := Real.sqrt_pos.2 (by linarith)
  have hρ2 : ρ ^ 2 = c - ξ.1 / 16 := Real.sq_sqrt (by linarith)
  have ha : 1 / 4 ≤ 1 + (ρ • b).1 := by
    simp only [Prod.smul_fst, smul_eq_mul]
    nlinarith [sq_nonneg ‖b.2‖, sq_nonneg (ρ * b.1 + 3 / 4)]
  have he : middleInv ((ξ, b), c) = sphereInv (ξ, ρ • b) := by
    simp only [middleInv, sqrtExt_of_le (by norm_num : (0 : ℝ) < 1 / 32) hc, hρdef]
  have hf : ringFun 1 0 (middleInv ((ξ, b), c)) = c := by
    rw [he, ringFun_sphereInv hξ ha]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs]
    rw [← mul_add, hb, hρ2]; ring
  refine ⟨hf, ?_⟩
  rw [middleMap, hf, he, sphereMap_sphereInv hξ ha]
  simp only [invSqrt_of_le (by norm_num : (0 : ℝ) < 1 / 32) hc, smul_smul, ← hρdef,
    inv_mul_cancel₀ hρ.ne', one_smul]

/-! ### The levels near `0` -/

/-- A level near zero as a sphere, with the value of the function. -/
def bottomMap (v : ℝ × U × W) : (U × (ℝ × W)) × ℝ :=
  (invSqrt (1 / 32) (1 / 16 + ringFun 1 0 v) •
    ((1 / 4 : ℝ) • capMap (-1) (sphereMap v).1, (sphereMap v).2), ringFun 1 0 v)

/-- The inverse of `bottomMap`. -/
def bottomInv (q : (U × (ℝ × W)) × ℝ) : ℝ × U × W :=
  sphereInv (capInv (-1) ((4 * sqrtExt (1 / 32) (1 / 16 + q.2)) • q.1.1),
    sqrtExt (1 / 32) (1 / 16 + q.2) • q.1.2)

theorem contDiff_bottomMap : ContDiff ℝ ∞ (bottomMap (U := U) (W := W)) :=
  (((contDiff_invSqrt (by norm_num)).comp
    (contDiff_const.add (contDiff_ringFun_apply 1 0))).smul
    ((((contDiff_capMap (-1)).comp contDiff_sphereMap.fst).const_smul (1 / 4 : ℝ)).prodMk
      contDiff_sphereMap.snd)).prodMk (contDiff_ringFun_apply 1 0)

theorem contDiff_bottomInv : ContDiff ℝ ∞ (bottomInv (U := U) (W := W)) := by
  have h : ContDiff ℝ ∞ fun q : (U × (ℝ × W)) × ℝ => sqrtExt (1 / 32) (1 / 16 + q.2) :=
    (contDiff_sqrtExt (by norm_num)).comp (contDiff_const.add contDiff_snd)
  exact contDiff_sphereInv.comp (((contDiff_capInv (-1)).comp
    ((contDiff_const.mul h).smul contDiff_fst.fst)).prodMk (h.smul contDiff_fst.snd))

theorem bottomMap_mem (h : |ringFun 1 0 v| ≤ 1 / 8192) :
    (‖(bottomMap v).1.1‖ ^ 2 + ((bottomMap v).1.2.1 ^ 2 + ‖(bottomMap v).1.2.2‖ ^ 2) = 1) ∧
      (bottomMap v).2 = ringFun 1 0 v := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hR := (quarter_lt_sqRadius (v := v) (by linarith)).le
  have hf := ringFun_eq_sphereMap (v := v)
  have hcap : 1 / 8 ≤ 1 + (-1 : ℝ) * (sphereMap v).1.1 := by
    nlinarith [sq_nonneg (sphereMap v).2.1, sq_nonneg ‖(sphereMap v).2.2‖]
  have hp := one_sub_sq_norm_capMap (by norm_num) (sphereMap_mem hR) hcap
  have hc : 1 / 32 ≤ 1 / 16 + ringFun 1 0 v := by linarith
  refine ⟨?_, rfl⟩
  simp only [bottomMap, Prod.smul_fst, Prod.smul_snd, smul_smul, smul_eq_mul, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, invSqrt_of_le (by norm_num : (0 : ℝ) < 1 / 32) hc, inv_pow,
    Real.sq_sqrt (le_trans (by norm_num) hc)]
  rw [← mul_add, mul_assoc, ← mul_add, inv_mul_eq_div, div_eq_one_iff_eq (by linarith)]
  linear_combination -hf - hp / 16

theorem bottomInv_bottomMap (h : |ringFun 1 0 v| ≤ 1 / 8192) : bottomInv (bottomMap v) = v := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hR := (quarter_lt_sqRadius (v := v) (by linarith)).le
  have hf := ringFun_eq_sphereMap (v := v)
  have hcap : 1 / 8 ≤ 1 + (-1 : ℝ) * (sphereMap v).1.1 := by
    nlinarith [sq_nonneg (sphereMap v).2.1, sq_nonneg ‖(sphereMap v).2.2‖]
  have hc : 1 / 32 ≤ 1 / 16 + ringFun 1 0 v := by linarith
  have hs := (Real.sqrt_pos.2 (lt_of_lt_of_le (by norm_num) hc)).ne'
  simp only [bottomInv, bottomMap, Prod.smul_mk, smul_smul,
    invSqrt_of_le (by norm_num : (0 : ℝ) < 1 / 32) hc,
    sqrtExt_of_le (by norm_num : (0 : ℝ) < 1 / 32) hc, mul_inv_cancel₀ hs, one_smul]
  have h4 : ∀ x : ℝ, 4 * x * (x⁻¹ * (1 / 4)) = x * x⁻¹ := fun x => by ring
  rw [h4, mul_inv_cancel₀ hs, one_smul, capInv_capMap (by norm_num) (sphereMap_mem hR) hcap,
    Prod.mk.eta]
  exact sphereInv_sphereMap hR

/-- A point of the sphere gives a point of the level `c`. -/
theorem bottomInv_spec {y : U × (ℝ × W)} (hy : ‖y.1‖ ^ 2 + (y.2.1 ^ 2 + ‖y.2.2‖ ^ 2) = 1)
    (hc : |c| ≤ 1 / 8192) :
    ringFun 1 0 (bottomInv (y, c)) = c ∧ bottomMap (bottomInv (y, c)) = (y, c) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hc
  have hc' : 1 / 32 ≤ 1 / 16 + c := by linarith
  set ρ := √(1 / 16 + c) with hρdef
  have hρ : 0 < ρ := Real.sqrt_pos.2 (by linarith)
  have hρ2 : ρ ^ 2 = 1 / 16 + c := Real.sq_sqrt (by linarith)
  have hρ4 : |4 * ρ| ^ 2 = 1 + 16 * c := by rw [sq_abs, mul_pow, hρ2]; ring
  have hp : ‖(4 * ρ) • y.1‖ ^ 2 ≤ 15 / 8 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, hρ4]
    nlinarith [sq_nonneg y.2.1, sq_nonneg ‖y.2.2‖, sq_nonneg ‖y.1‖]
  have hmem := capInv_mem (τ := -1) (by norm_num) hp
  have ha : 1 / 4 ≤ 1 + (ρ • y.2).1 := by
    simp only [Prod.smul_fst, smul_eq_mul]
    nlinarith [sq_nonneg ‖y.1‖, sq_nonneg ‖y.2.2‖, sq_nonneg (ρ * y.2.1 + 3 / 4)]
  have he : bottomInv (y, c) = sphereInv (capInv (-1) ((4 * ρ) • y.1), ρ • y.2) := by
    simp only [bottomInv, sqrtExt_of_le (by norm_num : (0 : ℝ) < 1 / 32) hc', hρdef]
  have hf : ringFun 1 0 (bottomInv (y, c)) = c := by
    rw [he, ringFun_sphereInv hmem ha]
    simp only [capInv, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    linear_combination (y.2.1 ^ 2 + ‖y.2.2‖ ^ 2 + ‖y.1‖ ^ 2) * hρ2 + (1 / 16 + c) * hy
  refine ⟨hf, ?_⟩
  rw [bottomMap, hf, he, sphereMap_sphereInv hmem ha]
  simp only [capMap_capInv (τ := -1) (by norm_num) hp,
    invSqrt_of_le (by norm_num : (0 : ℝ) < 1 / 32) hc', Prod.smul_mk, smul_smul, ← hρdef,
    inv_mul_cancel₀ hρ.ne', one_smul]
  rw [show ρ⁻¹ * (1 / 4 * (4 * ρ)) = 1 by field_simp, one_smul]

/-! ### The chart at the pole -/

/-- The coordinates at the north pole. -/
def poleMap (v : ℝ × U × W) : U × (ℝ × W) :=
  ((1 / 4 : ℝ) • capMap 1 (sphereMap v).1, (sphereMap v).2)

/-- The inverse of `poleMap`. -/
def poleInv (q : U × (ℝ × W)) : ℝ × U × W :=
  sphereInv (capInv 1 ((4 : ℝ) • q.1), q.2)

theorem contDiff_poleMap : ContDiff ℝ ∞ (poleMap (U := U) (W := W)) :=
  (((contDiff_capMap 1).comp contDiff_sphereMap.fst).const_smul (1 / 4 : ℝ)).prodMk
    contDiff_sphereMap.snd

theorem contDiff_poleInv : ContDiff ℝ ∞ (poleInv (U := U) (W := W)) :=
  contDiff_sphereInv.comp
    (((contDiff_capInv 1).comp (contDiff_fst.const_smul (4 : ℝ))).prodMk contDiff_snd)

omit [NormedAddCommGroup W] [InnerProductSpace ℝ W] in
theorem poleInv_poleMap (hR : 1 / 4 ≤ sqRadius v) (h : 1 / 8 ≤ 1 + (sphereMap v).1.1) :
    poleInv (poleMap v) = v := by
  rw [poleInv, poleMap, smul_smul, show (4 : ℝ) * (1 / 4) = 1 by norm_num, one_smul,
    capInv_capMap (by norm_num) (sphereMap_mem hR) (by rwa [one_mul])]
  exact sphereInv_sphereMap hR

omit [InnerProductSpace ℝ W] in
theorem poleInv_spec {y : U × (ℝ × W)} (hu : ‖y.1‖ ^ 2 ≤ 15 / 128) (ha : 1 / 4 ≤ 1 + y.2.1) :
    ringFun 1 0 (poleInv y) = 1 / 16 - ‖y.1‖ ^ 2 + (y.2.1 ^ 2 + ‖y.2.2‖ ^ 2) ∧
      poleMap (poleInv y) = y := by
  have hp : ‖(4 : ℝ) • y.1‖ ^ 2 ≤ 15 / 8 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; linarith
  have hmem := capInv_mem (τ := 1) (by norm_num) hp
  refine ⟨?_, ?_⟩
  · rw [poleInv, ringFun_sphereInv hmem ha]
    simp only [capInv, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, one_mul]
    ring
  · rw [poleMap, poleInv, sphereMap_sphereInv hmem ha]
    simp only [capMap_capInv (τ := 1) (by norm_num) hp, smul_smul]
    rw [show (1 / 4 : ℝ) * 4 = 1 by norm_num, one_smul]

end HigherBord.TorusHandle
