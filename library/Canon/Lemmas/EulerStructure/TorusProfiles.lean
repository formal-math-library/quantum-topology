/-
Profiles of fields of the 3-sphere for the surgery on the unknot with framing minus one.
-/
import Canon.Lemmas.Knot.SphereTorusField
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Profiles of torus-invariant fields

The profiles are functions of `q = |z₂|²` on the 3-sphere.  The radius `r = |z₂| / |z₁|` of the
disc coordinate of the tubes of the great circle is read from `q`, exactly for `r ≤ 2`, and so is
the radius `1 / r` of the tubes of the other circle.

* On the solid torus `r ≤ 1` the fields `A T₁ + B R`: a field against the core in normal form on
  a collar, its opposite, a field along the core near it and the twist of that field along the
  core run backwards.
* On the exterior `r ≥ 1` the fields `A (T₁ - T₂) + B R`, for a sign `σ`: a field with the sign
  `σ` on the core of the exterior in normal form on a collar, its opposite, a straightened field
  and its twist along the core.
* The gluing of the image of the exterior field under the twist map with the field of the solid
  torus.
-/

open Set

noncomputable section

namespace Manifold3.UnknotCharge

/-- The clamping of a real number to the interval `[0, 1]`. -/
def unitClamp (r : ℝ) : ℝ := max 0 (min r 1)

/-- The radius `√(q / (1 - q))`, kept continuous at `q = 1`. -/
def innerRadius (q : ℝ) : ℝ := Real.sqrt (q / max (1 - q) (1 / 5))

/-- The radius `√((1 - q) / q)`, kept continuous at `q = 0`. -/
def outerRadius (q : ℝ) : ℝ := innerRadius (1 - q)

/-- The cut-off which is `1` on the core of the solid torus and `0` for `r ≥ 1 / 2`. -/
def coreCut (q : ℝ) : ℝ := unitClamp (1 - 2 * innerRadius q)

/-- The cut-off which is `0` for `r ≤ 3 / 2` and `1` for `r ≥ 2`. -/
def farCut (q : ℝ) : ℝ := unitClamp (2 * innerRadius q - 3)

/-- The axial profile of the field of the solid torus against the core. -/
def solidAxial (q : ℝ) : ℝ := -coreCut q

/-- The radial profile of the field of the solid torus, of size `c` on the outer collar. -/
def solidRadial (c q : ℝ) : ℝ := c / max (innerRadius q) (1 / 2)

/-- The parameter `s` of the collar of the solid torus, clamped to `[0, 1]`. -/
def solidCollar (q : ℝ) : ℝ := unitClamp (2 - 2 * innerRadius q)

/-- The axial profile of the opposite in the solid torus. -/
def solidOppositeAxial (q : ℝ) : ℝ := Real.sin (Real.pi * solidCollar q) + coreCut q

/-- The radial profile of the opposite in the solid torus. -/
def solidOppositeRadial (q : ℝ) : ℝ := Real.cos (Real.pi * solidCollar q) * solidRadial (1 / 2) q

/-- The radial profile of the straightened field of the solid torus. -/
def solidStraightRadial (q : ℝ) : ℝ := max 0 (q - 1 / 5)

/-- The axial profile of the twist in the solid torus. -/
def solidTwistAxial (q : ℝ) : ℝ := -Real.cos (Real.pi * unitClamp (2 * innerRadius q))

/-- The radial profile of the twist in the solid torus. -/
def solidTwistRadial (q : ℝ) : ℝ :=
  solidStraightRadial q + Real.pi * Real.sinc (Real.pi * unitClamp (2 * innerRadius q))

/-- The axial profile of the field of the exterior with the sign `σ` on its core. -/
def outerAxial (σ q : ℝ) : ℝ := σ * farCut q

/-- The radial profile of the field of the exterior, of size `c` on the collar. -/
def outerRadial (c q : ℝ) : ℝ := -c / max (innerRadius q) 1

/-- The parameter `s` of the collar of the exterior, clamped to `[0, 1]`. -/
def outerCollar (q : ℝ) : ℝ := unitClamp (2 * innerRadius q - 2)

/-- The axial profile of the opposite in the exterior. -/
def outerOppositeAxial (σ q : ℝ) : ℝ := Real.sin (Real.pi * outerCollar q) - σ * farCut q

/-- The radial profile of the opposite in the exterior. -/
def outerOppositeRadial (q : ℝ) : ℝ := Real.cos (Real.pi * outerCollar q) * outerRadial (1 / 2) q

/-- The radial profile of the straightened field of the exterior. -/
def outerStraightRadial (q : ℝ) : ℝ := -max 0 (4 / 5 - q)

/-- The axial profile of the twist in the exterior. -/
def outerTwistAxial (σ q : ℝ) : ℝ := σ * Real.cos (Real.pi * unitClamp (2 * outerRadius q))

/-- The radial profile of the twist in the exterior. -/
def outerTwistRadial (q : ℝ) : ℝ :=
  outerStraightRadial q - Real.pi * Real.sinc (Real.pi * unitClamp (2 * outerRadius q))

/-- The parameter `t` of the seam, clamped to `[0, 1]`. -/
def seamTime (q : ℝ) : ℝ := unitClamp (3 / 2 - innerRadius q)

/-- The profile of the glued field along the first rotation. -/
def gluedAxial (q : ℝ) : ℝ := Real.sin (Real.pi * seamTime q) - coreCut q

/-- The radial profile of the glued field. -/
def gluedRadial (q : ℝ) : ℝ := -Real.cos (Real.pi * seamTime q) / max (innerRadius q) (1 / 2)

/-- The profile of the glued field along the second rotation. -/
def gluedAngular (σ q : ℝ) : ℝ := -(σ * farCut q)

/-! ### Clamping and radii -/

/-- The clamping is continuous. -/
theorem continuous_unitClamp : Continuous unitClamp := by
  unfold unitClamp
  fun_prop

/-- A clamped number lies between `0` and `1`. -/
theorem unitClamp_mem (r : ℝ) : unitClamp r ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- Clamping fixes the numbers of `[0, 1]`. -/
theorem unitClamp_of_mem {r : ℝ} (h : r ∈ Icc (0 : ℝ) 1) : unitClamp r = r := by
  unfold unitClamp
  rw [min_eq_left h.2, max_eq_right h.1]

/-- Clamping sends the numbers `≤ 0` to `0`. -/
theorem unitClamp_of_nonpos {r : ℝ} (h : r ≤ 0) : unitClamp r = 0 :=
  max_eq_left ((min_le_left _ _).trans h)

/-- Clamping sends the numbers `≥ 1` to `1`. -/
theorem unitClamp_of_one_le {r : ℝ} (h : 1 ≤ r) : unitClamp r = 1 := by
  unfold unitClamp
  rw [min_eq_right h, max_eq_right zero_le_one]

/-- The inner radius is continuous. -/
theorem continuous_innerRadius : Continuous innerRadius := by
  unfold innerRadius
  refine Real.continuous_sqrt.comp (continuous_id.div (by fun_prop) fun q => ?_)
  exact (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'

/-- The outer radius is continuous. -/
theorem continuous_outerRadius : Continuous outerRadius :=
  continuous_innerRadius.comp (continuous_const.sub continuous_id)

/-- The inner radius of `r² / (1 + r²)` is `r` for `0 ≤ r ≤ 2`. -/
theorem innerRadius_sq {r : ℝ} (h0 : 0 ≤ r) (h2 : r ≤ 2) :
    innerRadius (r ^ 2 / (1 + r ^ 2)) = r := by
  have hd : (0 : ℝ) < 1 + r ^ 2 := by positivity
  have e : 1 - r ^ 2 / (1 + r ^ 2) = 1 / (1 + r ^ 2) := by
    field_simp
    ring
  have h : (1 : ℝ) / 5 ≤ 1 / (1 + r ^ 2) := by
    rw [div_le_div_iff₀ (by norm_num) hd]
    nlinarith
  unfold innerRadius
  rw [e, max_eq_left h, show r ^ 2 / (1 + r ^ 2) / (1 / (1 + r ^ 2)) = r ^ 2 by field_simp,
    Real.sqrt_sq h0]

/-- The outer radius of `1 - r² / (1 + r²)` is `r` for `0 ≤ r ≤ 2`. -/
theorem outerRadius_one_sub_sq {r : ℝ} (h0 : 0 ≤ r) (h2 : r ≤ 2) :
    outerRadius (1 - r ^ 2 / (1 + r ^ 2)) = r := by
  unfold outerRadius
  rw [sub_sub_cancel, innerRadius_sq h0 h2]

/-- The inner radius of `0` is `0`. -/
theorem innerRadius_zero : innerRadius 0 = 0 := by simp [innerRadius]

/-- For `q ≥ a² / (1 + a²)`, `0 ≤ a ≤ 2`, the inner radius is at least `a`. -/
theorem le_innerRadius {a q : ℝ} (h0 : 0 ≤ a) (h2 : a ≤ 2) (hq : a ^ 2 / (1 + a ^ 2) ≤ q) :
    a ≤ innerRadius q := by
  have hd : (0 : ℝ) < 1 + a ^ 2 := by positivity
  have hq0 : 0 ≤ q := le_trans (by positivity) hq
  rw [div_le_iff₀ hd] at hq
  have hpos : (0 : ℝ) < max (1 - q) (1 / 5) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  unfold innerRadius
  rw [Real.le_sqrt h0 (div_nonneg hq0 hpos.le), le_div_iff₀ hpos]
  rcases le_total (1 - q) (1 / 5) with h | h
  · rw [max_eq_right h]
    nlinarith
  · rw [max_eq_left h]
    nlinarith

/-- For `q ≤ a² / (1 + a²)`, `a ≥ 0`, the inner radius is at most `a`. -/
theorem innerRadius_le {a q : ℝ} (h0 : 0 ≤ a) (hq : q ≤ a ^ 2 / (1 + a ^ 2)) :
    innerRadius q ≤ a := by
  have hd : (0 : ℝ) < 1 + a ^ 2 := by positivity
  rw [le_div_iff₀ hd] at hq
  have hpos : (0 : ℝ) < max (1 - q) (1 / 5) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  unfold innerRadius
  rw [Real.sqrt_le_left h0, div_le_iff₀ hpos]
  nlinarith [le_max_left (1 - q) (1 / 5)]

/-! ### Continuity of the profiles -/

/-- The cut-off of the core is continuous. -/
theorem continuous_coreCut : Continuous coreCut :=
  continuous_unitClamp.comp (continuous_const.sub (continuous_const.mul continuous_innerRadius))

/-- The cut-off of the exterior is continuous. -/
theorem continuous_farCut : Continuous farCut :=
  continuous_unitClamp.comp ((continuous_const.mul continuous_innerRadius).sub continuous_const)

/-- The axial profile of the solid torus is continuous. -/
theorem continuous_solidAxial : Continuous solidAxial := continuous_coreCut.neg

/-- The radial profile of the solid torus is continuous. -/
theorem continuous_solidRadial (c : ℝ) : Continuous (solidRadial c) :=
  continuous_const.div (continuous_innerRadius.max continuous_const) fun _ =>
    (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'

/-- The collar parameter of the solid torus is continuous. -/
theorem continuous_solidCollar : Continuous solidCollar :=
  continuous_unitClamp.comp (continuous_const.sub (continuous_const.mul continuous_innerRadius))

/-- The axial profile of the opposite in the solid torus is continuous. -/
theorem continuous_solidOppositeAxial : Continuous solidOppositeAxial :=
  (Real.continuous_sin.comp (continuous_const.mul continuous_solidCollar)).add continuous_coreCut

/-- The radial profile of the opposite in the solid torus is continuous. -/
theorem continuous_solidOppositeRadial : Continuous solidOppositeRadial :=
  (Real.continuous_cos.comp (continuous_const.mul continuous_solidCollar)).mul
    (continuous_solidRadial _)

/-- The straightened radial profile of the solid torus is continuous. -/
theorem continuous_solidStraightRadial : Continuous solidStraightRadial := by
  unfold solidStraightRadial
  fun_prop

/-- The axial profile of the twist in the solid torus is continuous. -/
theorem continuous_solidTwistAxial : Continuous solidTwistAxial :=
  (Real.continuous_cos.comp (continuous_const.mul
    (continuous_unitClamp.comp (continuous_const.mul continuous_innerRadius)))).neg

/-- The radial profile of the twist in the solid torus is continuous. -/
theorem continuous_solidTwistRadial : Continuous solidTwistRadial :=
  continuous_solidStraightRadial.add (continuous_const.mul (Real.continuous_sinc.comp
    (continuous_const.mul
      (continuous_unitClamp.comp (continuous_const.mul continuous_innerRadius)))))

/-- The axial profile of the exterior is continuous. -/
theorem continuous_outerAxial (σ : ℝ) : Continuous (outerAxial σ) :=
  continuous_const.mul continuous_farCut

/-- The radial profile of the exterior is continuous. -/
theorem continuous_outerRadial (c : ℝ) : Continuous (outerRadial c) :=
  continuous_const.div (continuous_innerRadius.max continuous_const) fun _ =>
    (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'

/-- The collar parameter of the exterior is continuous. -/
theorem continuous_outerCollar : Continuous outerCollar :=
  continuous_unitClamp.comp ((continuous_const.mul continuous_innerRadius).sub continuous_const)

/-- The axial profile of the opposite in the exterior is continuous. -/
theorem continuous_outerOppositeAxial (σ : ℝ) : Continuous (outerOppositeAxial σ) :=
  (Real.continuous_sin.comp (continuous_const.mul continuous_outerCollar)).sub
    (continuous_const.mul continuous_farCut)

/-- The radial profile of the opposite in the exterior is continuous. -/
theorem continuous_outerOppositeRadial : Continuous outerOppositeRadial :=
  (Real.continuous_cos.comp (continuous_const.mul continuous_outerCollar)).mul
    (continuous_outerRadial _)

/-- The straightened radial profile of the exterior is continuous. -/
theorem continuous_outerStraightRadial : Continuous outerStraightRadial := by
  unfold outerStraightRadial
  fun_prop

/-- The axial profile of the twist in the exterior is continuous. -/
theorem continuous_outerTwistAxial (σ : ℝ) : Continuous (outerTwistAxial σ) :=
  continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul
    (continuous_unitClamp.comp (continuous_const.mul continuous_outerRadius))))

/-- The radial profile of the twist in the exterior is continuous. -/
theorem continuous_outerTwistRadial : Continuous outerTwistRadial :=
  continuous_outerStraightRadial.sub (continuous_const.mul (Real.continuous_sinc.comp
    (continuous_const.mul
      (continuous_unitClamp.comp (continuous_const.mul continuous_outerRadius)))))

/-- The seam parameter is continuous. -/
theorem continuous_seamTime : Continuous seamTime :=
  continuous_unitClamp.comp (continuous_const.sub continuous_innerRadius)

/-- The first profile of the glued field is continuous. -/
theorem continuous_gluedAxial : Continuous gluedAxial :=
  (Real.continuous_sin.comp (continuous_const.mul continuous_seamTime)).sub continuous_coreCut

/-- The radial profile of the glued field is continuous. -/
theorem continuous_gluedRadial : Continuous gluedRadial :=
  (Real.continuous_cos.comp (continuous_const.mul continuous_seamTime)).neg.div
    (continuous_innerRadius.max continuous_const) fun _ =>
      (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'

/-- The third profile of the glued field is continuous. -/
theorem continuous_gluedAngular (σ : ℝ) : Continuous (gluedAngular σ) :=
  (continuous_const.mul continuous_farCut).neg

/-! ### Values and regularity -/

/-- For `r ≤ 3 / 2` the cut-off of the exterior is `0`. -/
theorem farCut_of_le {q : ℝ} (h : innerRadius q ≤ 3 / 2) : farCut q = 0 :=
  unitClamp_of_nonpos (by linarith)

/-- For `r ≥ 1 / 2` the cut-off of the core is `0`. -/
theorem coreCut_of_ge {q : ℝ} (h : 1 / 2 ≤ innerRadius q) : coreCut q = 0 :=
  unitClamp_of_nonpos (by linarith)

/-- At the circle `z₁ = 0` the cut-off of the exterior is `1`. -/
theorem farCut_one : farCut 1 = 1 := by
  have h := le_innerRadius (a := 2) (q := 1) (by norm_num) le_rfl (by norm_num)
  exact unitClamp_of_one_le (by linarith)

/-- At the circle `z₂ = 0` the cut-off of the core is `1`. -/
theorem coreCut_zero : coreCut 0 = 1 := by
  unfold coreCut
  rw [innerRadius_zero]
  exact unitClamp_of_one_le (by norm_num)

/-- Where the cosine of `π x` vanishes for `x` in `[0, 1]`, `x = 1 / 2`. -/
theorem eq_half_of_cos_pi_mul_eq_zero {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (h : Real.cos (Real.pi * x) = 0) : x = 1 / 2 := by
  rw [← Real.cos_pi_div_two] at h
  have hpi := Real.pi_pos
  have := Real.injOn_cos (⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩ : Real.pi * x ∈ Icc 0 Real.pi)
    ⟨by linarith, by linarith⟩ h
  field_simp at this
  linarith

/-- The sinc of `π x` is positive for `0 ≤ x < 1`. -/
theorem sinc_pi_mul_pos {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : 0 < Real.sinc (Real.pi * x) := by
  rcases h0.eq_or_lt with rfl | hx
  · simp
  · rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hx.ne')]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx)
      (by nlinarith [Real.pi_pos])) (mul_pos Real.pi_pos hx)

end Manifold3.UnknotCharge
