/-
Surgery on the Hopf link in Clifford position: the exchange of the two solid tori of the
3-sphere, cut off near a point of the Clifford torus.
-/
import Canon.Lemmas.Clasper.HopfTube
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant

/-!
# Surgery on the Hopf link in Clifford position

The unit sphere of `ℂ²` is the union of the two solid tori `|z₂| ≤ |z₁|` and `|z₁| ≤ |z₂|`, and
the complement of their core circles `z₂ = 0` and `z₁ = 0` has the coordinates
`(z₁/|z₁|, z₂/|z₂|, ρ)` with `ρ = |z₁|² - 1/2`.  The exchange
`(z₁, z₂) ↦ (|z₂| z₁/|z₁|, |z₁| conj z₂/|z₂|)` of the two solid tori keeps the first angle,
reverses the second one and changes the sign of `ρ`: it is an involution of the complement of
the two circles which carries the parallels of each solid torus to meridians of the other one,
and which preserves the orientation.  Seen in `ℝ × ℂ` through the stereographic projection
`Clasper.hopfProj` it is not the identity near infinity, that is near the pole `(1, 1)/√2`.  The
pole lies on the circle `z₂/|z₂| = 1`, `ρ = 0` of fixed points, around which the exchange is the
half turn of the coordinates `(y, ρ)`, `y = Im z₂/|z₂|`.  Rotating instead through the angle
`π (1 + χ(y² + ρ²))`, for a cut-off function `χ` which is `1` near `0`, gives a diffeomorphism
which is the identity near that circle and the exchange away from it, hence on the tubes.

## Main definitions

* `Clasper.hopfSwap`: the exchange of the two solid tori of the unit sphere of `ℂ²`.
* `Clasper.hopfTwist σ`: the exchange twisted near the circle of fixed points through the pole;
  for `σ = 1` and `σ = -1` these are two maps inverse to each other.
* `Clasper.hopfSurgeryMap σ`: the twisted exchange seen in `ℝ × ℂ`.

## Main results

* `Clasper.hopfProj_hopfLift`, `Clasper.hopfLift_hopfProj`: the stereographic projection and
  its inverse.
* `Clasper.hopfTube_eq_hopfProj`: the tubes in `ℝ × ℂ` are the projections of the tubes of the
  sphere.
* `Clasper.isPathConnected_compl_hopfCores`: the complement of the two core circles is path
  connected.
* `Clasper.exists_hopfSurgery`: there is a map of `ℝ × ℂ` which is the identity outside a ball,
  an orientation-preserving diffeomorphism of the complement of the two core circles, and
  exchanges the two angular coordinates of the tubes.
-/

open Set Topology
open scoped ContDiff

noncomputable section

namespace Clasper

/-! ### The stereographic projection and the tubes -/

/-- The real coordinates of the first component of `Clasper.hopfLift`. -/
theorem hopfLift_fst (x : ℝ × ℂ) :
    (hopfLift x).1 = ⟨(x.1 ^ 2 + ‖x.2‖ ^ 2 - 1 + 2 * x.2.re) /
        (Real.sqrt 2 * (x.1 ^ 2 + ‖x.2‖ ^ 2 + 1)),
      (2 * x.2.im - 2 * x.1) / (Real.sqrt 2 * (x.1 ^ 2 + ‖x.2‖ ^ 2 + 1))⟩ := by
  simp only [hopfLift]
  rw [Complex.div_ofReal]
  apply Complex.ext
  · simp [-Complex.ofReal_pow]
  · simp [-Complex.ofReal_pow]
    ring

/-- The real coordinates of the second component of `Clasper.hopfLift`. -/
theorem hopfLift_snd (x : ℝ × ℂ) :
    (hopfLift x).2 = ⟨(x.1 ^ 2 + ‖x.2‖ ^ 2 - 1 - 2 * x.2.re) /
        (Real.sqrt 2 * (x.1 ^ 2 + ‖x.2‖ ^ 2 + 1)),
      (-2 * x.2.im - 2 * x.1) / (Real.sqrt 2 * (x.1 ^ 2 + ‖x.2‖ ^ 2 + 1))⟩ := by
  simp only [hopfLift]
  rw [Complex.div_ofReal]
  apply Complex.ext
  · simp [-Complex.ofReal_pow]
  · simp [-Complex.ofReal_pow]
    ring

/-- The denominator of the stereographic projection at a point of the image of its inverse. -/
theorem sqrt_two_sub_re_add_hopfLift (x : ℝ × ℂ) :
    Real.sqrt 2 - ((hopfLift x).1 + (hopfLift x).2).re =
      2 * Real.sqrt 2 / (x.1 ^ 2 + ‖x.2‖ ^ 2 + 1) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2' : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs : (0 : ℝ) < x.1 ^ 2 + ‖x.2‖ ^ 2 + 1 := by positivity
  rw [hopfLift_fst, hopfLift_snd]
  simp only [Complex.add_re]
  field_simp
  linear_combination (x.1 ^ 2 + ‖x.2‖ ^ 2 - 1) * h2

/-- The inverse of the stereographic projection does not take the value `(1, 1)/√2`, the centre
of the projection. -/
theorem re_add_hopfLift_ne (x : ℝ × ℂ) :
    ((hopfLift x).1 + (hopfLift x).2).re ≠ Real.sqrt 2 := by
  have h2' : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs : (0 : ℝ) < x.1 ^ 2 + ‖x.2‖ ^ 2 + 1 := by positivity
  have hD := sqrt_two_sub_re_add_hopfLift x
  have hpos : 0 < 2 * Real.sqrt 2 / (x.1 ^ 2 + ‖x.2‖ ^ 2 + 1) := by positivity
  intro h
  rw [h, sub_self] at hD
  linarith

/-- The stereographic projection after its inverse is the identity. -/
theorem hopfProj_hopfLift (x : ℝ × ℂ) : hopfProj (hopfLift x) = x := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2' : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs : (0 : ℝ) < x.1 ^ 2 + ‖x.2‖ ^ 2 + 1 := by positivity
  rw [hopfProj, sqrt_two_sub_re_add_hopfLift]
  refine Prod.ext ?_ ?_
  · rw [hopfLift_fst, hopfLift_snd]
    simp only [Complex.add_im]
    field_simp
    linear_combination (-x.1) * h2
  · rw [hopfLift_fst, hopfLift_snd]
    apply Complex.ext
    · simp only [Complex.div_ofReal_re, Complex.sub_re]
      field_simp
      linear_combination (-2 * x.2.re) * h2
    · simp only [Complex.div_ofReal_im, Complex.sub_im]
      field_simp
      linear_combination (-x.2.im) * h2

/-- The inverse after the stereographic projection is the identity on the unit sphere without the
centre `(1, 1)/√2` of the projection. -/
theorem hopfLift_hopfProj {z : ℂ × ℂ} (hz : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 1)
    (h : (z.1 + z.2).re ≠ Real.sqrt 2) : hopfLift (hopfProj z) = z := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2' : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  obtain ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ := z
  have hsph : x₁ ^ 2 + y₁ ^ 2 + x₂ ^ 2 + y₂ ^ 2 = 1 := by
    rw [← hz, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    ring
  have hD : Real.sqrt 2 - (x₁ + x₂) ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have hx1 : (hopfProj (⟨x₁, y₁⟩, ⟨x₂, y₂⟩)).1 = -(y₁ + y₂) / (Real.sqrt 2 - (x₁ + x₂)) := rfl
  have hx2re : (hopfProj (⟨x₁, y₁⟩, ⟨x₂, y₂⟩)).2.re = (x₁ - x₂) / (Real.sqrt 2 - (x₁ + x₂)) := by
    show (((⟨x₁, y₁⟩ : ℂ) - ⟨x₂, y₂⟩) / ((Real.sqrt 2 - (x₁ + x₂) : ℝ) : ℂ)).re = _
    rw [Complex.div_ofReal_re]
    rfl
  have hx2im : (hopfProj (⟨x₁, y₁⟩, ⟨x₂, y₂⟩)).2.im = (y₁ - y₂) / (Real.sqrt 2 - (x₁ + x₂)) := by
    show (((⟨x₁, y₁⟩ : ℂ) - ⟨x₂, y₂⟩) / ((Real.sqrt 2 - (x₁ + x₂) : ℝ) : ℂ)).im = _
    rw [Complex.div_ofReal_im]
    rfl
  have hnorm : ‖(hopfProj (⟨x₁, y₁⟩, ⟨x₂, y₂⟩)).2‖ ^ 2 =
      ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) / (Real.sqrt 2 - (x₁ + x₂)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hx2re, hx2im]
    field_simp
  have hs1 : (hopfProj (⟨x₁, y₁⟩, ⟨x₂, y₂⟩)).1 ^ 2 + ‖(hopfProj (⟨x₁, y₁⟩, ⟨x₂, y₂⟩)).2‖ ^ 2 + 1 =
      2 * Real.sqrt 2 / (Real.sqrt 2 - (x₁ + x₂)) := by
    rw [hx1, hnorm]
    field_simp
    linear_combination 2 * hsph - (1 : ℝ) * h2
  have hs2 : (hopfProj (⟨x₁, y₁⟩, ⟨x₂, y₂⟩)).1 ^ 2 + ‖(hopfProj (⟨x₁, y₁⟩, ⟨x₂, y₂⟩)).2‖ ^ 2 - 1 =
      2 * (x₁ + x₂) / (Real.sqrt 2 - (x₁ + x₂)) := by
    rw [hx1, hnorm]
    field_simp
    linear_combination 2 * hsph - (1 : ℝ) * h2
  refine Prod.ext ?_ ?_
  · rw [hopfLift_fst, hs1, hs2, hx1, hx2re, hx2im]
    apply Complex.ext
    · simp only
      field_simp
      linear_combination (-x₁) * h2
    · simp only
      field_simp
      linear_combination (-y₁) * h2
  · rw [hopfLift_snd, hs1, hs2, hx1, hx2re, hx2im]
    apply Complex.ext
    · simp only
      field_simp
      linear_combination (-x₂) * h2
    · simp only
      field_simp
      linear_combination (-y₂) * h2

/-- The tubes in `ℝ × ℂ` are the stereographic images of the tubes in the sphere. -/
theorem hopfTube_eq_hopfProj (c : ℝ) (b : Bool) (x : ℝ × ℂ) :
    hopfTube c b x = hopfProj (cliffordTube c b x) := by
  have hn : 0 < Real.sqrt (1 + c ^ 2 * ‖x.2‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hn2 : Real.sqrt (2 * (1 + c ^ 2 * ‖x.2‖ ^ 2)) =
      Real.sqrt 2 * Real.sqrt (1 + c ^ 2 * ‖x.2‖ ^ 2) := Real.sqrt_mul (by norm_num) _
  set n := Real.sqrt (1 + c ^ 2 * ‖x.2‖ ^ 2) with hn_def
  -- the sum and the difference of the two coordinates of the point of the sphere
  have hsum : Complex.exp (x.1 * Complex.I) / (n : ℂ) + c * x.2 / (n : ℂ) =
      (Complex.exp (x.1 * Complex.I) + c * x.2) / (n : ℂ) := (add_div _ _ _).symm
  have hre : ((Complex.exp (x.1 * Complex.I) + c * x.2) / (n : ℂ)).re =
      (Real.cos x.1 + c * x.2.re) / n := by
    rw [Complex.div_ofReal_re, Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.re_ofReal_mul]
  have him : ((Complex.exp (x.1 * Complex.I) + c * x.2) / (n : ℂ)).im =
      (Real.sin x.1 + c * x.2.im) / n := by
    rw [Complex.div_ofReal_im, Complex.add_im, Complex.exp_ofReal_mul_I_im, Complex.im_ofReal_mul]
  have hden : Real.sqrt 2 - (Real.cos x.1 + c * x.2.re) / n =
      (Real.sqrt 2 * n - Real.cos x.1 - c * x.2.re) / n := by
    field_simp
    ring
  have key1 : -((Real.sin x.1 + c * x.2.im) / n) / (Real.sqrt 2 - (Real.cos x.1 + c * x.2.re) / n) =
      -(Real.sin x.1 + c * x.2.im) / (Real.sqrt 2 * n - Real.cos x.1 - c * x.2.re) := by
    rw [hden, ← neg_div, div_div_div_cancel_right₀ hn.ne']
  have hnC : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn.ne'
  have key2 : ∀ w : ℂ, w / (n : ℂ) / ((Real.sqrt 2 - (Real.cos x.1 + c * x.2.re) / n : ℝ) : ℂ) =
      w / ((Real.sqrt 2 * n - Real.cos x.1 - c * x.2.re : ℝ) : ℂ) := by
    intro w
    rw [hden, Complex.ofReal_div, div_div_div_cancel_right₀ hnC]
  cases b
  · simp only [hopfTube, cliffordTube, hopfProj, Bool.false_eq_true, if_false, one_mul, ← hn_def,
      hn2]
    rw [hsum, hre, him, key1]
    refine Prod.ext rfl ?_
    simp only
    rw [← sub_div, key2]
  · simp only [hopfTube, cliffordTube, hopfProj, if_true, ← hn_def, hn2]
    rw [add_comm (c * x.2 / (n : ℂ)), hsum, hre, him, key1]
    refine Prod.ext rfl ?_
    simp only
    rw [← sub_div, key2, neg_one_mul, ← neg_div, neg_sub]

/-- The only point of the unit sphere of `ℂ²` at which the real part of the sum of the two
coordinates is `√2` is the centre `(1, 1)/√2` of the stereographic projection. -/
theorem eq_pole_of_re_add_eq {z : ℂ × ℂ} (hz : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 1)
    (h : (z.1 + z.2).re = Real.sqrt 2) :
    z = (((Real.sqrt 2 / 2 : ℝ) : ℂ), ((Real.sqrt 2 / 2 : ℝ) : ℂ)) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ := z
  have hsph : x₁ ^ 2 + y₁ ^ 2 + x₂ ^ 2 + y₂ ^ 2 = 1 := by
    rw [← hz, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    ring
  have hsum : x₁ + x₂ = Real.sqrt 2 := h
  have h0 : (x₁ - Real.sqrt 2 / 2) ^ 2 + (x₂ - Real.sqrt 2 / 2) ^ 2 + y₁ ^ 2 + y₂ ^ 2 = 0 := by
    have : x₂ = Real.sqrt 2 - x₁ := by linarith
    subst this
    linear_combination hsph - (1 / 2 : ℝ) * h2
  have e1 : x₁ - Real.sqrt 2 / 2 = 0 := by
    nlinarith [sq_nonneg (x₁ - Real.sqrt 2 / 2), sq_nonneg (x₂ - Real.sqrt 2 / 2), sq_nonneg y₁,
      sq_nonneg y₂]
  have e2 : x₂ - Real.sqrt 2 / 2 = 0 := by
    nlinarith [sq_nonneg (x₁ - Real.sqrt 2 / 2), sq_nonneg (x₂ - Real.sqrt 2 / 2), sq_nonneg y₁,
      sq_nonneg y₂]
  have e3 : y₁ = 0 := by
    nlinarith [sq_nonneg (x₁ - Real.sqrt 2 / 2), sq_nonneg (x₂ - Real.sqrt 2 / 2), sq_nonneg y₁,
      sq_nonneg y₂]
  have e4 : y₂ = 0 := by
    nlinarith [sq_nonneg (x₁ - Real.sqrt 2 / 2), sq_nonneg (x₂ - Real.sqrt 2 / 2), sq_nonneg y₁,
      sq_nonneg y₂]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
  · simpa using sub_eq_zero.1 e1
  · simpa using e3
  · simpa using sub_eq_zero.1 e2
  · simpa using e4

/-- The tube `b = true` is the tube `b = false` with the two coordinates exchanged. -/
theorem cliffordTube_true (c : ℝ) (x : ℝ × ℂ) :
    cliffordTube c true x = ((cliffordTube c false x).2, (cliffordTube c false x).1) := by
  simp [cliffordTube]

/-- The norm of the first coordinate of a point of the tube around `z₂ = 0`. -/
theorem norm_cliffordTube_fst (c : ℝ) (x : ℝ × ℂ) :
    ‖(cliffordTube c false x).1‖ = 1 / Real.sqrt (1 + c ^ 2 * ‖x.2‖ ^ 2) := by
  simp only [cliffordTube, Bool.false_eq_true, if_false]
  rw [norm_div, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg
    (Real.sqrt_nonneg _)]

/-- The norm of the second coordinate of a point of the tube around `z₂ = 0`. -/
theorem norm_cliffordTube_snd {c : ℝ} (hc : 0 ≤ c) (x : ℝ × ℂ) :
    ‖(cliffordTube c false x).2‖ = c * ‖x.2‖ / Real.sqrt (1 + c ^ 2 * ‖x.2‖ ^ 2) := by
  simp only [cliffordTube, Bool.false_eq_true, if_false]
  rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg
    (Real.sqrt_nonneg _), Real.norm_of_nonneg hc]

/-- The tubes lie on the unit sphere of `ℂ²`. -/
theorem norm_sq_cliffordTube {c : ℝ} (hc : 0 ≤ c) (b : Bool) (x : ℝ × ℂ) :
    ‖(cliffordTube c b x).1‖ ^ 2 + ‖(cliffordTube c b x).2‖ ^ 2 = 1 := by
  have hpos : (0 : ℝ) < 1 + c ^ 2 * ‖x.2‖ ^ 2 := by positivity
  have key : ‖(cliffordTube c false x).1‖ ^ 2 + ‖(cliffordTube c false x).2‖ ^ 2 = 1 := by
    rw [norm_cliffordTube_fst, norm_cliffordTube_snd hc, div_pow, div_pow, Real.sq_sqrt hpos.le]
    field_simp
  cases b
  · exact key
  · rw [cliffordTube_true, add_comm]
    exact key

/-- The points of the tubes of radius less than `1` are not the centre of the stereographic
projection. -/
theorem re_add_cliffordTube_ne {c : ℝ} (hc : 0 ≤ c) (b : Bool) {x : ℝ × ℂ}
    (hx : c * ‖x.2‖ < 1) :
    ((cliffordTube c b x).1 + (cliffordTube c b x).2).re ≠ Real.sqrt 2 := by
  intro h
  have hpole := eq_pole_of_re_add_eq (norm_sq_cliffordTube hc b x) h
  have hn : 0 < Real.sqrt (1 + c ^ 2 * ‖x.2‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have heq : ‖(cliffordTube c false x).1‖ = ‖(cliffordTube c false x).2‖ := by
    cases b
    · rw [hpole]
    · rw [cliffordTube_true] at hpole
      rw [(Prod.mk.inj hpole).1, (Prod.mk.inj hpole).2]
  rw [norm_cliffordTube_fst, norm_cliffordTube_snd hc, div_left_inj' hn.ne'] at heq
  linarith

/-! ### The twisted exchange of the two solid tori -/

/-- A smooth cut-off function: it is `1` on `q ≤ 1/100` and `0` on `1/25 ≤ q`. -/
def hopfCut (q : ℝ) : ℝ := 1 - Real.smoothTransition ((q - 1 / 100) / (3 / 100))

/-- The cut-off function is `1` on `q ≤ 1/100`. -/
theorem hopfCut_of_le {q : ℝ} (h : q ≤ 1 / 100) : hopfCut q = 1 := by
  rw [hopfCut, Real.smoothTransition.zero_of_nonpos, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)

/-- The cut-off function is `0` on `1/25 ≤ q`. -/
theorem hopfCut_of_ge {q : ℝ} (h : 1 / 25 ≤ q) : hopfCut q = 0 := by
  rw [hopfCut, Real.smoothTransition.one_of_one_le, sub_self]
  rw [le_div_iff₀ (by norm_num)]
  linarith

/-- The coordinate `y = Im z₂ / |z₂|` on the part `z₂ ≠ 0` of `ℂ²`. -/
def hopfY (z : ℂ × ℂ) : ℝ := z.2.im / ‖z.2‖

/-- The coordinate `ρ = |z₁|² - 1/2` on `ℂ²`. -/
def hopfRho (z : ℂ × ℂ) : ℝ := ‖z.1‖ ^ 2 - 1 / 2

/-- The point `(√(1/2 + ρ) u, √(1/2 - ρ) (√(1 - y²) + i y))` of the unit sphere of `ℂ²`: the
point with `z₁/|z₁| = u`, `Re z₂ > 0` and the coordinates `ρ` and `y`. -/
def hopfPoint (u : ℂ) (ρ y : ℝ) : ℂ × ℂ :=
  ((Real.sqrt (1 / 2 + ρ) : ℂ) * u,
    (Real.sqrt (1 / 2 - ρ) : ℂ) * ((Real.sqrt (1 - y ^ 2) : ℂ) + y * Complex.I))

/-- The exchange `(z₁, z₂) ↦ (|z₂| z₁/|z₁|, |z₁| conj z₂/|z₂|)` of the two solid tori
`|z₂| ≤ |z₁|` and `|z₁| ≤ |z₂|` of the unit sphere: in the coordinates `(y, ρ)` it is the half
turn. -/
def hopfSwap (z : ℂ × ℂ) : ℂ × ℂ :=
  ((‖z.2‖ : ℂ) * (z.1 / ‖z.1‖), (‖z.1‖ : ℂ) * ((starRingEnd ℂ) z.2 / ‖z.2‖))

/-- The angle `σ π (1 + χ (y² + ρ²))` of the rotation of the coordinates `(y, ρ)`. -/
def hopfTwistAngle (σ : ℝ) (z : ℂ × ℂ) : ℝ :=
  σ * (Real.pi * (1 + hopfCut (hopfY z ^ 2 + hopfRho z ^ 2)))

/-- The rotation of the coordinates `(y, ρ)` through the angle `Clasper.hopfTwistAngle`, on the part
`Re z₂ > 0` of the unit sphere. -/
def hopfNear (σ : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  hopfPoint (z.1 / ‖z.1‖)
    (Real.sin (hopfTwistAngle σ z) * hopfY z + Real.cos (hopfTwistAngle σ z) * hopfRho z)
    (Real.cos (hopfTwistAngle σ z) * hopfY z - Real.sin (hopfTwistAngle σ z) * hopfRho z)

/-- The exchange of the two solid tori, twisted near the circle `y = ρ = 0`, `Re z₂ > 0` of its
fixed points so that it becomes the identity near that circle: for `σ = 1` and `σ = -1` these
are two maps of the unit sphere without the circles `z₁ = 0` and `z₂ = 0`, inverse to each
other. -/
def hopfTwist (σ : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  if 0 < z.2.re ∧ hopfY z ^ 2 + hopfRho z ^ 2 < 9 / 100 then hopfNear σ z else hopfSwap z

/-! ### The coordinates of `Clasper.hopfPoint` -/

/-- The norm of `√(1 - y²) + i y` is `1`. -/
theorem norm_sqrt_add_mul_I {y : ℝ} (hy : y ^ 2 < 1) :
    ‖(Real.sqrt (1 - y ^ 2) : ℂ) + y * Complex.I‖ = 1 := by
  rw [Complex.norm_add_mul_I, Real.sq_sqrt (by linarith)]
  simp

/-- The norm of the first coordinate of `Clasper.hopfPoint`. -/
theorem norm_hopfPoint_fst {u : ℂ} (hu : ‖u‖ = 1) (ρ y : ℝ) :
    ‖(hopfPoint u ρ y).1‖ = Real.sqrt (1 / 2 + ρ) := by
  rw [hopfPoint, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- The norm of the second coordinate of `Clasper.hopfPoint`. -/
theorem norm_hopfPoint_snd (u : ℂ) (ρ : ℝ) {y : ℝ} (hy : y ^ 2 < 1) :
    ‖(hopfPoint u ρ y).2‖ = Real.sqrt (1 / 2 - ρ) := by
  rw [hopfPoint, norm_mul, norm_sqrt_add_mul_I hy, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- `Clasper.hopfPoint` lies on the unit sphere. -/
theorem norm_sq_hopfPoint {u : ℂ} (hu : ‖u‖ = 1) {ρ y : ℝ} (hρ : ρ ^ 2 < 1 / 4) (hy : y ^ 2 < 1) :
    ‖(hopfPoint u ρ y).1‖ ^ 2 + ‖(hopfPoint u ρ y).2‖ ^ 2 = 1 := by
  have h1 : -(1 / 2) < ρ := by nlinarith
  have h2 : ρ < 1 / 2 := by nlinarith
  rw [norm_hopfPoint_fst hu, norm_hopfPoint_snd u ρ hy, Real.sq_sqrt (by linarith),
    Real.sq_sqrt (by linarith)]
  ring

/-- The first coordinate of `Clasper.hopfPoint` is not zero. -/
theorem hopfPoint_fst_ne_zero {u : ℂ} (hu : ‖u‖ = 1) {ρ : ℝ} (hρ : ρ ^ 2 < 1 / 4) (y : ℝ) :
    (hopfPoint u ρ y).1 ≠ 0 := by
  have h1 : -(1 / 2) < ρ := by nlinarith
  rw [← norm_pos_iff, norm_hopfPoint_fst hu]
  exact Real.sqrt_pos.2 (by linarith)

/-- The second coordinate of `Clasper.hopfPoint` is not zero. -/
theorem hopfPoint_snd_ne_zero (u : ℂ) {ρ y : ℝ} (hρ : ρ ^ 2 < 1 / 4) (hy : y ^ 2 < 1) :
    (hopfPoint u ρ y).2 ≠ 0 := by
  have h2 : ρ < 1 / 2 := by nlinarith
  rw [← norm_pos_iff, norm_hopfPoint_snd u ρ hy]
  exact Real.sqrt_pos.2 (by linarith)

/-- The angular coordinate of the first coordinate of `Clasper.hopfPoint`. -/
theorem hopfPoint_fst_div_norm {u : ℂ} (hu : ‖u‖ = 1) {ρ : ℝ} (hρ : ρ ^ 2 < 1 / 4) (y : ℝ) :
    (hopfPoint u ρ y).1 / ‖(hopfPoint u ρ y).1‖ = u := by
  have h1 : -(1 / 2) < ρ := by nlinarith
  have h0 : (Real.sqrt (1 / 2 + ρ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by linarith)).ne'
  rw [norm_hopfPoint_fst hu, hopfPoint]
  exact mul_div_cancel_left₀ u h0

/-- The coordinate `ρ` of `Clasper.hopfPoint`. -/
theorem hopfRho_hopfPoint {u : ℂ} (hu : ‖u‖ = 1) {ρ : ℝ} (hρ : ρ ^ 2 < 1 / 4) (y : ℝ) :
    hopfRho (hopfPoint u ρ y) = ρ := by
  have h1 : -(1 / 2) < ρ := by nlinarith
  rw [hopfRho, norm_hopfPoint_fst hu, Real.sq_sqrt (by linarith)]
  ring

/-- The real part of the second coordinate of `Clasper.hopfPoint`. -/
theorem hopfPoint_snd_re (u : ℂ) (ρ y : ℝ) :
    (hopfPoint u ρ y).2.re = Real.sqrt (1 / 2 - ρ) * Real.sqrt (1 - y ^ 2) := by
  simp [hopfPoint]

/-- The imaginary part of the second coordinate of `Clasper.hopfPoint`. -/
theorem hopfPoint_snd_im (u : ℂ) (ρ y : ℝ) :
    (hopfPoint u ρ y).2.im = Real.sqrt (1 / 2 - ρ) * y := by
  simp [hopfPoint]

/-- The real part of the second coordinate of `Clasper.hopfPoint` is positive. -/
theorem hopfPoint_snd_re_pos (u : ℂ) {ρ y : ℝ} (hρ : ρ ^ 2 < 1 / 4) (hy : y ^ 2 < 1) :
    0 < (hopfPoint u ρ y).2.re := by
  have h2 : ρ < 1 / 2 := by nlinarith
  rw [hopfPoint_snd_re]
  exact mul_pos (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_pos.2 (by linarith))

/-- The coordinate `y` of `Clasper.hopfPoint`. -/
theorem hopfY_hopfPoint (u : ℂ) {ρ y : ℝ} (hρ : ρ ^ 2 < 1 / 4) (hy : y ^ 2 < 1) :
    hopfY (hopfPoint u ρ y) = y := by
  have h2 : ρ < 1 / 2 := by nlinarith
  rw [hopfY, norm_hopfPoint_snd u ρ hy, hopfPoint_snd_im,
    mul_div_cancel_left₀ _ (Real.sqrt_pos.2 (by linarith)).ne']

/-! ### The coordinates of a point of the sphere -/

/-- On `ℂ²`, `√(1/2 + ρ) = |z₁|`. -/
theorem sqrt_half_add_hopfRho (z : ℂ × ℂ) : Real.sqrt (1 / 2 + hopfRho z) = ‖z.1‖ := by
  rw [hopfRho, add_sub_cancel, Real.sqrt_sq (norm_nonneg _)]

/-- On the unit sphere of `ℂ²`, `√(1/2 - ρ) = |z₂|`. -/
theorem sqrt_half_sub_hopfRho {z : ℂ × ℂ} (hz : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 1) :
    Real.sqrt (1 / 2 - hopfRho z) = ‖z.2‖ := by
  have : 1 / 2 - hopfRho z = ‖z.2‖ ^ 2 := by
    rw [hopfRho]
    linarith
  rw [this, Real.sqrt_sq (norm_nonneg _)]

/-- Where `z₂ ≠ 0`, `1 - y² = (Re z₂ / |z₂|)²`. -/
theorem one_sub_hopfY_sq {z : ℂ × ℂ} (hz2 : z.2 ≠ 0) :
    1 - hopfY z ^ 2 = (z.2.re / ‖z.2‖) ^ 2 := by
  have hn : ‖z.2‖ ≠ 0 := norm_ne_zero_iff.2 hz2
  have h := Complex.sq_norm z.2
  rw [Complex.normSq_apply] at h
  rw [hopfY]
  field_simp
  linarith

/-- Where `Re z₂ > 0`, the direction `z₂/|z₂|` is `√(1 - y²) + i y`. -/
theorem sqrt_add_hopfY_mul_I {z : ℂ × ℂ} (hre : 0 < z.2.re) :
    (Real.sqrt (1 - hopfY z ^ 2) : ℂ) + hopfY z * Complex.I = z.2 / ‖z.2‖ := by
  have hz2 : z.2 ≠ 0 := fun h => by simp [h] at hre
  have hn : 0 < ‖z.2‖ := norm_pos_iff.2 hz2
  rw [one_sub_hopfY_sq hz2, Real.sqrt_sq (div_pos hre hn).le, hopfY, Complex.div_ofReal]
  apply Complex.ext <;> simp

/-- A point of the unit sphere with `z₁ ≠ 0` and `Re z₂ > 0` is the point `Clasper.hopfPoint` of
its coordinates. -/
theorem hopfPoint_eq_self {z : ℂ × ℂ} (hz : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 1) (hz1 : z.1 ≠ 0)
    (hre : 0 < z.2.re) : hopfPoint (z.1 / ‖z.1‖) (hopfRho z) (hopfY z) = z := by
  have hz2 : z.2 ≠ 0 := fun h => by simp [h] at hre
  have hn1 : (‖z.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz1)
  have hn2 : (‖z.2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz2)
  rw [hopfPoint, sqrt_half_add_hopfRho, sqrt_half_sub_hopfRho hz, sqrt_add_hopfY_mul_I hre]
  refine Prod.ext ?_ ?_
  · simp only
    field_simp
  · simp only
    field_simp

/-- The square of the coordinate `y` is `1` where `Re z₂ = 0` and `z₂ ≠ 0`. -/
theorem hopfY_sq_eq_one {z : ℂ × ℂ} (hz2 : z.2 ≠ 0) (hre : z.2.re = 0) : hopfY z ^ 2 = 1 := by
  have h := one_sub_hopfY_sq hz2
  rw [hre, zero_div] at h
  linarith

/-! ### The exchange and the twisted exchange on the sphere -/

/-- The unit sphere of `ℂ²` without the two great circles `z₁ = 0` and `z₂ = 0`. -/
def hopfDomain : Set (ℂ × ℂ) := {z | ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 1 ∧ z.1 ≠ 0 ∧ z.2 ≠ 0}

/-- The norm of the first coordinate of the exchange. -/
theorem norm_hopfSwap_fst {z : ℂ × ℂ} (hz1 : z.1 ≠ 0) : ‖(hopfSwap z).1‖ = ‖z.2‖ := by
  have hn : ‖z.1‖ ≠ 0 := norm_ne_zero_iff.2 hz1
  simp [hopfSwap, div_self hn]

/-- The norm of the second coordinate of the exchange. -/
theorem norm_hopfSwap_snd {z : ℂ × ℂ} (hz2 : z.2 ≠ 0) : ‖(hopfSwap z).2‖ = ‖z.1‖ := by
  have hn : ‖z.2‖ ≠ 0 := norm_ne_zero_iff.2 hz2
  simp [hopfSwap, div_self hn]

/-- The real part of the second coordinate of the exchange. -/
theorem hopfSwap_snd_re (z : ℂ × ℂ) : (hopfSwap z).2.re = ‖z.1‖ * (z.2.re / ‖z.2‖) := by
  simp [hopfSwap]

/-- The imaginary part of the second coordinate of the exchange. -/
theorem hopfSwap_snd_im (z : ℂ × ℂ) : (hopfSwap z).2.im = -(‖z.1‖ * (z.2.im / ‖z.2‖)) := by
  simp [hopfSwap, neg_div]

/-- The exchange maps the sphere without the two circles into itself. -/
theorem hopfSwap_mem {z : ℂ × ℂ} (hz : z ∈ hopfDomain) : hopfSwap z ∈ hopfDomain := by
  obtain ⟨hs, hz1, hz2⟩ := hz
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_hopfSwap_fst hz1, norm_hopfSwap_snd hz2, add_comm]
    exact hs
  · rw [← norm_pos_iff, norm_hopfSwap_fst hz1]
    exact norm_pos_iff.2 hz2
  · rw [← norm_pos_iff, norm_hopfSwap_snd hz2]
    exact norm_pos_iff.2 hz1

/-- The exchange changes the sign of the coordinate `ρ`. -/
theorem hopfRho_hopfSwap {z : ℂ × ℂ} (hz : z ∈ hopfDomain) : hopfRho (hopfSwap z) = -hopfRho z := by
  rw [hopfRho, hopfRho, norm_hopfSwap_fst hz.2.1]
  linarith [hz.1]

/-- The exchange changes the sign of the coordinate `y`. -/
theorem hopfY_hopfSwap {z : ℂ × ℂ} (hz : z ∈ hopfDomain) : hopfY (hopfSwap z) = -hopfY z := by
  have hn : ‖z.1‖ ≠ 0 := norm_ne_zero_iff.2 hz.2.1
  rw [hopfY, hopfY, norm_hopfSwap_snd hz.2.2, hopfSwap_snd_im]
  field_simp

/-- The exchange keeps the sign of the real part of the second coordinate. -/
theorem hopfSwap_snd_re_pos_iff {z : ℂ × ℂ} (hz : z ∈ hopfDomain) :
    0 < (hopfSwap z).2.re ↔ 0 < z.2.re := by
  have hn1 : 0 < ‖z.1‖ := norm_pos_iff.2 hz.2.1
  have hn2 : 0 < ‖z.2‖ := norm_pos_iff.2 hz.2.2
  rw [hopfSwap_snd_re, mul_pos_iff_of_pos_left hn1, div_pos_iff_of_pos_right hn2]

/-- The exchange is an involution of the sphere without the two circles. -/
theorem hopfSwap_hopfSwap {z : ℂ × ℂ} (hz : z ∈ hopfDomain) : hopfSwap (hopfSwap z) = z := by
  have hn1 : (‖z.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz.2.1)
  have hn2 : (‖z.2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz.2.2)
  refine Prod.ext ?_ ?_
  · show ((‖(hopfSwap z).2‖ : ℝ) : ℂ) * ((hopfSwap z).1 / ((‖(hopfSwap z).1‖ : ℝ) : ℂ)) = z.1
    rw [norm_hopfSwap_fst hz.2.1, norm_hopfSwap_snd hz.2.2]
    simp only [hopfSwap]
    field_simp
  · show ((‖(hopfSwap z).1‖ : ℝ) : ℂ) *
      ((starRingEnd ℂ) (hopfSwap z).2 / ((‖(hopfSwap z).2‖ : ℝ) : ℂ)) = z.2
    rw [norm_hopfSwap_fst hz.2.1, norm_hopfSwap_snd hz.2.2]
    simp only [hopfSwap, map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_conj]
    field_simp

/-- A rotation of the plane preserves the sum of the squares of the coordinates. -/
theorem rot_sq_add_sq (α y ρ : ℝ) :
    (Real.cos α * y - Real.sin α * ρ) ^ 2 + (Real.sin α * y + Real.cos α * ρ) ^ 2 =
      y ^ 2 + ρ ^ 2 := by
  linear_combination (y ^ 2 + ρ ^ 2) * Real.sin_sq_add_cos_sq α

/-- The rotated coordinates of a point with `y² + ρ² < 9/100` satisfy `y² < 1` and `ρ² < 1/4`. -/
theorem rot_sq_lt (α : ℝ) {y ρ : ℝ} (hq : y ^ 2 + ρ ^ 2 < 9 / 100) :
    (Real.cos α * y - Real.sin α * ρ) ^ 2 < 1 ∧ (Real.sin α * y + Real.cos α * ρ) ^ 2 < 1 / 4 := by
  have hrot := rot_sq_add_sq α y ρ
  constructor
  · nlinarith [sq_nonneg (Real.sin α * y + Real.cos α * ρ)]
  · nlinarith [sq_nonneg (Real.cos α * y - Real.sin α * ρ)]

/-- The rotated point `Clasper.hopfNear σ z` lies on the sphere without the two circles, on the
side `Re z₂ > 0`, it has the same angular coordinate `z₁/|z₁|`, and its coordinates `(y, ρ)` are
the rotated ones. -/
theorem hopfNear_spec (σ : ℝ) {z : ℂ × ℂ} (hz1 : z.1 ≠ 0)
    (hq : hopfY z ^ 2 + hopfRho z ^ 2 < 9 / 100) :
    hopfNear σ z ∈ hopfDomain ∧ 0 < (hopfNear σ z).2.re ∧
      (hopfNear σ z).1 / ‖(hopfNear σ z).1‖ = z.1 / ‖z.1‖ ∧
      hopfY (hopfNear σ z) =
        Real.cos (hopfTwistAngle σ z) * hopfY z - Real.sin (hopfTwistAngle σ z) * hopfRho z ∧
      hopfRho (hopfNear σ z) =
        Real.sin (hopfTwistAngle σ z) * hopfY z + Real.cos (hopfTwistAngle σ z) * hopfRho z := by
  have hu : ‖z.1 / (‖z.1‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz1)]
  obtain ⟨hy, hρ⟩ := rot_sq_lt (hopfTwistAngle σ z) hq
  exact ⟨⟨norm_sq_hopfPoint hu hρ hy, hopfPoint_fst_ne_zero hu hρ _,
    hopfPoint_snd_ne_zero _ hρ hy⟩, hopfPoint_snd_re_pos _ hρ hy,
    hopfPoint_fst_div_norm hu hρ _, hopfY_hopfPoint _ hρ hy, hopfRho_hopfPoint hu hρ _⟩

/-- The twisted exchange maps the sphere without the two circles into itself. -/
theorem hopfTwist_mem (σ : ℝ) {z : ℂ × ℂ} (hz : z ∈ hopfDomain) : hopfTwist σ z ∈ hopfDomain := by
  rw [hopfTwist]
  split_ifs with h
  · exact (hopfNear_spec σ hz.2.1 h.2).1
  · exact hopfSwap_mem hz

/-- The twisted exchanges for `σ` and `-σ` are inverse to each other on the sphere without the
two circles. -/
theorem hopfTwist_neg_hopfTwist (σ : ℝ) {z : ℂ × ℂ} (hz : z ∈ hopfDomain) :
    hopfTwist (-σ) (hopfTwist σ z) = z := by
  by_cases h : 0 < z.2.re ∧ hopfY z ^ 2 + hopfRho z ^ 2 < 9 / 100
  · obtain ⟨-, hre', hdir, hY, hR⟩ := hopfNear_spec σ hz.2.1 h.2
    have hq' : hopfY (hopfNear σ z) ^ 2 + hopfRho (hopfNear σ z) ^ 2 =
        hopfY z ^ 2 + hopfRho z ^ 2 := by
      rw [hY, hR]
      exact rot_sq_add_sq _ _ _
    have hang : hopfTwistAngle (-σ) (hopfNear σ z) = -hopfTwistAngle σ z := by
      rw [hopfTwistAngle, hopfTwistAngle, hq']
      ring
    have hc' : 0 < (hopfNear σ z).2.re ∧
        hopfY (hopfNear σ z) ^ 2 + hopfRho (hopfNear σ z) ^ 2 < 9 / 100 :=
      ⟨hre', by rw [hq']; exact h.2⟩
    rw [show hopfTwist σ z = hopfNear σ z from if_pos h,
      show hopfTwist (-σ) (hopfNear σ z) = hopfNear (-σ) (hopfNear σ z) from if_pos hc']
    rw [hopfNear, hang, hdir, hY, hR, Real.sin_neg, Real.cos_neg]
    have e1 : -Real.sin (hopfTwistAngle σ z) *
          (Real.cos (hopfTwistAngle σ z) * hopfY z - Real.sin (hopfTwistAngle σ z) * hopfRho z) +
        Real.cos (hopfTwistAngle σ z) *
          (Real.sin (hopfTwistAngle σ z) * hopfY z + Real.cos (hopfTwistAngle σ z) * hopfRho z) =
        hopfRho z := by
      linear_combination hopfRho z * Real.sin_sq_add_cos_sq (hopfTwistAngle σ z)
    have e2 : Real.cos (hopfTwistAngle σ z) *
          (Real.cos (hopfTwistAngle σ z) * hopfY z - Real.sin (hopfTwistAngle σ z) * hopfRho z) -
        -Real.sin (hopfTwistAngle σ z) *
          (Real.sin (hopfTwistAngle σ z) * hopfY z + Real.cos (hopfTwistAngle σ z) * hopfRho z) =
        hopfY z := by
      linear_combination hopfY z * Real.sin_sq_add_cos_sq (hopfTwistAngle σ z)
    rw [e1, e2]
    exact hopfPoint_eq_self hz.1 hz.2.1 h.1
  · have h' : ¬ (0 < (hopfSwap z).2.re ∧
        hopfY (hopfSwap z) ^ 2 + hopfRho (hopfSwap z) ^ 2 < 9 / 100) := by
      rw [hopfSwap_snd_re_pos_iff hz, hopfY_hopfSwap hz, hopfRho_hopfSwap hz, neg_sq, neg_sq]
      exact h
    rw [show hopfTwist σ z = hopfSwap z from if_neg h,
      show hopfTwist (-σ) (hopfSwap z) = hopfSwap (hopfSwap z) from if_neg h']
    exact hopfSwap_hopfSwap hz

/-- Near the circle `y = ρ = 0`, `Re z₂ > 0`, where the cut-off function is `1`, the twisted
exchange is the identity. -/
theorem hopfTwist_eq_self {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {z : ℂ × ℂ} (hz : z ∈ hopfDomain)
    (hre : 0 < z.2.re) (hq : hopfY z ^ 2 + hopfRho z ^ 2 ≤ 1 / 100) : hopfTwist σ z = z := by
  have hang : Real.sin (hopfTwistAngle σ z) = 0 ∧ Real.cos (hopfTwistAngle σ z) = 1 := by
    rw [hopfTwistAngle, hopfCut_of_le hq]
    rcases hσ with rfl | rfl
    · constructor
      · rw [show (1 : ℝ) * (Real.pi * (1 + 1)) = 2 * Real.pi by ring, Real.sin_two_pi]
      · rw [show (1 : ℝ) * (Real.pi * (1 + 1)) = 2 * Real.pi by ring, Real.cos_two_pi]
    · constructor
      · rw [show (-1 : ℝ) * (Real.pi * (1 + 1)) = -(2 * Real.pi) by ring, Real.sin_neg,
          Real.sin_two_pi, neg_zero]
      · rw [show (-1 : ℝ) * (Real.pi * (1 + 1)) = -(2 * Real.pi) by ring, Real.cos_neg,
          Real.cos_two_pi]
  rw [hopfTwist, if_pos ⟨hre, by linarith⟩, hopfNear, hang.1, hang.2]
  simp only [zero_mul, one_mul, zero_add, sub_zero]
  exact hopfPoint_eq_self hz.1 hz.2.1 hre

/-- Away from the circle `y = ρ = 0`, `Re z₂ > 0`, where the cut-off function is `0`, the twisted
exchange is the exchange. -/
theorem hopfTwist_eq_hopfSwap {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {z : ℂ × ℂ} (hz : z ∈ hopfDomain)
    (h : z.2.re < 0 ∨ 1 / 25 ≤ hopfY z ^ 2 + hopfRho z ^ 2) : hopfTwist σ z = hopfSwap z := by
  rw [hopfTwist]
  split_ifs with hc
  · have hq : 1 / 25 ≤ hopfY z ^ 2 + hopfRho z ^ 2 := by
      rcases h with h | h
      · linarith [hc.1]
      · exact h
    have hang : Real.sin (hopfTwistAngle σ z) = 0 ∧ Real.cos (hopfTwistAngle σ z) = -1 := by
      rw [hopfTwistAngle, hopfCut_of_ge hq]
      rcases hσ with rfl | rfl
      · constructor
        · rw [show (1 : ℝ) * (Real.pi * (1 + 0)) = Real.pi by ring, Real.sin_pi]
        · rw [show (1 : ℝ) * (Real.pi * (1 + 0)) = Real.pi by ring, Real.cos_pi]
      · constructor
        · rw [show (-1 : ℝ) * (Real.pi * (1 + 0)) = -Real.pi by ring, Real.sin_neg, Real.sin_pi,
            neg_zero]
        · rw [show (-1 : ℝ) * (Real.pi * (1 + 0)) = -Real.pi by ring, Real.cos_neg, Real.cos_pi]
    have hn2 : (‖z.2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz.2.2)
    have hdir := sqrt_add_hopfY_mul_I hc.1
    rw [hopfNear, hang.1, hang.2, hopfPoint, hopfSwap]
    simp only [zero_mul, neg_one_mul, zero_add, sub_zero, neg_sq]
    have e1 : (1 : ℝ) / 2 + -hopfRho z = 1 / 2 - hopfRho z := by ring
    have e2 : (1 : ℝ) / 2 - -hopfRho z = 1 / 2 + hopfRho z := by ring
    rw [e1, e2, sqrt_half_add_hopfRho, sqrt_half_sub_hopfRho hz.1]
    refine Prod.ext rfl ?_
    simp only
    congr 1
    have := congrArg (starRingEnd ℂ) hdir
    simp only [map_add, map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I] at this
    rw [← this]
    push_cast
    ring
  · rfl

/-! ### Smoothness -/

/-- The quotient of two complex functions that are smooth in the real sense is smooth where the
denominator does not vanish. -/
theorem contDiffAt_complex_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℂ}
    {x : E} {n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) (h0 : g x ≠ 0) :
    ContDiffAt ℝ n (fun y => f y / g y) x := by
  have h : ContDiffAt ℝ n (fun y => f y * (g y)⁻¹) x := hf.mul (hg.inv h0)
  simpa only [div_eq_mul_inv] using h

/-- The cut-off function is smooth. -/
theorem contDiff_hopfCut : ContDiff ℝ ∞ hopfCut := by
  unfold hopfCut
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))

/-- The inverse of the stereographic projection is smooth. -/
theorem contDiff_hopfLift : ContDiff ℝ ∞ hopfLift := by
  have hs : ContDiff ℝ ∞ fun x : ℝ × ℂ => x.1 ^ 2 + ‖x.2‖ ^ 2 :=
    (contDiff_fst.pow 2).add ((contDiff_norm_sq ℝ).comp contDiff_snd)
  have hD : ContDiff ℝ ∞ fun x : ℝ × ℂ =>
      ((Real.sqrt 2 * (x.1 ^ 2 + ‖x.2‖ ^ 2 + 1) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (hs.add contDiff_const))
  have hD0 : ∀ x : ℝ × ℂ, ((Real.sqrt 2 * (x.1 ^ 2 + ‖x.2‖ ^ 2 + 1) : ℝ) : ℂ) ≠ 0 := by
    intro x
    have h2' : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    exact Complex.ofReal_ne_zero.2 (by positivity)
  have hA : ContDiff ℝ ∞ fun x : ℝ × ℂ => ((x.1 ^ 2 + ‖x.2‖ ^ 2 - 1 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (hs.sub contDiff_const)
  have hB : ContDiff ℝ ∞ fun x : ℝ × ℂ => 2 * (x.1 : ℂ) * Complex.I :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).mul contDiff_const
  have hC : ContDiff ℝ ∞ fun x : ℝ × ℂ => 2 * x.2 := contDiff_const.mul contDiff_snd
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (contDiffAt_complex_div ((hA.sub hB).add hC).contDiffAt hD.contDiffAt (hD0 x)).prodMk
    (contDiffAt_complex_div ((hA.sub hB).sub hC).contDiffAt hD.contDiffAt (hD0 x))

/-- The stereographic projection is smooth away from the hyperplane `Re (z₁ + z₂) = √2`. -/
theorem contDiffAt_hopfProj {z : ℂ × ℂ} (h : (z.1 + z.2).re ≠ Real.sqrt 2) :
    ContDiffAt ℝ ∞ hopfProj z := by
  have hD : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => Real.sqrt 2 - (z.1 + z.2).re) z :=
    contDiffAt_const.sub (Complex.reCLM.contDiff.contDiffAt.comp z
      (contDiffAt_fst.add contDiffAt_snd))
  have hD0 : Real.sqrt 2 - (z.1 + z.2).re ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have h1 : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => -(z.1 + z.2).im) z :=
    (Complex.imCLM.contDiff.contDiffAt.comp z (contDiffAt_fst.add contDiffAt_snd)).neg
  have h2 : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => z.1 - z.2) z := contDiffAt_fst.sub contDiffAt_snd
  have hDC : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => ((Real.sqrt 2 - (z.1 + z.2).re : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hD
  exact (h1.div hD hD0).prodMk (contDiffAt_complex_div h2 hDC (Complex.ofReal_ne_zero.2 hD0))

/-- The coordinate `ρ` is smooth. -/
theorem contDiff_hopfRho : ContDiff ℝ ∞ hopfRho :=
  ((contDiff_norm_sq ℝ).comp contDiff_fst).sub contDiff_const

/-- The coordinate `y` is smooth where `z₂ ≠ 0`. -/
theorem contDiffAt_hopfY {z : ℂ × ℂ} (hz2 : z.2 ≠ 0) : ContDiffAt ℝ ∞ hopfY z :=
  (Complex.imCLM.contDiff.contDiffAt.comp z contDiffAt_snd).div
    (contDiffAt_snd.norm ℝ hz2) (norm_ne_zero_iff.2 hz2)

/-- The exchange is smooth where `z₁ ≠ 0` and `z₂ ≠ 0`. -/
theorem contDiffAt_hopfSwap {z : ℂ × ℂ} (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ hopfSwap z := by
  have hn1 : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => (‖z.1‖ : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_fst.norm ℝ hz1)
  have hn2 : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => (‖z.2‖ : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_snd.norm ℝ hz2)
  have hc : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => (starRingEnd ℂ) z.2) z :=
    Complex.conjCLE.contDiff.contDiffAt.comp z contDiffAt_snd
  exact (hn2.mul (contDiffAt_complex_div contDiffAt_fst hn1
    (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz1)))).prodMk
    (hn1.mul (contDiffAt_complex_div hc hn2 (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz2))))

/-- The rotation of the coordinates `(y, ρ)` is smooth where `z₁ ≠ 0`, `z₂ ≠ 0` and
`y² + ρ² < 9/100`. -/
theorem contDiffAt_hopfNear (σ : ℝ) {z : ℂ × ℂ} (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0)
    (hq : hopfY z ^ 2 + hopfRho z ^ 2 < 9 / 100) : ContDiffAt ℝ ∞ (hopfNear σ) z := by
  have hY : ContDiffAt ℝ ∞ hopfY z := contDiffAt_hopfY hz2
  have hR : ContDiffAt ℝ ∞ hopfRho z := contDiff_hopfRho.contDiffAt
  have hα : ContDiffAt ℝ ∞ (hopfTwistAngle σ) z :=
    contDiffAt_const.mul (contDiffAt_const.mul (contDiffAt_const.add
      (contDiff_hopfCut.contDiffAt.comp z ((hY.pow 2).add (hR.pow 2)))))
  have hsin : ContDiffAt ℝ ∞ (fun z => Real.sin (hopfTwistAngle σ z)) z :=
    Real.contDiff_sin.contDiffAt.comp z hα
  have hcos : ContDiffAt ℝ ∞ (fun z => Real.cos (hopfTwistAngle σ z)) z :=
    Real.contDiff_cos.contDiffAt.comp z hα
  have hρ' : ContDiffAt ℝ ∞ (fun z => Real.sin (hopfTwistAngle σ z) * hopfY z +
      Real.cos (hopfTwistAngle σ z) * hopfRho z) z := (hsin.mul hY).add (hcos.mul hR)
  have hy' : ContDiffAt ℝ ∞ (fun z => Real.cos (hopfTwistAngle σ z) * hopfY z -
      Real.sin (hopfTwistAngle σ z) * hopfRho z) z := (hcos.mul hY).sub (hsin.mul hR)
  obtain ⟨by', bρ'⟩ := rot_sq_lt (hopfTwistAngle σ z) hq
  have s1 : ContDiffAt ℝ ∞ (fun z => (Real.sqrt (1 / 2 + (Real.sin (hopfTwistAngle σ z) * hopfY z +
      Real.cos (hopfTwistAngle σ z) * hopfRho z)) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z ((contDiffAt_const.add hρ').sqrt (by nlinarith))
  have s2 : ContDiffAt ℝ ∞ (fun z => (Real.sqrt (1 / 2 - (Real.sin (hopfTwistAngle σ z) * hopfY z +
      Real.cos (hopfTwistAngle σ z) * hopfRho z)) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z ((contDiffAt_const.sub hρ').sqrt (by nlinarith))
  have s3 : ContDiffAt ℝ ∞ (fun z => (Real.sqrt (1 - (Real.cos (hopfTwistAngle σ z) * hopfY z -
      Real.sin (hopfTwistAngle σ z) * hopfRho z) ^ 2) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z
      ((contDiffAt_const.sub (hy'.pow 2)).sqrt (by linarith))
  have hu : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => z.1 / (‖z.1‖ : ℂ)) z :=
    contDiffAt_complex_div contDiffAt_fst
      (Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_fst.norm ℝ hz1))
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz1))
  have hy'C : ContDiffAt ℝ ∞ (fun z => ((Real.cos (hopfTwistAngle σ z) * hopfY z -
      Real.sin (hopfTwistAngle σ z) * hopfRho z : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hy'
  unfold hopfNear hopfPoint
  exact (s1.mul hu).prodMk (s2.mul (s3.add (hy'C.mul contDiffAt_const)))

/-! ### The inverse of the stereographic projection in coordinates -/

/-- The square of the norm of the first component of `Clasper.hopfLift`. -/
theorem norm_sq_hopfLift_fst (x : ℝ × ℂ) :
    ‖(hopfLift x).1‖ ^ 2 = 1 / 2 + (2 * (x.1 ^ 2 + ‖x.2‖ ^ 2 - 1) * x.2.re - 4 * x.1 * x.2.im) /
      (x.1 ^ 2 + ‖x.2‖ ^ 2 + 1) ^ 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : ‖x.2‖ ^ 2 = x.2.re ^ 2 + x.2.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hs : (0 : ℝ) < x.1 ^ 2 + ‖x.2‖ ^ 2 + 1 := by positivity
  rw [hopfLift_fst, Complex.sq_norm, Complex.normSq_mk, ← pow_two, ← pow_two, div_pow, div_pow,
    mul_pow, h2]
  field_simp
  linear_combination (-4 : ℝ) * hn

/-- The square of the norm of the second component of `Clasper.hopfLift`. -/
theorem norm_sq_hopfLift_snd (x : ℝ × ℂ) :
    ‖(hopfLift x).2‖ ^ 2 = 1 / 2 - (2 * (x.1 ^ 2 + ‖x.2‖ ^ 2 - 1) * x.2.re - 4 * x.1 * x.2.im) /
      (x.1 ^ 2 + ‖x.2‖ ^ 2 + 1) ^ 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : ‖x.2‖ ^ 2 = x.2.re ^ 2 + x.2.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hs : (0 : ℝ) < x.1 ^ 2 + ‖x.2‖ ^ 2 + 1 := by positivity
  rw [hopfLift_snd, Complex.sq_norm, Complex.normSq_mk, ← pow_two, ← pow_two, div_pow, div_pow,
    mul_pow, h2]
  field_simp
  linear_combination (-4 : ℝ) * hn

/-- The inverse of the stereographic projection takes its values in the unit sphere. -/
theorem norm_sq_hopfLift (x : ℝ × ℂ) : ‖(hopfLift x).1‖ ^ 2 + ‖(hopfLift x).2‖ ^ 2 = 1 := by
  rw [norm_sq_hopfLift_fst, norm_sq_hopfLift_snd]
  ring

/-- Far from the origin the inverse of the stereographic projection is close to the centre
`(1, 1)/√2` of the projection: it lies in the region `Re z₂ > 0`, `y² + ρ² ≤ 1/100` where the
twisted exchange is the identity. -/
theorem hopfLift_far {p : ℝ × ℂ} (hp : 100 ≤ ‖p‖) :
    hopfLift p ∈ hopfDomain ∧ 0 < (hopfLift p).2.re ∧
      hopfY (hopfLift p) ^ 2 + hopfRho (hopfLift p) ^ 2 ≤ 1 / 100 := by
  have h2' : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : ‖p.2‖ ^ 2 = p.2.re ^ 2 + p.2.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  -- the squared distance to the origin is large
  have hs : 10000 ≤ p.1 ^ 2 + ‖p.2‖ ^ 2 := by
    rw [Prod.norm_def] at hp
    rcases le_max_iff.1 hp with h1 | h1
    · have h3 : (100 : ℝ) ^ 2 ≤ ‖p.1‖ ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
      rw [Real.norm_eq_abs, sq_abs] at h3
      nlinarith [sq_nonneg ‖p.2‖]
    · have h3 : (100 : ℝ) ^ 2 ≤ ‖p.2‖ ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
      nlinarith [sq_nonneg p.1]
  have e1 := norm_sq_hopfLift_fst p
  have e2 := norm_sq_hopfLift_snd p
  have e3 : (hopfLift p).2.re = (p.1 ^ 2 + ‖p.2‖ ^ 2 - 1 - 2 * p.2.re) /
      (Real.sqrt 2 * (p.1 ^ 2 + ‖p.2‖ ^ 2 + 1)) := by rw [hopfLift_snd]
  have e4 : (hopfLift p).2.im = (-2 * p.2.im - 2 * p.1) /
      (Real.sqrt 2 * (p.1 ^ 2 + ‖p.2‖ ^ 2 + 1)) := by rw [hopfLift_snd]
  obtain ⟨s, hsdef⟩ : ∃ s, s = p.1 ^ 2 + ‖p.2‖ ^ 2 := ⟨_, rfl⟩
  rw [← hsdef] at hs e1 e2 e3 e4
  have hs' : s = p.1 ^ 2 + p.2.re ^ 2 + p.2.im ^ 2 := by rw [hsdef, hn]; ring
  generalize p.1 = h at e1 e2 e3 e4 hs'
  generalize p.2.re = a at e1 e2 e3 e4 hs'
  generalize p.2.im = b at e1 e2 e3 e4 hs'
  -- the coordinate `ρ` is small
  have ha : -(s / 100) ≤ a ∧ a ≤ s / 100 :=
    abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg h, sq_nonneg b]) (by linarith)
  have hT : -(1 / 40) ≤ (2 * (s - 1) * a - 4 * h * b) / (s + 1) ^ 2 ∧
      (2 * (s - 1) * a - 4 * h * b) / (s + 1) ^ 2 ≤ 1 / 40 := by
    constructor
    · rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s - 1) (by linarith : (0 : ℝ) ≤ a + s / 100),
        sq_nonneg (h - b), sq_nonneg a, mul_nonneg (by linarith : (0 : ℝ) ≤ s)
          (by linarith : (0 : ℝ) ≤ s - 10000)]
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s - 1) (by linarith : (0 : ℝ) ≤ s / 100 - a),
        sq_nonneg (h + b), sq_nonneg a, mul_nonneg (by linarith : (0 : ℝ) ≤ s)
          (by linarith : (0 : ℝ) ≤ s - 10000)]
  have hz1 : (hopfLift p).1 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at e1
    nlinarith [hT.1]
  have hz2 : (hopfLift p).2 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at e2
    nlinarith [hT.2]
  have hre : 0 < (hopfLift p).2.re := by
    rw [e3]
    exact div_pos (by linarith [ha.2]) (by positivity)
  have hρ : hopfRho (hopfLift p) ^ 2 ≤ 1 / 1600 := by
    rw [hopfRho, e1, add_sub_cancel_left]
    nlinarith [hT.1, hT.2]
  have hy : hopfY (hopfLift p) ^ 2 ≤ 1 / 1000 := by
    have hpos : 0 < ‖(hopfLift p).2‖ ^ 2 := by positivity
    have him : (hopfLift p).2.im ^ 2 ≤ 1 / 2500 := by
      rw [e4, div_pow, mul_pow, h2, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (h - b), sq_nonneg a, mul_nonneg (by linarith : (0 : ℝ) ≤ s)
        (by linarith : (0 : ℝ) ≤ s - 10000)]
    rw [hopfY, div_pow, div_le_iff₀ hpos, e2]
    nlinarith [hT.2]
  exact ⟨⟨norm_sq_hopfLift p, hz1, hz2⟩, hre, by linarith⟩

/-! ### The two core circles -/

/-- The two core circles are the stereographic images of the great circles `z₂ = 0` and
`z₁ = 0`. -/
theorem mem_hopfCores_iff (p : ℝ × ℂ) :
    p ∈ hopfCores ↔ (hopfLift p).1 = 0 ∨ (hopfLift p).2 = 0 := by
  have key : ∀ t : ℝ, cliffordTube 1 false (t, 0) = (Complex.exp (t * Complex.I), 0) := by
    intro t
    simp [cliffordTube]
  have hlift : ∀ (b : Bool) (t : ℝ), hopfLift (hopfTube 1 b (t, 0)) = cliffordTube 1 b (t, 0) :=
    fun b t => by
      rw [hopfTube_eq_hopfProj, hopfLift_hopfProj (norm_sq_cliffordTube zero_le_one _ _)
        (re_add_cliffordTube_ne zero_le_one _ (by simp))]
  constructor
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · right
      simp only [hlift, key]
    · left
      simp only [hlift, cliffordTube_true, key]
  · have hexp : ∀ w : ℂ, ‖w‖ ^ 2 = 1 → Complex.exp (Complex.arg w * Complex.I) = w := by
      intro w hw
      have h1 : ‖w‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hw
      have := Complex.norm_mul_exp_arg_mul_I w
      rwa [h1, Complex.ofReal_one, one_mul] at this
    have hs := norm_sq_hopfLift p
    rintro (h | h)
    · right
      refine ⟨Complex.arg (hopfLift p).2, ?_⟩
      have h2 : ‖(hopfLift p).2‖ ^ 2 = 1 := by
        rw [h, norm_zero] at hs
        linarith
      simp only
      rw [hopfTube_eq_hopfProj, cliffordTube_true, key, hexp _ h2, ← h, Prod.mk.eta,
        hopfProj_hopfLift]
    · left
      refine ⟨Complex.arg (hopfLift p).1, ?_⟩
      have h1 : ‖(hopfLift p).1‖ ^ 2 = 1 := by
        rw [h, norm_zero] at hs
        linarith
      simp only
      rw [hopfTube_eq_hopfProj, key, hexp _ h1, ← h, Prod.mk.eta, hopfProj_hopfLift]

/-- The complement of the two core circles is the part of `ℝ × ℂ` that the inverse of the
stereographic projection maps into the sphere without the two great circles. -/
theorem notMem_hopfCores_iff (p : ℝ × ℂ) : p ∉ hopfCores ↔ hopfLift p ∈ hopfDomain := by
  rw [mem_hopfCores_iff, not_or]
  exact ⟨fun h => ⟨norm_sq_hopfLift p, h.1, h.2⟩, fun h => ⟨h.2.1, h.2.2⟩⟩

/-- The complement of the two core circles is open. -/
theorem isOpen_compl_hopfCores : IsOpen hopfCoresᶜ := by
  have h : hopfCoresᶜ = hopfLift ⁻¹' {z : ℂ × ℂ | z.1 ≠ 0 ∧ z.2 ≠ 0} := by
    ext p
    rw [mem_compl_iff, notMem_hopfCores_iff]
    exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨norm_sq_hopfLift p, h.1, h.2⟩⟩
  rw [h]
  exact ((isOpen_ne_fun continuous_fst continuous_const).inter
    (isOpen_ne_fun continuous_snd continuous_const)).preimage contDiff_hopfLift.continuous

/-! ### The surgery map -/

/-- The twisted exchange fixes the centre `(1, 1)/√2` of the stereographic projection. -/
theorem hopfTwist_pole {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    hopfTwist σ (((Real.sqrt 2 / 2 : ℝ) : ℂ), ((Real.sqrt 2 / 2 : ℝ) : ℂ)) =
      (((Real.sqrt 2 / 2 : ℝ) : ℂ), ((Real.sqrt 2 / 2 : ℝ) : ℂ)) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2' : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hn : ‖((Real.sqrt 2 / 2 : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, h2]
    norm_num
  have h0 : ((Real.sqrt 2 / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  refine hopfTwist_eq_self hσ ⟨?_, h0, h0⟩ ?_ ?_
  · simp only
    rw [hn]
    norm_num
  · simp only [Complex.ofReal_re]
    positivity
  · simp only [hopfY, hopfRho, Complex.ofReal_im, zero_div, hn]
    norm_num

/-- The twisted exchange maps no other point of the sphere without the two circles to the centre
of the stereographic projection. -/
theorem re_add_hopfTwist_ne {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {z : ℂ × ℂ} (hz : z ∈ hopfDomain)
    (h : (z.1 + z.2).re ≠ Real.sqrt 2) :
    ((hopfTwist σ z).1 + (hopfTwist σ z).2).re ≠ Real.sqrt 2 := by
  intro h'
  have hpole := eq_pole_of_re_add_eq (hopfTwist_mem σ hz).1 h'
  have hσ' : -σ = 1 ∨ -σ = -1 := by
    rcases hσ with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg 1)
  have hback := hopfTwist_neg_hopfTwist σ hz
  rw [hpole, hopfTwist_pole hσ'] at hback
  apply h
  rw [← hback]
  simp only [Complex.add_re, Complex.ofReal_re]
  ring

/-- The surgery map on `ℝ × ℂ`: the twisted exchange of the two solid tori of the sphere, seen
through the stereographic projection.  For `σ = 1` and `σ = -1` these are two maps of the
complement of the two core circles, inverse to each other. -/
def hopfSurgeryMap (σ : ℝ) (p : ℝ × ℂ) : ℝ × ℂ := hopfProj (hopfTwist σ (hopfLift p))

/-- The surgery map covers the twisted exchange. -/
theorem hopfLift_hopfSurgeryMap {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {p : ℝ × ℂ} (hp : p ∉ hopfCores) :
    hopfLift (hopfSurgeryMap σ p) = hopfTwist σ (hopfLift p) := by
  have hz := (notMem_hopfCores_iff p).1 hp
  exact hopfLift_hopfProj (hopfTwist_mem σ hz).1 (re_add_hopfTwist_ne hσ hz (re_add_hopfLift_ne p))

/-- The surgery map maps the complement of the two core circles into itself. -/
theorem hopfSurgeryMap_notMem {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {p : ℝ × ℂ} (hp : p ∉ hopfCores) :
    hopfSurgeryMap σ p ∉ hopfCores := by
  rw [notMem_hopfCores_iff, hopfLift_hopfSurgeryMap hσ hp]
  exact hopfTwist_mem σ ((notMem_hopfCores_iff p).1 hp)

/-- The surgery maps for `σ` and `-σ` are inverse to each other on the complement of the two core
circles. -/
theorem hopfSurgeryMap_neg_hopfSurgeryMap {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {p : ℝ × ℂ}
    (hp : p ∉ hopfCores) : hopfSurgeryMap (-σ) (hopfSurgeryMap σ p) = p := by
  rw [hopfSurgeryMap, hopfLift_hopfSurgeryMap hσ hp,
    hopfTwist_neg_hopfTwist σ ((notMem_hopfCores_iff p).1 hp), hopfProj_hopfLift]

/-- The surgery map is the identity outside the ball of radius `100`. -/
theorem hopfSurgeryMap_far {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {p : ℝ × ℂ} (hp : 100 ≤ ‖p‖) :
    hopfSurgeryMap σ p = p := by
  obtain ⟨hz, hre, hq⟩ := hopfLift_far hp
  rw [hopfSurgeryMap, hopfTwist_eq_self hσ hz hre hq, hopfProj_hopfLift]

/-- The surgery map is smooth on the complement of the two core circles. -/
theorem contDiffOn_hopfSurgeryMap {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ContDiffOn ℝ ∞ (hopfSurgeryMap σ) hopfCoresᶜ := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  have hz := (notMem_hopfCores_iff p).1 hp
  have hL : ContDiffAt ℝ ∞ hopfLift p := contDiff_hopfLift.contDiffAt
  have hpole := re_add_hopfTwist_ne hσ hz (re_add_hopfLift_ne p)
  have c1 : ContinuousAt (fun p' : ℝ × ℂ => (hopfLift p').2.re) p :=
    (Complex.continuous_re.comp (continuous_snd.comp contDiff_hopfLift.continuous)).continuousAt
  have c2 : ContinuousAt (fun p' : ℝ × ℂ =>
      hopfY (hopfLift p') ^ 2 + hopfRho (hopfLift p') ^ 2) p :=
    (((contDiffAt_hopfY hz.2.2).continuousAt.comp hL.continuousAt).pow 2).add
      ((contDiff_hopfRho.continuous.comp contDiff_hopfLift.continuous).continuousAt.pow 2)
  by_cases hc : 0 < (hopfLift p).2.re ∧ hopfY (hopfLift p) ^ 2 + hopfRho (hopfLift p) ^ 2 < 9 / 100
  · -- near the circle of fixed points the map is the rotation of the coordinates
    have heq : hopfSurgeryMap σ =ᶠ[𝓝 p] fun p' => hopfProj (hopfNear σ (hopfLift p')) := by
      filter_upwards [c1.eventually (lt_mem_nhds hc.1), c2.eventually (gt_mem_nhds hc.2)]
        with p' h1 h2
      simp only [hopfSurgeryMap, hopfTwist, if_pos (And.intro h1 h2)]
    refine ContDiffAt.congr_of_eventuallyEq ?_ heq
    rw [show hopfTwist σ (hopfLift p) = hopfNear σ (hopfLift p) from if_pos hc] at hpole
    exact (contDiffAt_hopfProj hpole).comp p
      ((contDiffAt_hopfNear σ hz.2.1 hz.2.2 hc.2).comp p hL)
  · -- away from it the map is the exchange
    have hc' : (hopfLift p).2.re < 0 ∨
        1 / 25 < hopfY (hopfLift p) ^ 2 + hopfRho (hopfLift p) ^ 2 := by
      by_cases h1 : 0 < (hopfLift p).2.re
      · right
        have := not_lt.1 (not_and.1 hc h1)
        linarith
      · rcases (not_lt.1 h1).lt_or_eq with h2 | h2
        · exact Or.inl h2
        · right
          have := hopfY_sq_eq_one hz.2.2 h2
          nlinarith [sq_nonneg (hopfRho (hopfLift p))]
    have hev : ∀ᶠ p' in 𝓝 p, (hopfLift p').2.re < 0 ∨
        1 / 25 < hopfY (hopfLift p') ^ 2 + hopfRho (hopfLift p') ^ 2 := by
      rcases hc' with h | h
      · filter_upwards [c1.eventually (gt_mem_nhds h)] with p' h' using Or.inl h'
      · filter_upwards [c2.eventually (lt_mem_nhds h)] with p' h' using Or.inr h'
    have heq : hopfSurgeryMap σ =ᶠ[𝓝 p] fun p' => hopfProj (hopfSwap (hopfLift p')) := by
      filter_upwards [hev, isOpen_compl_hopfCores.mem_nhds hp] with p' h1 h2
      simp only [hopfSurgeryMap]
      rw [hopfTwist_eq_hopfSwap hσ ((notMem_hopfCores_iff p').1 h2) (h1.imp id le_of_lt)]
    refine ContDiffAt.congr_of_eventuallyEq ?_ heq
    rw [hopfTwist_eq_hopfSwap hσ hz (hc'.imp id le_of_lt)] at hpole
    exact (contDiffAt_hopfProj hpole).comp p ((contDiffAt_hopfSwap hz.2.1 hz.2.2).comp p hL)

/-! ### The surgery map on the tubes -/

/-- The exchange carries the tube around `z₂ = 0` to the tube around `z₁ = 0`, exchanging the
angle along the core with the angle around it. -/
theorem hopfSwap_cliffordTube_false {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (t φ : ℝ) :
    hopfSwap (cliffordTube c false (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) =
      cliffordTube c true (-φ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
  have hnorm : ∀ s : ℝ, ‖(r : ℂ) * Complex.exp ((s : ℂ) * Complex.I)‖ = r := fun s => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
  have hn : 0 < Real.sqrt (1 + c ^ 2 * r ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hnC : ((Real.sqrt (1 + c ^ 2 * r ^ 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn.ne'
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  rw [hopfSwap, norm_cliffordTube_fst, norm_cliffordTube_snd hc.le, cliffordTube_true]
  simp only [cliffordTube, Bool.false_eq_true, if_false, hnorm]
  refine Prod.ext ?_ ?_
  · simp only
    push_cast
    field_simp
  · simp only [map_div₀, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
    push_cast
    field_simp

/-- The points of the tubes of radius less than `1` lie on the sphere without the two great
circles, as long as they are not on the core of the tube. -/
theorem cliffordTube_mem {c : ℝ} (hc : 0 < c) (b : Bool) {x : ℝ × ℂ} (hx : x.2 ≠ 0) :
    cliffordTube c b x ∈ hopfDomain := by
  have hn : 0 < Real.sqrt (1 + c ^ 2 * ‖x.2‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h1 : (cliffordTube c false x).1 ≠ 0 := by
    rw [← norm_pos_iff, norm_cliffordTube_fst]
    positivity
  have h2 : (cliffordTube c false x).2 ≠ 0 := by
    rw [← norm_pos_iff, norm_cliffordTube_snd hc.le]
    have := norm_pos_iff.2 hx
    positivity
  refine ⟨norm_sq_cliffordTube hc.le b x, ?_, ?_⟩
  · cases b
    · exact h1
    · rw [cliffordTube_true]
      exact h2
  · cases b
    · exact h2
    · rw [cliffordTube_true]
      exact h1

/-- The exchange carries the tube around `z₁ = 0` to the tube around `z₂ = 0`, exchanging the
angle along the core with the angle around it. -/
theorem hopfSwap_cliffordTube_true {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (t φ : ℝ) :
    hopfSwap (cliffordTube c true (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) =
      cliffordTube c false (φ, (r : ℂ) * Complex.exp (-((t : ℂ) * Complex.I))) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have h := hopfSwap_cliffordTube_false hc hr φ (-t)
  rw [Complex.ofReal_neg, neg_mul, neg_neg] at h
  rw [← h]
  exact hopfSwap_hopfSwap (cliffordTube_mem hc false
    (mul_ne_zero hrC (Complex.exp_ne_zero _)))

/-- On the thin tubes the coordinate `ρ` is far from zero, so that the twisted exchange is the
exchange there. -/
theorem hopfTwist_cliffordTube (σ : ℝ) {c : ℝ} (hc : 0 < c) (b : Bool) {x : ℝ × ℂ}
    (hx : c * ‖x.2‖ < 1 / 2) :
    hopfTwist σ (cliffordTube c b x) = hopfSwap (cliffordTube c b x) := by
  have hpos : (0 : ℝ) < 1 + c ^ 2 * ‖x.2‖ ^ 2 := by positivity
  have hlt : c ^ 2 * ‖x.2‖ ^ 2 < 1 / 4 := by
    have h0 : 0 ≤ c * ‖x.2‖ := by positivity
    nlinarith
  have h1 : ‖(cliffordTube c false x).1‖ ^ 2 = 1 / (1 + c ^ 2 * ‖x.2‖ ^ 2) := by
    rw [norm_cliffordTube_fst, div_pow, Real.sq_sqrt hpos.le, one_pow]
  have h2 : ‖(cliffordTube c false x).2‖ ^ 2 = c ^ 2 * ‖x.2‖ ^ 2 / (1 + c ^ 2 * ‖x.2‖ ^ 2) := by
    rw [norm_cliffordTube_snd hc.le, div_pow, Real.sq_sqrt hpos.le, mul_pow]
  have hρ : 9 / 100 ≤ hopfRho (cliffordTube c b x) ^ 2 := by
    cases b
    · have h3 : 4 / 5 < ‖(cliffordTube c false x).1‖ ^ 2 := by
        rw [h1, lt_div_iff₀ hpos]
        linarith
      rw [hopfRho]
      nlinarith
    · have h3 : ‖(cliffordTube c true x).1‖ ^ 2 < 1 / 5 := by
        rw [cliffordTube_true, h2, div_lt_iff₀ hpos]
        linarith
      have h4 : 0 ≤ ‖(cliffordTube c true x).1‖ ^ 2 := by positivity
      rw [hopfRho]
      nlinarith
  refine if_neg fun h => ?_
  nlinarith [h.2, sq_nonneg (hopfY (cliffordTube c b x))]

/-- The surgery map carries the punctured tube around one core circle onto the punctured tube
around the other one, exchanging the angle along the core with the angle around it. -/
theorem hopfSurgeryMap_hopfTube (σ : ℝ) {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 2) (t φ : ℝ) {r : ℝ}
    (hr : 0 < r) (hr' : r < 1) :
    hopfSurgeryMap σ (hopfTube c false (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) =
        hopfTube c true (-φ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ∧
      hopfSurgeryMap σ (hopfTube c true (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) =
        hopfTube c false (φ, (r : ℂ) * Complex.exp (-((t : ℂ) * Complex.I))) := by
  have hnorm : ‖(r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
  have hx : c * ‖(r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ < 1 / 2 := by
    rw [hnorm]
    nlinarith
  have key : ∀ b : Bool, hopfSurgeryMap σ
      (hopfTube c b (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) =
      hopfProj (hopfSwap (cliffordTube c b (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))) := by
    intro b
    rw [hopfSurgeryMap, hopfTube_eq_hopfProj, hopfLift_hopfProj (norm_sq_cliffordTube hc.le b _)
      (re_add_cliffordTube_ne hc.le b (by linarith)), hopfTwist_cliffordTube σ hc b hx]
  constructor
  · rw [key, hopfSwap_cliffordTube_false hc hr, hopfTube_eq_hopfProj]
  · rw [key, hopfSwap_cliffordTube_true hc hr, hopfTube_eq_hopfProj]

/-! ### The complement of the two core circles is connected -/

/-- The point `(e^w, e^{iθ})/√(1 + |e^w|²)` of the unit sphere of `ℂ²`: a parametrisation of
the sphere without the two great circles `z₁ = 0` and `z₂ = 0` by `ℂ × ℝ`. -/
def hopfParam (v : ℂ × ℝ) : ℂ × ℂ :=
  (Complex.exp v.1 / (Real.sqrt (1 + ‖Complex.exp v.1‖ ^ 2) : ℂ),
    Complex.exp (v.2 * Complex.I) / (Real.sqrt (1 + ‖Complex.exp v.1‖ ^ 2) : ℂ))

/-- The parametrisation takes its values in the sphere without the two great circles. -/
theorem hopfParam_mem (v : ℂ × ℝ) : hopfParam v ∈ hopfDomain := by
  have hpos : (0 : ℝ) < 1 + ‖Complex.exp v.1‖ ^ 2 := by positivity
  have hn : 0 < Real.sqrt (1 + ‖Complex.exp v.1‖ ^ 2) := Real.sqrt_pos.2 hpos
  have hnC : ((Real.sqrt (1 + ‖Complex.exp v.1‖ ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 hn.ne'
  refine ⟨?_, div_ne_zero (Complex.exp_ne_zero _) hnC, div_ne_zero (Complex.exp_ne_zero _) hnC⟩
  simp only [hopfParam]
  rw [norm_div, norm_div, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_of_nonneg hn.le, div_pow, div_pow, Real.sq_sqrt hpos.le]
  field_simp
  ring

/-- The parametrisation is continuous. -/
theorem continuous_hopfParam : Continuous hopfParam := by
  have hn : Continuous fun v : ℂ × ℝ => ((Real.sqrt (1 + ‖Complex.exp v.1‖ ^ 2) : ℝ) : ℂ) := by
    fun_prop
  have h0 : ∀ v : ℂ × ℝ, ((Real.sqrt (1 + ‖Complex.exp v.1‖ ^ 2) : ℝ) : ℂ) ≠ 0 := fun v =>
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  exact (Continuous.div (by fun_prop) hn h0).prodMk (Continuous.div (by fun_prop) hn h0)

/-- Every point of the sphere without the two great circles is a value of the parametrisation. -/
theorem exists_hopfParam_eq {z : ℂ × ℂ} (hz : z ∈ hopfDomain) : ∃ v, hopfParam v = z := by
  obtain ⟨hs, hz1, hz2⟩ := hz
  have hn2 : 0 < ‖z.2‖ := norm_pos_iff.2 hz2
  have hn2C : (‖z.2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn2.ne'
  refine ⟨(Complex.log (z.1 / ‖z.2‖), Complex.arg z.2), ?_⟩
  have e1 : Complex.exp (Complex.log (z.1 / ‖z.2‖)) = z.1 / ‖z.2‖ :=
    Complex.exp_log (div_ne_zero hz1 hn2C)
  have e2 : Complex.exp (Complex.arg z.2 * Complex.I) = z.2 / ‖z.2‖ := by
    rw [eq_div_iff hn2C, mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I z.2
  have e3 : Real.sqrt (1 + ‖z.1 / (‖z.2‖ : ℂ)‖ ^ 2) = 1 / ‖z.2‖ := by
    rw [norm_div, Complex.norm_real, norm_norm, div_pow,
      show 1 + ‖z.1‖ ^ 2 / ‖z.2‖ ^ 2 = (1 / ‖z.2‖) ^ 2 by
        field_simp
        linarith,
      Real.sqrt_sq (by positivity)]
  simp only [hopfParam, e1, e2, e3]
  refine Prod.ext ?_ ?_
  · simp only
    push_cast
    field_simp
  · simp only
    push_cast
    field_simp

/-- The parametrisation takes the value `(1, 1)/√2` only at the points of a lattice. -/
theorem exists_int_of_re_add_hopfParam_eq {v : ℂ × ℝ}
    (h : ((hopfParam v).1 + (hopfParam v).2).re = Real.sqrt 2) :
    ∃ k : ℤ × ℤ, v = ((k.1 : ℂ) * (2 * Real.pi * Complex.I), (k.2 : ℝ) * (2 * Real.pi)) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2' : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hpole := eq_pole_of_re_add_eq (hopfParam_mem v).1 h
  have hpos : (0 : ℝ) < 1 + ‖Complex.exp v.1‖ ^ 2 := by positivity
  have hn : 0 < Real.sqrt (1 + ‖Complex.exp v.1‖ ^ 2) := Real.sqrt_pos.2 hpos
  have hnC : ((Real.sqrt (1 + ‖Complex.exp v.1‖ ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 hn.ne'
  have p1 := (Prod.ext_iff.1 hpole).1
  have p2 := (Prod.ext_iff.1 hpole).2
  simp only [hopfParam] at p1 p2
  -- the normalising factor is `√2`
  have hn2 : Real.sqrt (1 + ‖Complex.exp v.1‖ ^ 2) = Real.sqrt 2 := by
    have := congrArg norm p2
    rw [norm_div, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hn.le, Real.norm_of_nonneg (by positivity)] at this
    field_simp at this
    nlinarith
  rw [hn2] at p1 p2
  have h2C : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2'.ne'
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, ← pow_two, h2]
    norm_num
  have q1 : Complex.exp v.1 = 1 := by
    rw [div_eq_iff h2C] at p1
    rw [p1]
    push_cast
    linear_combination (1 / 2 : ℂ) * hsq
  have q2 : Complex.exp (v.2 * Complex.I) = 1 := by
    rw [div_eq_iff h2C] at p2
    rw [p2]
    push_cast
    linear_combination (1 / 2 : ℂ) * hsq
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 q1
  obtain ⟨l, hl⟩ := Complex.exp_eq_one_iff.1 q2
  refine ⟨(k, l), Prod.ext hk ?_⟩
  have := congrArg Complex.im hl
  simpa using this

/-- The complement of the two core circles is path connected: it is the image of the complement
of a countable subset of `ℂ × ℝ` under a continuous map. -/
theorem isPathConnected_compl_hopfCores : IsPathConnected hopfCoresᶜ := by
  have hcount : {v : ℂ × ℝ | ((hopfParam v).1 + (hopfParam v).2).re = Real.sqrt 2}.Countable :=
    (countable_range fun k : ℤ × ℤ =>
      (((k.1 : ℂ) * (2 * Real.pi * Complex.I), (k.2 : ℝ) * (2 * Real.pi)) : ℂ × ℝ)).mono
      fun v hv => by
        obtain ⟨k, hk⟩ := exists_int_of_re_add_hopfParam_eq hv
        exact ⟨k, hk.symm⟩
  have hrank : 1 < Module.rank ℝ (ℂ × ℝ) := by
    rw [rank_prod', Complex.rank_real_complex, Module.rank_self]
    norm_num
  have himage : hopfCoresᶜ = (fun v => hopfProj (hopfParam v)) ''
      {v : ℂ × ℝ | ((hopfParam v).1 + (hopfParam v).2).re = Real.sqrt 2}ᶜ := by
    ext p
    constructor
    · intro hp
      obtain ⟨v, hv⟩ := exists_hopfParam_eq ((notMem_hopfCores_iff p).1 hp)
      refine ⟨v, ?_, ?_⟩
      · show ¬ ((hopfParam v).1 + (hopfParam v).2).re = Real.sqrt 2
        rw [hv]
        exact re_add_hopfLift_ne p
      · show hopfProj (hopfParam v) = p
        rw [hv, hopfProj_hopfLift]
    · rintro ⟨v, hv, rfl⟩
      show hopfProj (hopfParam v) ∉ hopfCores
      rw [notMem_hopfCores_iff, hopfLift_hopfProj (hopfParam_mem v).1 hv]
      exact hopfParam_mem v
  rw [himage]
  refine (hcount.isPathConnected_compl_of_one_lt_rank hrank).image' fun v hv => ?_
  exact ((contDiffAt_hopfProj hv).continuousAt.comp
    continuous_hopfParam.continuousAt).continuousWithinAt

/-! ### The surgery map preserves the orientation -/

/-- The Jacobian determinant of the surgery map is positive on the complement of the two core
circles: the map has a smooth inverse there, so the determinant does not vanish; it is `1` far
from the origin, where the map is the identity; and the complement of the two circles is
connected. -/
theorem det_fderiv_hopfSurgeryMap_pos {p : ℝ × ℂ} (hp : p ∉ hopfCores) :
    0 < (fderiv ℝ (hopfSurgeryMap 1) p).det := by
  have hU : IsOpen (hopfCoresᶜ : Set (ℝ × ℂ)) := isOpen_compl_hopfCores
  have hF := contDiffOn_hopfSurgeryMap (σ := 1) (Or.inl rfl)
  have hG := contDiffOn_hopfSurgeryMap (σ := -1) (Or.inr rfl)
  -- the determinant is continuous
  have hcont : ContinuousOn (fun q => (fderiv ℝ (hopfSurgeryMap 1) q).det) hopfCoresᶜ :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hF.continuousOn_fderiv_of_isOpen hU (by simp))
  -- it does not vanish
  have hne : ∀ q ∈ (hopfCoresᶜ : Set (ℝ × ℂ)), (fderiv ℝ (hopfSurgeryMap 1) q).det ≠ 0 := by
    intro q hq
    have hq' : hopfSurgeryMap 1 q ∈ (hopfCoresᶜ : Set (ℝ × ℂ)) :=
      hopfSurgeryMap_notMem (Or.inl rfl) hq
    have hFd : DifferentiableAt ℝ (hopfSurgeryMap 1) q :=
      (hF.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
    have hGd : DifferentiableAt ℝ (hopfSurgeryMap (-1)) (hopfSurgeryMap 1 q) :=
      (hG.contDiffAt (hU.mem_nhds hq')).differentiableAt (by simp)
    have hcomp : HasFDerivAt (hopfSurgeryMap (-1) ∘ hopfSurgeryMap 1)
        ((fderiv ℝ (hopfSurgeryMap (-1)) (hopfSurgeryMap 1 q)).comp
          (fderiv ℝ (hopfSurgeryMap 1) q)) q :=
      hGd.hasFDerivAt.comp q hFd.hasFDerivAt
    have hid : HasFDerivAt (hopfSurgeryMap (-1) ∘ hopfSurgeryMap 1)
        (ContinuousLinearMap.id ℝ (ℝ × ℂ)) q := by
      refine (hasFDerivAt_id q).congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds hq] with q' hq'
      exact hopfSurgeryMap_neg_hopfSurgeryMap (Or.inl rfl) hq'
    have heq := congrArg ContinuousLinearMap.det (hcomp.unique hid)
    rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp, ContinuousLinearMap.coe_id, LinearMap.det_id] at heq
    intro h0
    rw [ContinuousLinearMap.det] at h0
    rw [h0, mul_zero] at heq
    exact zero_ne_one heq
  -- it is `1` at a point far from the origin
  have hfar : ((101 : ℝ), (0 : ℂ)) ∈ (hopfCoresᶜ : Set (ℝ × ℂ)) ∧
      (fderiv ℝ (hopfSurgeryMap 1) ((101 : ℝ), (0 : ℂ))).det = 1 := by
    have hnorm : (100 : ℝ) < ‖((101 : ℝ), (0 : ℂ))‖ := by
      rw [Prod.norm_def]
      simp
      norm_num
    refine ⟨(notMem_hopfCores_iff _).2 (hopfLift_far hnorm.le).1, ?_⟩
    have heq : hopfSurgeryMap 1 =ᶠ[𝓝 ((101 : ℝ), (0 : ℂ))] id := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hnorm] with q hq
      exact hopfSurgeryMap_far (Or.inl rfl) (le_of_lt hq)
    rw [heq.fderiv_eq, fderiv_id, ContinuousLinearMap.det, ContinuousLinearMap.coe_id,
      LinearMap.det_id]
  by_contra hneg
  obtain ⟨q, hq, hq0⟩ :=
    isPathConnected_compl_hopfCores.isConnected.isPreconnected.intermediate_value₂
      hp hfar.1 hcont continuousOn_const (not_lt.1 hneg) (by rw [hfar.2]; exact zero_le_one)
  exact hne q hq hq0

/-- **Surgery on the Hopf link.**  There is a map `F` of `ℝ × ℂ` which is the identity outside a
ball, restricts to an orientation-preserving diffeomorphism of the complement of the two core
circles onto itself, and exchanges the two angular coordinates of each tube: it carries the
punctured tube around one core circle onto the punctured tube around the other one so that
parallels go to meridians. -/
theorem exists_hopfSurgery :
    ∃ (F : ℝ × ℂ → ℝ × ℂ) (R : ℝ), (∀ p, R ≤ ‖p‖ → F p = p) ∧
      ContDiffOn ℝ ∞ F hopfCoresᶜ ∧ InjOn F hopfCoresᶜ ∧ F '' hopfCoresᶜ = hopfCoresᶜ ∧
      (∀ p ∈ hopfCoresᶜ, 0 < (fderiv ℝ F p).det) ∧
      ∀ c : ℝ, 0 < c → c ≤ 1 / 2 → ∀ t φ r : ℝ, 0 < r → r < 1 →
        F (hopfTube c false (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) =
            hopfTube c true (-φ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ∧
          F (hopfTube c true (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) =
            hopfTube c false (φ, (r : ℂ) * Complex.exp (-((t : ℂ) * Complex.I))) := by
  have h1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have h1' : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  refine ⟨hopfSurgeryMap 1, 100, fun p hp => hopfSurgeryMap_far h1 hp, contDiffOn_hopfSurgeryMap h1,
    ?_, ?_, fun p hp => det_fderiv_hopfSurgeryMap_pos hp,
    fun c hc hc' t φ r hr hr' => hopfSurgeryMap_hopfTube 1 hc hc' t φ hr hr'⟩
  · intro p hp q hq hpq
    rw [← hopfSurgeryMap_neg_hopfSurgeryMap h1 hp, ← hopfSurgeryMap_neg_hopfSurgeryMap h1 hq, hpq]
  · ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hopfSurgeryMap_notMem h1 hq
    · intro hp
      refine ⟨hopfSurgeryMap (-1) p, hopfSurgeryMap_notMem h1' hp, ?_⟩
      have := hopfSurgeryMap_neg_hopfSurgeryMap h1' hp
      rwa [neg_neg] at this

end Clasper
