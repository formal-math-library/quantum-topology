/-
The explicit family of curves and frames between the clasp of the standard model of a graph
clasper and the Hopf link in Clifford position.
-/
import Canon.Lemmas.Clasper.HopfTube
import Canon.Lemmas.Clasper.StdTube
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# From the clasp of the standard model to the Clifford position

The two solid tori of an edge of the standard model of a graph clasper (`Clasper.stdTube` and its
image under `Clasper.stdFlip false`) are carried to the two tubes of the Hopf link in Clifford
position (`Clasper.hopfTube`) through an explicit family of pairs of closed curves with frames.
This file contains the family and the elementary facts about it.

* `Clasper.hopfXi`: the affine map `(h, x + iy) ↦ (h + y, 1 + √2 - √2 x + 2hi)`, which carries
  the two core circles of the Hopf link to the curves `θ ↦ (0, 1 + 2e^{iθ})` and
  `θ ↦ (-2 sin θ, 1 + 2√2 - 2e^{iθ})`.
* `Clasper.hopfAngle`: the angle `θ` of the image of the point of parameter `t`.
* `Clasper.claspCore u b`, `Clasper.claspFrame₁ u b`, `Clasper.claspFrame₂ u b`: the curves and
  the frames; for `u = 0` they give the standard solid tori with the disc coordinate scaled by
  `20`, for `u = 1` the first-order part of the tubes of the Hopf link.

## Main results

* `Clasper.contDiff_claspCore`, `Clasper.contDiff_claspFrame₁`, `Clasper.contDiff_claspFrame₂`,
  `Clasper.claspCore_add_two_pi`, `Clasper.claspFrame₁_add_two_pi`: the curves and frames are
  smooth in both parameters and `2π`-periodic.
* `Clasper.claspCore_zero_add`: the family at `u = 0`.
* `Clasper.claspCore_eq_imp`: for `u` in `[0, 1]` the two curves are embedded and disjoint.
* `Clasper.claspFrame_independent`: for `u` in `[0, 1]` the velocity of each curve and its two
  frame vectors are linearly independent; the determinant is `2 + (3/4) u (1 - u) cos t cos 3t`
  for `b = false` and `2 (1 - u + u²) + (3/4) u (1 - u) cos t cos 3t` for `b = true`.
* `Clasper.contDiff_hopfAngle`, `Clasper.hopfAngle_add_two_pi`, `Clasper.hasDerivAt_hopfAngle`,
  `Clasper.deriv_hopfAngle_pos`, `Clasper.exp_hopfAngle`: the angle is smooth, advances by `2π`
  over a period, has the derivative `1/(√2 - cos t)`, and
  `e^{i hopfAngle t} = ((1 - √2 cos t) - i sin t)/(√2 - cos t)`.
* `Clasper.hopfXi_hopfTube_false_zero`, `Clasper.hopfXi_hopfTube_true_zero`,
  `Clasper.hasDerivAt_hopfXi_hopfTube_false`, `Clasper.hasDerivAt_hopfXi_hopfTube_true`: the
  cores of the tubes of the Hopf link and their derivatives across the cores, after the affine
  map, are the family at `u = 1`.
-/

open scoped ContDiff

noncomputable section

/-! ### Preliminaries on the unit circle and on the arc tangent -/

/-- The point `e^{it}` of the unit circle is `2π`-periodic in `t`. -/
theorem Complex.exp_ofReal_add_two_pi_mul_I (t : ℝ) :
    Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) = Complex.exp (t * Complex.I) := by
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The derivative of `t ↦ e^{it}`. -/
theorem Complex.hasDerivAt_exp_ofReal_mul_I (t : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I))
      (Complex.I * Complex.exp (t * Complex.I)) t := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).mul_const Complex.I
  have h2 := h1.cexp
  rwa [mul_comm] at h2

/-- Two real numbers with the same point `e^{it}` of the unit circle differ by a multiple of
`2π`. -/
theorem Complex.exists_int_of_exp_ofReal_mul_I_eq {s t : ℝ}
    (h : Complex.exp (s * Complex.I) = Complex.exp (t * Complex.I)) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have h1 : ((s - t : ℝ) : ℂ) = ((n * (2 * Real.pi) : ℝ) : ℂ) := by
    push_cast
    apply mul_right_cancel₀ Complex.I_ne_zero
    linear_combination hn
  exact_mod_cast h1

/-- The cosine of the sum of an angle and twice an arc tangent. -/
theorem Real.cos_add_two_mul_arctan (t q : ℝ) :
    Real.cos (t + 2 * Real.arctan q) =
      (Real.cos t * (1 - q ^ 2) - 2 * q * Real.sin t) / (1 + q ^ 2) := by
  have h0 : (0 : ℝ) < 1 + q ^ 2 := by positivity
  have hs : Real.sin (Real.arctan q) = q * Real.cos (Real.arctan q) := by
    have h := Real.tan_arctan q
    rw [Real.tan_eq_sin_div_cos, div_eq_iff (Real.cos_arctan_pos q).ne'] at h
    exact h
  have hc : Real.cos (Real.arctan q) ^ 2 * (1 + q ^ 2) = 1 := by
    rw [Real.cos_sq_arctan, one_div, inv_mul_cancel₀ h0.ne']
  rw [Real.cos_add, Real.cos_two_mul, Real.sin_two_mul, hs, eq_div_iff h0.ne']
  linear_combination 2 * (Real.cos t - q * Real.sin t) * hc

/-- The sine of the sum of an angle and twice an arc tangent. -/
theorem Real.sin_add_two_mul_arctan (t q : ℝ) :
    Real.sin (t + 2 * Real.arctan q) =
      (Real.sin t * (1 - q ^ 2) + 2 * q * Real.cos t) / (1 + q ^ 2) := by
  have h0 : (0 : ℝ) < 1 + q ^ 2 := by positivity
  have hs : Real.sin (Real.arctan q) = q * Real.cos (Real.arctan q) := by
    have h := Real.tan_arctan q
    rw [Real.tan_eq_sin_div_cos, div_eq_iff (Real.cos_arctan_pos q).ne'] at h
    exact h
  have hc : Real.cos (Real.arctan q) ^ 2 * (1 + q ^ 2) = 1 := by
    rw [Real.cos_sq_arctan, one_div, inv_mul_cancel₀ h0.ne']
  rw [Real.sin_add, Real.cos_two_mul, Real.sin_two_mul, hs, eq_div_iff h0.ne']
  linear_combination 2 * (Real.sin t + q * Real.cos t) * hc

namespace Clasper

/-- The affine map `(h, x + iy) ↦ (h + y, 1 + √2 - √2 x + 2hi)` of `ℝ × ℂ`. -/
def hopfXi (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1 + p.2.im, ⟨1 + Real.sqrt 2 - Real.sqrt 2 * p.2.re, 2 * p.1⟩)

/-- The angle `t + π + 2 arctan (a sin t / (1 - a cos t))` with `a = √2 - 1`: the point of
parameter `t` of the core circle of the Hopf link goes under `Clasper.hopfXi` to the point of
angle `hopfAngle t` of a circle of radius `2`. -/
def hopfAngle (t : ℝ) : ℝ :=
  t + Real.pi +
    2 * Real.arctan ((Real.sqrt 2 - 1) * Real.sin t / (1 - (Real.sqrt 2 - 1) * Real.cos t))

/-- The two curves of the family: for `b = false` the circle of radius `2` about `1` at the
height `-(1 - u) sin 3t / 4`; for `b = true` the circle of radius `2` about
`(1 - u) 21/5 + u (1 + 2√2)`, run through backwards from the opposite point, at the height
`-(1 - u) sin 3t / 4 - 2u sin t`. -/
def claspCore (u : ℝ) (b : Bool) (t : ℝ) : ℝ × ℂ :=
  if b then ((1 - u) * (-(Real.sin (3 * t) / 4)) - 2 * u * Real.sin t,
    (((1 - u) * (21 / 5) + u * (1 + 2 * Real.sqrt 2) : ℝ) : ℂ) -
      2 * Complex.exp (t * Complex.I))
  else ((1 - u) * (-(Real.sin (3 * t) / 4)), 1 + 2 * Complex.exp (t * Complex.I))

/-- The first vector of the frame along the curves of the family. -/
def claspFrame₁ (u : ℝ) (b : Bool) (t : ℝ) : ℝ × ℂ :=
  if b then (-(u * Real.sin t), -Complex.exp (t * Complex.I))
  else (0, Complex.exp (t * Complex.I))

/-- The second vector of the frame along the curves of the family; it does not depend on the
parameter of the curve. -/
def claspFrame₂ (u : ℝ) (b : Bool) (_t : ℝ) : ℝ × ℂ :=
  if b then (-(1 - u), (u : ℂ) * Complex.I) else (-1, -((u : ℂ) * Complex.I))

/-! ### Smoothness and period -/

/-- The curves of the family are smooth in the two parameters. -/
theorem contDiff_claspCore (b : Bool) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => claspCore p.1 b p.2 := by
  have hexp : ContDiff ℝ ∞ fun p : ℝ × ℝ => Complex.exp (p.2 * Complex.I) :=
    Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  have hsin3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.1) * (-(Real.sin (3 * p.2) / 4)) :=
    (contDiff_const.sub contDiff_fst).mul
      ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)).div_const 4).neg
  cases b
  · simp only [claspCore, Bool.false_eq_true, if_false]
    exact hsin3.prodMk (contDiff_const.add (contDiff_const.mul hexp))
  · simp only [claspCore, if_true]
    refine (hsin3.sub ((contDiff_const.mul contDiff_fst).mul
      (Real.contDiff_sin.comp contDiff_snd))).prodMk ?_
    refine (Complex.ofRealCLM.contDiff.comp ?_).sub (contDiff_const.mul hexp)
    exact ((contDiff_const.sub contDiff_fst).mul contDiff_const).add
      (contDiff_fst.mul contDiff_const)

/-- The first frame vector is smooth in the two parameters. -/
theorem contDiff_claspFrame₁ (b : Bool) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => claspFrame₁ p.1 b p.2 := by
  have hexp : ContDiff ℝ ∞ fun p : ℝ × ℝ => Complex.exp (p.2 * Complex.I) :=
    Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  cases b
  · simp only [claspFrame₁, Bool.false_eq_true, if_false]
    exact contDiff_const.prodMk hexp
  · simp only [claspFrame₁, if_true]
    exact (contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd)).neg.prodMk hexp.neg

/-- The second frame vector is smooth in the two parameters. -/
theorem contDiff_claspFrame₂ (b : Bool) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => claspFrame₂ p.1 b p.2 := by
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.I :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const
  cases b
  · simp only [claspFrame₂, Bool.false_eq_true, if_false]
    exact contDiff_const.prodMk hu.neg
  · simp only [claspFrame₂, if_true]
    exact (contDiff_const.sub contDiff_fst).neg.prodMk hu

/-- The curves of the family are `2π`-periodic. -/
theorem claspCore_add_two_pi (u : ℝ) (b : Bool) (t : ℝ) :
    claspCore u b (t + 2 * Real.pi) = claspCore u b t := by
  have h3 : Real.sin (3 * (t + 2 * Real.pi)) = Real.sin (3 * t) := by
    rw [show 3 * (t + 2 * Real.pi) = 3 * t + (3 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi]
  simp only [claspCore, Complex.exp_ofReal_add_two_pi_mul_I, h3, Real.sin_add_two_pi]

/-- The first frame vector is `2π`-periodic. -/
theorem claspFrame₁_add_two_pi (u : ℝ) (b : Bool) (t : ℝ) :
    claspFrame₁ u b (t + 2 * Real.pi) = claspFrame₁ u b t := by
  simp only [claspFrame₁, Complex.exp_ofReal_add_two_pi_mul_I, Real.sin_add_two_pi]

/-! ### The ends of the family -/

/-- At `u = 0` the curves and frames give the standard solid tori of an edge, with the disc
coordinate scaled by `20`. -/
theorem claspCore_zero_add (b : Bool) (t : ℝ) (w : ℂ) :
    claspCore 0 b t + w.re • claspFrame₁ 0 b t + w.im • claspFrame₂ 0 b t =
      (if b then stdFlip false (stdTube (t, 20 * w)) else stdTube (t, 20 * w)) := by
  have h20re : ((20 : ℂ) * w).re = 20 * w.re := by simp
  have h20im : ((20 : ℂ) * w).im = 20 * w.im := by simp
  cases b
  · simp only [claspCore, claspFrame₁, claspFrame₂, stdTube, Bool.false_eq_true, if_false,
      h20re, h20im]
    refine Prod.ext ?_ ?_
    · simp
      ring
    · simp
      ring
  · simp only [claspCore, claspFrame₁, claspFrame₂, stdTube, stdFlip, Bool.false_eq_true,
      if_false, if_true, h20re, h20im]
    refine Prod.ext ?_ ?_
    · simp
      ring
    · simp
      ring

/-! ### The curves are embedded and disjoint, the frames are transverse -/

/-- For every `u` in `[0, 1]` the two curves of the family are disjoint. -/
theorem claspCore_false_ne_true {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (s t : ℝ) :
    claspCore u false s ≠ claspCore u true t := by
  intro h
  obtain ⟨hu0, hu1⟩ := hu
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  simp only [claspCore, Bool.false_eq_true, if_false, if_true, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hre : 1 + 2 * Real.cos s =
      (1 - u) * (21 / 5) + u * (1 + 2 * Real.sqrt 2) - 2 * Real.cos t := by
    simpa [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re h2
  have him : 2 * Real.sin s = -(2 * Real.sin t) := by
    simpa [Complex.exp_ofReal_mul_I_im] using congrArg Complex.im h2
  rw [Real.sin_three_mul, Real.sin_three_mul] at h1
  have e1 := Real.cos_sq_add_sin_sq s
  have e2 := Real.cos_sq_add_sin_sq t
  generalize Real.sqrt 2 = r at hr2 hr0 hre
  generalize Real.sin s = S at h1 him e1
  generalize Real.cos s = C at hre e1
  generalize Real.sin t = S' at h1 him e2
  generalize Real.cos t = C' at hre e2
  -- the bounds `7/5 ≤ √2 ≤ 8/5`
  have hr7 : 7 / 5 ≤ r := by nlinarith
  have hr8 : r ≤ 8 / 5 := by nlinarith
  obtain rfl : S' = -S := by linarith
  -- the abscissa `κ` of the two candidate points
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (1 - u) * (4 / 5) + u * (r / 2) := ⟨_, rfl⟩
  have hr' : 0 ≤ 4 / 5 - r / 2 := by linarith
  have hκ1 : r / 2 ≤ κ := by nlinarith [mul_nonneg (sub_nonneg.2 hu1) hr']
  have hκ2 : κ ≤ 4 / 5 := by nlinarith [mul_nonneg hu0 hr']
  obtain rfl : C' = 2 * κ - C := by linarith
  have hC : C = κ := by
    have h0 : κ * (κ - C) = 0 := by linear_combination e2 / 4 - e1 / 4
    rcases mul_eq_zero.1 h0 with h0 | h0
    · linarith
    · linarith
  subst hC
  have hκsq1 : 1 / 2 ≤ C ^ 2 := by nlinarith
  have hκsq2 : C ^ 2 ≤ 16 / 25 := by nlinarith
  have hS : S * ((1 - u) * (3 - 4 * S ^ 2) / 2 + 2 * u) = 0 := by linear_combination -h1
  rcases mul_eq_zero.1 hS with hS | hS
  · rw [hS] at e1
    nlinarith
  · have h3 : 1 ≤ 3 - 4 * S ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hu1) (sub_nonneg.2 h3)]

/-- For every `u` in `[0, 1]` the two curves are embedded and disjoint: two of their points
agree only if they lie on the same curve at parameters that differ by a multiple of `2π`. -/
theorem claspCore_eq_imp {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) {b b' : Bool} {s t : ℝ}
    (h : claspCore u b s = claspCore u b' t) :
    b = b' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  cases b <;> cases b'
  · refine ⟨rfl, Complex.exists_int_of_exp_ofReal_mul_I_eq ?_⟩
    simp only [claspCore, Bool.false_eq_true, if_false, Prod.mk.injEq] at h
    linear_combination h.2 / 2
  · exact absurd h (claspCore_false_ne_true hu s t)
  · exact absurd h.symm (claspCore_false_ne_true hu t s)
  · refine ⟨rfl, Complex.exists_int_of_exp_ofReal_mul_I_eq ?_⟩
    simp only [claspCore, if_true, Prod.mk.injEq] at h
    linear_combination -h.2 / 2

/-- The velocity of the curves of the family. -/
theorem hasDerivAt_claspCore (u : ℝ) (b : Bool) (t : ℝ) :
    HasDerivAt (claspCore u b)
      (if b then ((1 - u) * (-(3 * Real.cos (3 * t) / 4)) - 2 * u * Real.cos t,
          -(2 * (Complex.I * Complex.exp (t * Complex.I))))
        else ((1 - u) * (-(3 * Real.cos (3 * t) / 4)),
          2 * (Complex.I * Complex.exp (t * Complex.I)))) t := by
  have hsin3 : HasDerivAt (fun t : ℝ => (1 - u) * (-(Real.sin (3 * t) / 4)))
      ((1 - u) * (-(3 * Real.cos (3 * t) / 4))) t := by
    have h1 : HasDerivAt (fun t : ℝ => Real.sin (3 * t)) (Real.cos (3 * t) * 3) t := by
      simpa using ((hasDerivAt_id t).const_mul 3).sin
    refine (((h1.div_const 4).neg).const_mul (1 - u)).congr_deriv ?_
    ring
  have hexp := Complex.hasDerivAt_exp_ofReal_mul_I t
  cases b
  · simp only [Bool.false_eq_true, if_false]
    have h2 := (hexp.const_mul 2).const_add 1
    exact (hsin3.prodMk h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
      simp [claspCore])
  · simp only [if_true]
    have h1 := hsin3.sub ((Real.hasDerivAt_sin t).const_mul (2 * u))
    have h2 := (hexp.const_mul 2).const_sub
      (((1 - u) * (21 / 5) + u * (1 + 2 * Real.sqrt 2) : ℝ) : ℂ)
    exact (h1.prodMk h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
      simp [claspCore])

/-- For every `u` in `[0, 1]` the velocity of each curve and the two vectors of its frame are
linearly independent. -/
theorem claspFrame_independent {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (b : Bool) (t : ℝ)
    {x y z : ℝ}
    (h : x • deriv (claspCore u b) t + y • claspFrame₁ u b t + z • claspFrame₂ u b t = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  rw [(hasDerivAt_claspCore u b t).deriv] at h
  obtain ⟨hu0, hu1⟩ := hu
  have e1 := Real.cos_sq_add_sin_sq t
  have hp : |Real.cos t * Real.cos (3 * t)| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
  obtain ⟨hp1, hp2⟩ := abs_le.1 hp
  have hq0 : 0 ≤ u * (1 - u) := mul_nonneg hu0 (sub_nonneg.2 hu1)
  have hq1 : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have hqp1 : -(1 / 4) ≤ u * (1 - u) * (Real.cos t * Real.cos (3 * t)) := by
    nlinarith [mul_nonneg hq0 (by linarith : 0 ≤ Real.cos t * Real.cos (3 * t) + 1)]
  cases b
  · simp only [claspFrame₁, claspFrame₂, Bool.false_eq_true, if_false] at h
    have hH : -(x * ((1 - u) * (3 * Real.cos (3 * t) / 4))) + -z = 0 := by
      simpa using congrArg Prod.fst h
    have hR : -(x * (2 * Real.sin t)) + y * Real.cos t = 0 := by
      simpa [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using
        congrArg (fun p : ℝ × ℂ => p.2.re) h
    have hI : x * (2 * Real.cos t) + y * Real.sin t + -(z * u) = 0 := by
      simpa [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using
        congrArg (fun p : ℝ × ℂ => p.2.im) h
    -- the determinant is `2 + (3/4) u (1 - u) cos t cos 3t`
    have hdet : x * (2 + 3 / 4 * (u * (1 - u) * (Real.cos t * Real.cos (3 * t)))) = 0 := by
      linear_combination Real.cos t * hI - Real.sin t * hR - u * Real.cos t * hH - 2 * x * e1
    have hx : x = 0 := by
      rcases mul_eq_zero.1 hdet with hx | hx
      · exact hx
      · linarith
    rw [hx] at hH hR hI
    have hz : z = 0 := by linarith
    rw [hz] at hI
    exact ⟨hx, by linear_combination Real.cos t * hR + Real.sin t * hI - y * e1, hz⟩
  · simp only [claspFrame₁, claspFrame₂, if_true] at h
    have hH : x * (-((1 - u) * (3 * Real.cos (3 * t) / 4)) - 2 * u * Real.cos t) +
        -(y * (u * Real.sin t)) + z * (u - 1) = 0 := by
      simpa using congrArg Prod.fst h
    have hR : x * (2 * Real.sin t) + -(y * Real.cos t) = 0 := by
      simpa [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using
        congrArg (fun p : ℝ × ℂ => p.2.re) h
    have hI : -(x * (2 * Real.cos t)) + -(y * Real.sin t) + z * u = 0 := by
      simpa [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using
        congrArg (fun p : ℝ × ℂ => p.2.im) h
    -- the determinant is `2 (1 - u + u²) + (3/4) u (1 - u) cos t cos 3t`
    have hdet : z * (3 / 8 * (u * (1 - u) * (Real.cos t * Real.cos (3 * t))) +
        (1 - u * (1 - u))) = 0 := by
      linear_combination -hH +
        ((-((1 - u) * (3 * Real.cos (3 * t) / 4)) - 2 * u * Real.cos t) / 2) *
          (Real.sin t * hR - Real.cos t * hI) +
        u * Real.sin t * (Real.cos t * hR + Real.sin t * hI) -
        (z * u ^ 2 + (-((1 - u) * (3 * Real.cos (3 * t) / 4)) - 2 * u * Real.cos t) * x -
          u * Real.sin t * y) * e1
    have hz : z = 0 := by
      rcases mul_eq_zero.1 hdet with hz | hz
      · exact hz
      · linarith
    rw [hz] at hI
    exact ⟨by linear_combination (Real.sin t * hR - Real.cos t * hI) / 2 - x * e1,
      by linear_combination -(Real.cos t * hR + Real.sin t * hI) - y * e1, hz⟩

/-! ### The angle -/

/-- The denominator `√2 - cos t` is positive. -/
theorem sqrt_two_sub_cos_pos (t : ℝ) : 0 < Real.sqrt 2 - Real.cos t := by
  linarith [Real.one_lt_sqrt_two, Real.cos_le_one t]

/-- The denominator `1 - (√2 - 1) cos t` in the definition of the angle is positive. -/
theorem hopfAngle_den_pos (t : ℝ) : 0 < 1 - (Real.sqrt 2 - 1) * Real.cos t := by
  have h1 := Real.one_lt_sqrt_two
  have h2 := Real.sqrt_two_lt_three_halves
  nlinarith [mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 (Real.cos_le_one t))]

/-- The angle is a smooth function of the parameter. -/
theorem contDiff_hopfAngle : ContDiff ℝ ∞ hopfAngle := by
  have hq : ContDiff ℝ ∞ fun t : ℝ =>
      (Real.sqrt 2 - 1) * Real.sin t / (1 - (Real.sqrt 2 - 1) * Real.cos t) :=
    (contDiff_const.mul Real.contDiff_sin).div
      (contDiff_const.sub (contDiff_const.mul Real.contDiff_cos)) fun t => (hopfAngle_den_pos t).ne'
  exact (contDiff_id.add contDiff_const).add (contDiff_const.mul (Real.contDiff_arctan.comp hq))

/-- The angle advances by `2π` over a period of the parameter. -/
theorem hopfAngle_add_two_pi (t : ℝ) : hopfAngle (t + 2 * Real.pi) = hopfAngle t + 2 * Real.pi := by
  simp only [hopfAngle, Real.sin_add_two_pi, Real.cos_add_two_pi]
  ring

/-- The derivative of the angle is `1/(√2 - cos t)`. -/
theorem hasDerivAt_hopfAngle (t : ℝ) :
    HasDerivAt hopfAngle (1 / (Real.sqrt 2 - Real.cos t)) t := by
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e1 := Real.cos_sq_add_sin_sq t
  have hD := hopfAngle_den_pos t
  have hE := sqrt_two_sub_cos_pos t
  have hq : HasDerivAt (fun t : ℝ =>
      (Real.sqrt 2 - 1) * Real.sin t / (1 - (Real.sqrt 2 - 1) * Real.cos t))
      (((Real.sqrt 2 - 1) * Real.cos t * (1 - (Real.sqrt 2 - 1) * Real.cos t) -
        (Real.sqrt 2 - 1) * Real.sin t * ((Real.sqrt 2 - 1) * Real.sin t)) /
        (1 - (Real.sqrt 2 - 1) * Real.cos t) ^ 2) t := by
    have hc := (Real.hasDerivAt_sin t).const_mul (Real.sqrt 2 - 1)
    have hd := ((Real.hasDerivAt_cos t).const_mul (Real.sqrt 2 - 1)).const_sub 1
    have := hc.div hd hD.ne'
    refine this.congr_deriv ?_
    ring
  have h := ((hasDerivAt_id t).add_const Real.pi).add (hq.arctan.const_mul 2)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => rfl)).congr_deriv ?_
  generalize Real.sqrt 2 = r at *
  generalize Real.cos t = C at *
  generalize Real.sin t = S at *
  have hN : 0 < (1 - (r - 1) * C) ^ 2 + ((r - 1) * S) ^ 2 := by positivity
  field_simp
  linear_combination (C * S ^ 2 + C ^ 2 - C ^ 2 * r + C ^ 3 + S ^ 2 - S ^ 2 * r) * hr2 +
    (1 + 3 * C - 2 * C * r - r) * e1

/-- The angle is strictly increasing: its derivative is positive. -/
theorem deriv_hopfAngle_pos (t : ℝ) : 0 < deriv hopfAngle t := by
  rw [(hasDerivAt_hopfAngle t).deriv]
  exact one_div_pos.2 (sqrt_two_sub_cos_pos t)

/-- The cosine of the angle. -/
theorem cos_hopfAngle (t : ℝ) :
    Real.cos (hopfAngle t) = (1 - Real.sqrt 2 * Real.cos t) / (Real.sqrt 2 - Real.cos t) := by
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e1 := Real.cos_sq_add_sin_sq t
  have hD := hopfAngle_den_pos t
  have hE := sqrt_two_sub_cos_pos t
  have h : hopfAngle t = t + 2 * Real.arctan ((Real.sqrt 2 - 1) * Real.sin t /
      (1 - (Real.sqrt 2 - 1) * Real.cos t)) + Real.pi := by
    unfold hopfAngle
    ring
  rw [h, Real.cos_add_pi, Real.cos_add_two_mul_arctan]
  generalize Real.sqrt 2 = r at *
  generalize Real.cos t = C at *
  generalize Real.sin t = S at *
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = 1 - (r - 1) * C := ⟨_, rfl⟩
  rw [← hDdef] at hD ⊢
  have hN : 0 < D ^ 2 + ((r - 1) * S) ^ 2 := by positivity
  field_simp
  subst hDdef
  linear_combination (-C ^ 2 + C ^ 2 * S ^ 2 + C ^ 4 + S ^ 2) * hr2 +
    (1 + 2 * C - 2 * C * r + 3 * C ^ 2 - 2 * C ^ 2 * r) * e1

/-- The sine of the angle. -/
theorem sin_hopfAngle (t : ℝ) :
    Real.sin (hopfAngle t) = -Real.sin t / (Real.sqrt 2 - Real.cos t) := by
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e1 := Real.cos_sq_add_sin_sq t
  have hD := hopfAngle_den_pos t
  have hE := sqrt_two_sub_cos_pos t
  have h : hopfAngle t = t + 2 * Real.arctan ((Real.sqrt 2 - 1) * Real.sin t /
      (1 - (Real.sqrt 2 - 1) * Real.cos t)) + Real.pi := by
    unfold hopfAngle
    ring
  rw [h, Real.sin_add_pi, Real.sin_add_two_mul_arctan]
  generalize Real.sqrt 2 = r at *
  generalize Real.cos t = C at *
  generalize Real.sin t = S at *
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = 1 - (r - 1) * C := ⟨_, rfl⟩
  rw [← hDdef] at hD ⊢
  have hN : 0 < D ^ 2 + ((r - 1) * S) ^ 2 := by positivity
  field_simp
  subst hDdef
  linear_combination
    (-C * S ^ 3 - C ^ 2 * S + C ^ 2 * S * r - C ^ 3 * S - S ^ 3 + S ^ 3 * r) * hr2 +
      (-3 * C * S + 2 * C * S * r - S + S * r) * e1

/-- The point of angle `hopfAngle t` of the unit circle. -/
theorem exp_hopfAngle (t : ℝ) :
    Complex.exp (hopfAngle t * Complex.I) =
      ((1 - Real.sqrt 2 * Real.cos t : ℝ) - Real.sin t * Complex.I) /
        ((Real.sqrt 2 - Real.cos t : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, cos_hopfAngle, Complex.div_ofReal_re]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, sub_zero]
  · rw [Complex.exp_ofReal_mul_I_im, sin_hopfAngle, Complex.div_ofReal_im]
    simp only [Complex.sub_im, Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, add_zero, zero_sub]


/-! ### The Clifford tubes to first order -/

/-- The affine map carries the core of the tube `b = false` to the curve `b = false` of the
family at `u = 1`, in the parameter `hopfAngle t`. -/
theorem hopfXi_hopfTube_false_zero (c t : ℝ) :
    hopfXi (hopfTube c false (t, 0)) = claspCore 1 false (hopfAngle t) := by
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hE := sqrt_two_sub_cos_pos t
  rw [hopfTube_false_zero]
  simp only [claspCore, hopfXi, Bool.false_eq_true, if_false]
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · simp only [Complex.div_ofReal_im, Complex.exp_ofReal_mul_I_im]
    ring
  · simp only [Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re, Complex.add_re, Complex.one_re,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, cos_hopfAngle]
    field_simp
    linear_combination hr2
  · simp only [Complex.exp_ofReal_mul_I_im, Complex.add_im, Complex.one_im, Complex.mul_im,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero, zero_add, sin_hopfAngle]

/-- The affine map carries the core of the tube `b = true`, run through backwards, to the curve
`b = true` of the family at `u = 1`, in the parameter `hopfAngle t`. -/
theorem hopfXi_hopfTube_true_zero (c t : ℝ) :
    hopfXi (hopfTube c true (-t, 0)) = claspCore 1 true (hopfAngle t) := by
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hE := sqrt_two_sub_cos_pos t
  rw [hopfTube_true, hopfTube_false_zero]
  simp only [claspCore, hopfXi, if_true, Real.cos_neg, Real.sin_neg]
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · simp only [Complex.neg_im, Complex.div_ofReal_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
      sin_hopfAngle]
    field_simp
    ring
  · simp only [Complex.neg_re, Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
      Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero, cos_hopfAngle]
    field_simp
    linear_combination (-5 : ℝ) * hr2
  · simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im, sin_hopfAngle]
    field_simp
    ring

/-- The affine map `Clasper.hopfXi` acts on velocities through its linear part
`(h, x + iy) ↦ (h + y, -√2 x + 2hi)`. -/
theorem hasDerivAt_hopfXi_comp {f : ℝ → ℝ × ℂ} {f' : ℝ × ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun ε => hopfXi (f ε))
      (f'.1 + f'.2.im, ⟨-(Real.sqrt 2 * f'.2.re), 2 * f'.1⟩) x := by
  have h1 : HasDerivAt (fun ε => (f ε).1) f'.1 x :=
    (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt x h
  have hre : HasDerivAt (fun ε => (f ε).2.re) f'.2.re x :=
    (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.comp_hasDerivAt x h
  have him : HasDerivAt (fun ε => (f ε).2.im) f'.2.im x :=
    (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.comp_hasDerivAt x h
  have ha : HasDerivAt (fun ε => 1 + Real.sqrt 2 - Real.sqrt 2 * (f ε).2.re)
      (-(Real.sqrt 2 * f'.2.re)) x :=
    (hre.const_mul (Real.sqrt 2)).const_sub (1 + Real.sqrt 2)
  have hb : HasDerivAt (fun ε => 2 * (f ε).1) (2 * f'.1) x := h1.const_mul 2
  have hc : HasDerivAt (fun ε => ((1 + Real.sqrt 2 - Real.sqrt 2 * (f ε).2.re : ℝ) : ℂ) +
      ((2 * (f ε).1 : ℝ) : ℂ) * Complex.I)
      (((-(Real.sqrt 2 * f'.2.re) : ℝ) : ℂ) + ((2 * f'.1 : ℝ) : ℂ) * Complex.I) x :=
    ha.ofReal_comp.add (hb.ofReal_comp.mul_const Complex.I)
  have h2 := (h1.add him).prodMk hc
  refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε => ?_)).congr_deriv ?_
  · simp only [hopfXi, Complex.mk_eq_add_mul_I, Pi.add_apply]
  · simp only [Complex.mk_eq_add_mul_I]

/-- To first order across its core, the tube `b = false` is given, after the affine map, by the
frame of the family at `u = 1` scaled by `2c/(√2 - cos t)`. -/
theorem hasDerivAt_hopfXi_hopfTube_false (c t : ℝ) (w : ℂ) :
    HasDerivAt (fun ε : ℝ => hopfXi (hopfTube c false (t, (ε : ℂ) * w)))
      ((2 * c / (Real.sqrt 2 - Real.cos t)) •
        (w.re • claspFrame₁ 1 false (hopfAngle t) + w.im • claspFrame₂ 1 false (hopfAngle t)))
      0 := by
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hE := sqrt_two_sub_cos_pos t
  refine (hasDerivAt_hopfXi_comp (hasDerivAt_hopfTube_false c t w)).congr_deriv ?_
  simp only [claspFrame₁, claspFrame₂, Bool.false_eq_true, if_false]
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Complex.smul_im,
    smul_eq_mul, Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.one_im, Complex.I_im,
    Complex.div_ofReal_im, Complex.exp_ofReal_mul_I_im]
    field_simp
    ring
  · simp only [Prod.smul_snd, Prod.snd_add, Complex.smul_re, smul_eq_mul, Complex.add_re,
    Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.I_re, Complex.I_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re,
    cos_hopfAngle]
    field_simp
    linear_combination (c * w.re) * hr2
  · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Complex.smul_im,
    smul_eq_mul, Complex.add_im, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, sin_hopfAngle]
    field_simp
    ring

/-- To first order across its core, the tube `b = true` with both coordinates reflected is
given, after the affine map, by the frame of the family at `u = 1` scaled by
`2c/(√2 - cos t)`. -/
theorem hasDerivAt_hopfXi_hopfTube_true (c t : ℝ) (w : ℂ) :
    HasDerivAt (fun ε : ℝ => hopfXi (hopfTube c true (-t, (ε : ℂ) * (starRingEnd ℂ) w)))
      ((2 * c / (Real.sqrt 2 - Real.cos t)) •
        (w.re • claspFrame₁ 1 true (hopfAngle t) + w.im • claspFrame₂ 1 true (hopfAngle t)))
      0 := by
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hE := sqrt_two_sub_cos_pos t
  have hJ : ∀ {f : ℝ → ℝ × ℂ} {f' : ℝ × ℂ}, HasDerivAt f f' 0 →
      HasDerivAt (fun ε => ((f ε).1, -(f ε).2)) (f'.1, -f'.2) 0 := fun hf =>
    ((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt 0 hf).prodMk
      ((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt 0 hf).neg
  have h := hasDerivAt_hopfXi_comp (hJ (hasDerivAt_hopfTube_false c (-t) ((starRingEnd ℂ) w)))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε => by
    rw [hopfTube_true])).congr_deriv ?_
  simp only [claspFrame₁, claspFrame₂, if_true]
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Complex.smul_im,
    smul_eq_mul, Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.one_im, Complex.I_im,
    Complex.div_ofReal_im, Complex.exp_ofReal_mul_I_im, Complex.conj_re, Complex.conj_im,
    Real.cos_neg, Real.sin_neg, sin_hopfAngle]
    field_simp
    ring
  · simp only [Prod.smul_snd, Prod.snd_add, Complex.smul_re, smul_eq_mul, Complex.add_re,
    Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.I_re, Complex.I_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re,
    Complex.conj_re, Complex.conj_im, Real.cos_neg, Real.sin_neg, cos_hopfAngle, sin_hopfAngle]
    field_simp
    linear_combination (-(c * w.re)) * hr2
  · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Complex.smul_im,
    smul_eq_mul, Complex.add_im, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, Complex.conj_re,
    Complex.conj_im, Real.cos_neg, Real.sin_neg, sin_hopfAngle]
    field_simp
    ring

end Clasper
