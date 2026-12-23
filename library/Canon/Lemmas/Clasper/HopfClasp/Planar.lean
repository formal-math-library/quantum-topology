/-
The planar family of the bridge between the two cores of the clasp: the angle and the radius
of the interpolation between the meridians of one core and the parallels of the other.
-/
import Canon.Lemmas.Clasper.HopfClasp.Calculus
import Canon.Lemmas.Analysis.SmoothReparam
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The planar family of the bridge of the clasp

The two cores of the clasp are the core `K₁` of `Clasper.stdTube` and its image `K₂` under the
half turn `Clasper.stdFlip false`.  The bridge (`Clasper.claspBridge`) is a family of planes
through the points of an arc of `K₁`, indexed by `τ`, the tangent of the angle along `K₁`; in
the plane of index `τ` it interpolates between the meridian circles of `K₁`, of small radius
`X / 20`, and the parallels of `K₂`, of radius `claspLen X`, both seen in the slanted
projection `x + i (y + h)`.  In polar coordinates about the point `claspPole τ` of `K₁` the
curve of parameter `X` is traced by the angle `claspPsi s X τ` and has the radial function
`claspRho X τ`.  This file defines these functions and proves what makes the bridge an
embedding:

* `Clasper.strictMono_claspPsi`: the angle increases with `s`, and it is periodic up to
  `2π` (`Clasper.claspPsi_add_int`);
* `Clasper.claspRho_strongMono`: the radius increases with `X` at a definite rate;
* `Clasper.contDiffAt_claspPsi`, `Clasper.contDiffAt_claspRho`: both are smooth.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open SmoothReparam (step contDiff_step step_of_le step_of_ge step_nonneg step_le_one
  monotone_step)

noncomputable section

namespace Clasper

/-! ### The planar family of the bridge -/

/-- The weight of the bridge: `0` for `X ≤ 3/2` and `1` for `X ≥ 5/2`. -/
def claspTheta (X : ℝ) : ℝ := step (3 / 2) (5 / 2) X

/-- The scale of the transverse coordinate of the bridge. -/
def claspMu (X : ℝ) : ℝ := X + claspTheta X * (5 / 2 - X)

/-- The radius of the parallel of the second core at the parameter `X`. -/
def claspLen (X : ℝ) : ℝ := 2 + (X - 4) / 100

/-- `√(1 + τ²)`. -/
def claspRt (τ : ℝ) : ℝ := Real.sqrt (1 + τ ^ 2)

/-- The slanted projection `x + i (y + h)` of the point of the first core at the angle
`arctan τ`. -/
def claspPole (τ : ℝ) : ℂ :=
  ⟨1 + 2 / claspRt τ, 2 * τ / claspRt τ - τ * (3 - τ ^ 2) / (4 * claspRt τ ^ 3)⟩

/-- The slanted projection of the meridian circle of the first core at the angle `arctan τ`,
traced by the angle `s`, up to scale. -/
def claspDirOne (τ s : ℝ) : ℂ := ⟨Real.cos s, τ * Real.cos s + claspRt τ * Real.sin s⟩

/-- The slanted projection of the centre of the parallels of the second core in the plane of
index `τ`, seen from the point of the first core. -/
def claspOffset (τ : ℝ) : ℂ := (⟨21 / 5, -τ / 40⟩ : ℂ) - claspPole τ

/-- The slanted projection of the parallel of the second core of radius `claspLen X` in the
plane of index `τ`, seen from the point of the first core and traced by the angle `s`. -/
def claspDirTwo (X τ s : ℝ) : ℂ :=
  claspOffset τ + (claspLen X : ℂ) * Complex.exp ((s : ℂ) * Complex.I)

/-- The angle by which the direction of `W` exceeds `s`, when `W e^{-is}` has positive real
part. -/
def argLift (W : ℂ) (s : ℝ) : ℝ :=
  Real.arctan ((W * Complex.exp (-((s : ℂ) * Complex.I))).im /
    (W * Complex.exp (-((s : ℂ) * Complex.I))).re)

theorem claspRt_pos (τ : ℝ) : 0 < claspRt τ := Real.sqrt_pos.2 (by positivity)

theorem claspRt_sq (τ : ℝ) : claspRt τ ^ 2 = 1 + τ ^ 2 := Real.sq_sqrt (by positivity)

theorem one_le_claspRt (τ : ℝ) : 1 ≤ claspRt τ := by
  rw [claspRt, Real.one_le_sqrt]
  nlinarith [sq_nonneg τ]

/-- A complex number `W` with `Re (W e^{-is}) > 0` points in the direction
`s + argLift W s`. -/
theorem exp_argLift {W : ℂ} {s : ℝ}
    (h : 0 < (W * Complex.exp (-((s : ℂ) * Complex.I))).re) :
    Complex.exp (((s + argLift W s : ℝ) : ℂ) * Complex.I) = W / (‖W‖ : ℂ) := by
  set z : ℂ := W * Complex.exp (-((s : ℂ) * Complex.I)) with hz
  have hnz : ‖z‖ = ‖W‖ := by
    rw [hz, norm_mul, Complex.norm_exp]
    simp
  have hW : W = z * Complex.exp ((s : ℂ) * Complex.I) := by
    rw [hz, mul_assoc, ← Complex.exp_add]
    simp
  have hzn : 0 < ‖z‖ := by
    rw [norm_pos_iff]
    intro h0
    rw [h0] at h
    simp at h
  have hsq : Real.sqrt (1 + (z.im / z.re) ^ 2) = ‖z‖ / z.re := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    have : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    field_simp
    nlinarith
  have hexp : Complex.exp (((argLift W s : ℝ) : ℂ) * Complex.I) = z / (‖z‖ : ℂ) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    unfold argLift
    rw [← hz, Real.cos_arctan, Real.sin_arctan, hsq]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.div_ofReal_re]
      field_simp
      ring
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.div_ofReal_im]
      field_simp
      ring
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, hexp, hnz, hW]
  ring

/-- The radial function of the slanted projection of the unit meridian circle of the first core
at the angle `arctan τ`: the distance from its centre in the direction `e`, up to the scale
`1/20`. -/
def claspRadOne (τ : ℝ) (e : ℂ) : ℝ :=
  1 / Real.sqrt (e.re ^ 2 + (τ * e.re - e.im) ^ 2 / (1 + τ ^ 2))

/-- The radial function of the slanted projection of the parallel of the second core: the
distance from the point of the first core to the circle of radius `claspLen X` about
`claspOffset τ` in the direction `e`. -/
def claspRadTwo (X τ : ℝ) (e : ℂ) : ℝ :=
  (claspOffset τ * conj e).re +
    Real.sqrt ((claspOffset τ * conj e).re ^ 2 + claspLen X ^ 2 - Complex.normSq (claspOffset τ))

theorem claspDirOne_ne_zero (τ s : ℝ) : claspDirOne τ s ≠ 0 := by
  intro h
  have h1 : Real.cos s = 0 := congrArg Complex.re h
  have h2 : τ * Real.cos s + claspRt τ * Real.sin s = 0 := congrArg Complex.im h
  rw [h1, mul_zero, zero_add] at h2
  have h3 : Real.sin s = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h (claspRt_pos τ).ne'
    · exact h
  have := Real.sin_sq_add_cos_sq s
  rw [h1, h3] at this
  norm_num at this

theorem normSq_claspDirOne (τ s : ℝ) : Complex.normSq (claspDirOne τ s) =
    Real.cos s ^ 2 + (τ * Real.cos s + claspRt τ * Real.sin s) ^ 2 := by
  rw [Complex.normSq_apply, claspDirOne]
  ring

/-- In the direction of the point of the meridian circle at the angle `s`, the radial function
is the distance of that point from the centre. -/
theorem claspRadOne_dirOne (τ s : ℝ) :
    claspRadOne τ (claspDirOne τ s / (‖claspDirOne τ s‖ : ℂ)) = ‖claspDirOne τ s‖ := by
  have hN : 0 < ‖claspDirOne τ s‖ := norm_pos_iff.2 (claspDirOne_ne_zero τ s)
  have hsq : ‖claspDirOne τ s‖ ^ 2 =
      Real.cos s ^ 2 + (τ * Real.cos s + claspRt τ * Real.sin s) ^ 2 := by
    rw [Complex.sq_norm, normSq_claspDirOne]
  set N := ‖claspDirOne τ s‖ with hNdef
  have hrt := claspRt_sq τ
  have hτ : (0 : ℝ) < 1 + τ ^ 2 := by positivity
  have hre : (claspDirOne τ s / (N : ℂ)).re = Real.cos s / N := by
    rw [Complex.div_ofReal_re]
    rfl
  have him : (claspDirOne τ s / (N : ℂ)).im = (τ * Real.cos s + claspRt τ * Real.sin s) / N := by
    rw [Complex.div_ofReal_im]
    rfl
  have key : (Real.cos s / N) ^ 2 + (τ * (Real.cos s / N) -
      (τ * Real.cos s + claspRt τ * Real.sin s) / N) ^ 2 / (1 + τ ^ 2) = (1 / N) ^ 2 := by
    have hcs := Real.sin_sq_add_cos_sq s
    field_simp
    nlinarith
  rw [claspRadOne, hre, him, key, Real.sqrt_sq (by positivity)]
  field_simp

/-- In the direction of the point `W = D + l e^{is}` of the circle of radius `l` about `D`,
seen from the origin inside the circle, the radial function is the norm of `W`. -/
theorem claspRadTwo_dirTwo {X τ : ℝ} (s : ℝ)
    (h : Complex.normSq (claspOffset τ) < claspLen X ^ 2) :
    claspRadTwo X τ (claspDirTwo X τ s / (‖claspDirTwo X τ s‖ : ℂ)) = ‖claspDirTwo X τ s‖ := by
  set D := claspOffset τ with hD
  set l := claspLen X with hl'
  set W := claspDirTwo X τ s with hW
  have hWD : Complex.normSq (W - D) = l ^ 2 := by
    have : W - D = (l : ℂ) * Complex.exp ((s : ℂ) * Complex.I) := by
      rw [hW, claspDirTwo]
      ring
    rw [this, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I]
    ring
  have hN0 : W ≠ 0 := by
    intro h0
    rw [h0, zero_sub, Complex.normSq_neg] at hWD
    linarith
  have hN : 0 < ‖W‖ := norm_pos_iff.2 hN0
  have hNsq : ‖W‖ ^ 2 = Complex.normSq W := Complex.sq_norm W
  have hexp : Complex.normSq (W - D) =
      Complex.normSq W + Complex.normSq D - 2 * (D * conj W).re := by
    rw [Complex.normSq_sub, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hg : (D * conj (W / (‖W‖ : ℂ))).re = (D * conj W).re / ‖W‖ := by
    rw [map_div₀, Complex.conj_ofReal, ← mul_div_assoc, Complex.div_ofReal_re]
  set N := ‖W‖ with hNdef
  set a := l ^ 2 - Complex.normSq D with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  have hgv : (D * conj W).re / N = (N ^ 2 - a) / (2 * N) := by
    field_simp
    rw [ha, hNsq]
    linarith
  have hsq : ((N ^ 2 - a) / (2 * N)) ^ 2 + l ^ 2 - Complex.normSq D =
      ((N ^ 2 + a) / (2 * N)) ^ 2 := by
    field_simp
    rw [ha]
    ring
  rw [claspRadTwo, hg, hgv, hsq, Real.sqrt_sq (by positivity)]
  field_simp
  ring

/-! ### Bounds -/

theorem mul_exp_neg_re (W : ℂ) (s : ℝ) :
    (W * Complex.exp (-((s : ℂ) * Complex.I))).re = W.re * Real.cos s + W.im * Real.sin s := by
  rw [← neg_mul, ← Complex.ofReal_neg, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  ring

theorem mul_exp_neg_im (W : ℂ) (s : ℝ) :
    (W * Complex.exp (-((s : ℂ) * Complex.I))).im = W.im * Real.cos s - W.re * Real.sin s := by
  rw [← neg_mul, ← Complex.ofReal_neg, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  ring

theorem claspRt_le {τ : ℝ} (hτ : |τ| ≤ 1 / 10) : claspRt τ ≤ 201 / 200 := by
  have h := claspRt_sq τ
  have h1 := one_le_claspRt τ
  have h2 : τ ^ 2 ≤ 1 / 100 := by
    have := abs_le.1 hτ
    nlinarith
  nlinarith

theorem claspDirOne_mul_exp_re {τ : ℝ} (hτ : |τ| ≤ 1 / 10) (s : ℝ) :
    9 / 10 ≤ (claspDirOne τ s * Complex.exp (-((s : ℂ) * Complex.I))).re := by
  rw [mul_exp_neg_re]
  show 9 / 10 ≤ Real.cos s * Real.cos s + (τ * Real.cos s + claspRt τ * Real.sin s) * Real.sin s
  have h1 := one_le_claspRt τ
  have hcs := Real.sin_sq_add_cos_sq s
  have ht := abs_le.1 hτ
  nlinarith [sq_nonneg (Real.cos s + Real.sin s), sq_nonneg (Real.cos s - Real.sin s),
    mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (Real.sin s))]

theorem claspPole_bounds {τ : ℝ} (hτ : |τ| ≤ 1 / 10) :
    299 / 100 ≤ (claspPole τ).re ∧ (claspPole τ).re ≤ 3 ∧ |(claspPole τ).im| ≤ 13 / 100 := by
  have h1 := one_le_claspRt τ
  have h2 := claspRt_le hτ
  have hpos := claspRt_pos τ
  have hsq := claspRt_sq τ
  have ht := abs_le.1 hτ
  have hinv1 : 1 / claspRt τ ≤ 1 := by rw [div_le_one hpos]; exact h1
  have hinv2 : 199 / 200 ≤ 1 / claspRt τ := by
    rw [le_div_iff₀ hpos]
    nlinarith
  have hre : (claspPole τ).re = 1 + 2 * (1 / claspRt τ) := by
    show 1 + 2 / claspRt τ = _
    ring
  have him : (claspPole τ).im =
      τ * (2 * (1 / claspRt τ) - (3 - τ ^ 2) / 4 * (1 / claspRt τ) ^ 3) := by
    show 2 * τ / claspRt τ - τ * (3 - τ ^ 2) / (4 * claspRt τ ^ 3) = _
    field_simp
  refine ⟨by rw [hre]; linarith, by rw [hre]; linarith, ?_⟩
  rw [him, abs_mul]
  have hτ2 : τ ^ 2 ≤ 1 / 100 := by nlinarith
  have hc3 : (1 / claspRt τ) ^ 3 ≤ 1 := pow_le_one₀ (by positivity) hinv1
  have hc3' : (199 / 200 : ℝ) ^ 3 ≤ (1 / claspRt τ) ^ 3 := pow_le_pow_left₀ (by norm_num) hinv2 3
  have hf : |2 * (1 / claspRt τ) - (3 - τ ^ 2) / 4 * (1 / claspRt τ) ^ 3| ≤ 13 / 10 := by
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg τ]
    · have : 0 ≤ τ ^ 2 * (1 / claspRt τ) ^ 3 := by positivity
      nlinarith
  calc |τ| * |2 * (1 / claspRt τ) - (3 - τ ^ 2) / 4 * (1 / claspRt τ) ^ 3|
      ≤ 1 / 10 * (13 / 10) := mul_le_mul hτ hf (abs_nonneg _) (by norm_num)
    _ = 13 / 100 := by norm_num

theorem claspOffset_bounds {τ : ℝ} (hτ : |τ| ≤ 1 / 10) :
    6 / 5 ≤ (claspOffset τ).re ∧ (claspOffset τ).re ≤ 121 / 100 ∧
      |(claspOffset τ).im| ≤ 27 / 200 := by
  obtain ⟨h1, h2, h3⟩ := claspPole_bounds hτ
  have hre : (claspOffset τ).re = 21 / 5 - (claspPole τ).re := rfl
  have him : (claspOffset τ).im = -τ / 40 - (claspPole τ).im := rfl
  have ht := abs_le.1 hτ
  have h3' := abs_le.1 h3
  refine ⟨by rw [hre]; linarith, by rw [hre]; linarith, ?_⟩
  rw [him, abs_le]
  constructor <;> linarith

theorem normSq_claspOffset_le {τ : ℝ} (hτ : |τ| ≤ 1 / 10) :
    Complex.normSq (claspOffset τ) ≤ 3 / 2 := by
  obtain ⟨h1, h2, h3⟩ := claspOffset_bounds hτ
  have h3' := abs_le.1 h3
  rw [Complex.normSq_apply]
  nlinarith

theorem claspLen_bounds {X : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ 11 / 2) :
    49 / 25 ≤ claspLen X ∧ claspLen X ≤ 403 / 200 := by
  unfold claspLen
  constructor <;> linarith

theorem normSq_claspOffset_lt {τ X : ℝ} (hτ : |τ| ≤ 1 / 10) (h0 : 0 ≤ X) (h1 : X ≤ 11 / 2) :
    Complex.normSq (claspOffset τ) < claspLen X ^ 2 := by
  have := normSq_claspOffset_le hτ
  obtain ⟨h2, -⟩ := claspLen_bounds h0 h1
  nlinarith

theorem claspDirTwo_mul_exp_re {τ X : ℝ} (hτ : |τ| ≤ 1 / 10) (h0 : 0 ≤ X) (h1 : X ≤ 11 / 2)
    (s : ℝ) : 7 / 10 ≤ (claspDirTwo X τ s * Complex.exp (-((s : ℂ) * Complex.I))).re := by
  rw [mul_exp_neg_re]
  have hre : (claspDirTwo X τ s).re = (claspOffset τ).re + claspLen X * Real.cos s := by
    rw [claspDirTwo, Complex.add_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : (claspDirTwo X τ s).im = (claspOffset τ).im + claspLen X * Real.sin s := by
    rw [claspDirTwo, Complex.add_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  rw [hre, him]
  have hD := normSq_claspOffset_le hτ
  rw [Complex.normSq_apply] at hD
  obtain ⟨hl, -⟩ := claspLen_bounds h0 h1
  have hcs := Real.sin_sq_add_cos_sq s
  have key : -(5 / 4) ≤ (claspOffset τ).re * Real.cos s + (claspOffset τ).im * Real.sin s := by
    by_contra hc
    rw [not_le] at hc
    nlinarith [sq_nonneg ((claspOffset τ).re * Real.sin s - (claspOffset τ).im * Real.cos s)]
  nlinarith

/-- The angle of the point of the bridge: it interpolates between the direction of the point of
the meridian circle of the first core and that of the point of the parallel of the second core
at the angle `s`. -/
def claspPsi (s X τ : ℝ) : ℝ :=
  s + (1 - claspTheta X) * argLift (claspDirOne τ s) s +
    claspTheta X * argLift (claspDirTwo X τ s) s

/-- The radial function of the bridge. -/
def claspRho (X τ ψ : ℝ) : ℝ :=
  (1 - claspTheta X) * (X / 20 * claspRadOne τ (Complex.exp ((ψ : ℂ) * Complex.I))) +
    claspTheta X * claspRadTwo X τ (Complex.exp ((ψ : ℂ) * Complex.I))

/-- Where the weight vanishes, the planar point of the bridge is the point of the meridian
circle. -/
theorem claspRho_mul_exp_of_theta_zero {s X τ : ℝ} (hθ : claspTheta X = 0)
    (hτ : |τ| ≤ 1 / 10) :
    (claspRho X τ (claspPsi s X τ) : ℂ) * Complex.exp ((claspPsi s X τ : ℂ) * Complex.I) =
      ((X / 20 : ℝ) : ℂ) * claspDirOne τ s := by
  have hpos : 0 < (claspDirOne τ s * Complex.exp (-((s : ℂ) * Complex.I))).re :=
    lt_of_lt_of_le (by norm_num) (claspDirOne_mul_exp_re hτ s)
  have hψ : claspPsi s X τ = s + argLift (claspDirOne τ s) s := by
    rw [claspPsi, hθ]
    ring
  have hN : (‖claspDirOne τ s‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (claspDirOne_ne_zero τ s))
  rw [claspRho, hθ, hψ, exp_argLift hpos, claspRadOne_dirOne]
  push_cast
  field_simp
  ring

/-- Where the weight is one, the planar point of the bridge is the point of the parallel of the
second core. -/
theorem claspRho_mul_exp_of_theta_one {s X τ : ℝ} (hθ : claspTheta X = 1)
    (hτ : |τ| ≤ 1 / 10) (h0 : 0 ≤ X) (h1 : X ≤ 11 / 2) :
    (claspRho X τ (claspPsi s X τ) : ℂ) * Complex.exp ((claspPsi s X τ : ℂ) * Complex.I) =
      claspDirTwo X τ s := by
  have hpos : 0 < (claspDirTwo X τ s * Complex.exp (-((s : ℂ) * Complex.I))).re :=
    lt_of_lt_of_le (by norm_num) (claspDirTwo_mul_exp_re hτ h0 h1 s)
  have hψ : claspPsi s X τ = s + argLift (claspDirTwo X τ s) s := by
    rw [claspPsi, hθ]
    ring
  have hW : claspDirTwo X τ s ≠ 0 := by
    intro h
    rw [h] at hpos
    simp at hpos
  have hN : (‖claspDirTwo X τ s‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hW)
  rw [claspRho, hθ, hψ, exp_argLift hpos, claspRadTwo_dirTwo s (normSq_claspOffset_lt hτ h0 h1)]
  push_cast
  field_simp
  ring

/-! ### The radial function of the bridge increases -/

theorem claspTheta_nonneg (X : ℝ) : 0 ≤ claspTheta X := step_nonneg _ _ _

theorem claspTheta_le_one (X : ℝ) : claspTheta X ≤ 1 := step_le_one _ _ _

theorem claspTheta_of_le {X : ℝ} (h : X ≤ 3 / 2) : claspTheta X = 0 :=
  step_of_le (by norm_num) h

theorem claspTheta_of_ge {X : ℝ} (h : 5 / 2 ≤ X) : claspTheta X = 1 :=
  step_of_ge (by norm_num) h

theorem monotone_claspTheta : Monotone claspTheta := monotone_step (by norm_num)

theorem claspRadOne_bounds {τ : ℝ} (hτ : |τ| ≤ 1 / 10) {e : ℂ} (he : ‖e‖ = 1) :
    7 / 10 ≤ claspRadOne τ e ∧ claspRadOne τ e ≤ 3 / 2 := by
  have hn : e.re ^ 2 + e.im ^ 2 = 1 := by
    have := Complex.sq_norm e
    rw [he, Complex.normSq_apply] at this
    nlinarith
  have hτ2 : τ ^ 2 ≤ 1 / 100 := by
    have := abs_le.1 hτ
    nlinarith
  have hpos : (0 : ℝ) < 1 + τ ^ 2 := by positivity
  set R := e.re ^ 2 + (τ * e.re - e.im) ^ 2 / (1 + τ ^ 2) with hR
  have hR1 : R ≤ 2 := by
    have h1 : (τ * e.re - e.im) ^ 2 / (1 + τ ^ 2) ≤ 1 := by
      rw [div_le_one hpos]
      nlinarith [sq_nonneg (e.re + τ * e.im)]
    have h2 : e.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg e.im]
    rw [hR]
    linarith
  have hR2 : 4 / 9 ≤ R := by
    have h1 : 1 / 2 ≤ (1 + τ ^ 2) * R := by
      rw [hR, mul_add, mul_div_cancel₀ _ hpos.ne']
      nlinarith [sq_nonneg (τ * e.re - e.im / 2), sq_nonneg e.re]
    nlinarith
  have hRpos : 0 < R := by linarith
  have hs1 : Real.sqrt R ≤ 10 / 7 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  have hs2 : 2 / 3 ≤ Real.sqrt R := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith
  have hs0 : 0 < Real.sqrt R := Real.sqrt_pos.2 hRpos
  rw [claspRadOne, ← hR]
  constructor
  · rw [le_div_iff₀ hs0]
    linarith
  · rw [div_le_iff₀ hs0]
    linarith

theorem offset_mul_conj_re_sq_le (τ : ℝ) {e : ℂ} (he : ‖e‖ = 1) :
    (claspOffset τ * conj e).re ^ 2 ≤ Complex.normSq (claspOffset τ) := by
  have hn : e.re ^ 2 + e.im ^ 2 = 1 := by
    have := Complex.sq_norm e
    rw [he, Complex.normSq_apply] at this
    nlinarith
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  nlinarith [sq_nonneg ((claspOffset τ).re * e.im - (claspOffset τ).im * e.re)]

theorem claspRadTwo_ge {τ X : ℝ} (hτ : |τ| ≤ 1 / 10) (h0 : 0 ≤ X) (h1 : X ≤ 11 / 2) {e : ℂ}
    (he : ‖e‖ = 1) : 1 / 2 ≤ claspRadTwo X τ e := by
  have hg := offset_mul_conj_re_sq_le τ he
  have hD := normSq_claspOffset_le hτ
  obtain ⟨hl, -⟩ := claspLen_bounds h0 h1
  set g := (claspOffset τ * conj e).re with hgdef
  have hg1 : -(5 / 4) ≤ g := by
    by_contra hc
    rw [not_le] at hc
    nlinarith
  have hsq : 1 / 2 - g ≤ Real.sqrt (g ^ 2 + claspLen X ^ 2 - Complex.normSq (claspOffset τ)) := by
    by_cases hc : 1 / 2 - g ≤ 0
    · exact hc.trans (Real.sqrt_nonneg _)
    · rw [not_le] at hc
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith
  rw [claspRadTwo, ← hgdef]
  linarith

theorem claspRadTwo_strongMono {τ : ℝ} (hτ : |τ| ≤ 1 / 10) {e : ℂ} (he : ‖e‖ = 1) {X Y : ℝ}
    (hX : X ∈ Set.Icc (0 : ℝ) (11 / 2)) (hY : Y ∈ Set.Icc (0 : ℝ) (11 / 2)) (hXY : X ≤ Y) :
    1 / 100 * (Y - X) ≤ claspRadTwo Y τ e - claspRadTwo X τ e := by
  have hg := offset_mul_conj_re_sq_le τ he
  have hDX := normSq_claspOffset_lt hτ hX.1 hX.2
  have hDY := normSq_claspOffset_lt hτ hY.1 hY.2
  obtain ⟨hlX, -⟩ := claspLen_bounds hX.1 hX.2
  obtain ⟨hlY, -⟩ := claspLen_bounds hY.1 hY.2
  set g := (claspOffset τ * conj e).re with hgdef
  set a := Real.sqrt (g ^ 2 + claspLen X ^ 2 - Complex.normSq (claspOffset τ)) with ha
  set b := Real.sqrt (g ^ 2 + claspLen Y ^ 2 - Complex.normSq (claspOffset τ)) with hb
  have hasq : a ^ 2 = g ^ 2 + claspLen X ^ 2 - Complex.normSq (claspOffset τ) :=
    Real.sq_sqrt (by nlinarith [sq_nonneg g])
  have hbsq : b ^ 2 = g ^ 2 + claspLen Y ^ 2 - Complex.normSq (claspOffset τ) :=
    Real.sq_sqrt (by nlinarith [sq_nonneg g])
  have ha0 : 0 < a := Real.sqrt_pos.2 (by nlinarith [sq_nonneg g])
  have hb0 : 0 < b := Real.sqrt_pos.2 (by nlinarith [sq_nonneg g])
  have haX : a ≤ claspLen X := by
    rw [ha, Real.sqrt_le_left (by linarith)]
    linarith
  have hbY : b ≤ claspLen Y := by
    rw [hb, Real.sqrt_le_left (by linarith)]
    linarith
  have hl : claspLen Y - claspLen X = 1 / 100 * (Y - X) := by
    unfold claspLen
    ring
  have hlXY : claspLen X ≤ claspLen Y := by
    have := sub_nonneg.2 hXY
    linarith
  have key : claspLen Y - claspLen X ≤ b - a := by
    have h1 : (b - a) * (b + a) = (claspLen Y - claspLen X) * (claspLen Y + claspLen X) := by
      nlinarith
    by_contra hc
    rw [not_le] at hc
    have h2 : (b - a) * (b + a) < (claspLen Y - claspLen X) * (claspLen Y + claspLen X) := by
      have h3 : 0 ≤ claspLen Y - claspLen X := sub_nonneg.2 hlXY
      nlinarith
    linarith
  rw [claspRadTwo, claspRadTwo, ← hgdef, ← ha, ← hb]
  linarith

theorem norm_exp_ofReal_mul_I' (ψ : ℝ) : ‖Complex.exp ((ψ : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I ψ

/-- The radial function of the bridge increases with `X` at rate at least `1/100`. -/
theorem claspRho_strongMono {τ : ℝ} (hτ : |τ| ≤ 1 / 10) (ψ : ℝ) {X Y : ℝ}
    (hX : X ∈ Set.Icc (0 : ℝ) (11 / 2)) (hY : Y ∈ Set.Icc (0 : ℝ) (11 / 2)) (hXY : X ≤ Y) :
    1 / 100 * (Y - X) ≤ claspRho Y τ ψ - claspRho X τ ψ := by
  set e := Complex.exp ((ψ : ℂ) * Complex.I) with he
  have hen : ‖e‖ = 1 := norm_exp_ofReal_mul_I' ψ
  obtain ⟨hE1, hE2⟩ := claspRadOne_bounds hτ hen
  have key := interp_strongMono (S := Set.Icc (0 : ℝ) (11 / 2)) (θ := claspTheta)
    (f₀ := fun X => X / 20 * claspRadOne τ e) (f₁ := fun X => claspRadTwo X τ e)
    (a := 3 / 2) (b := 5 / 2) (m := 1 / 100) (by norm_num) (by constructor <;> norm_num)
    monotone_claspTheta claspTheta_nonneg claspTheta_le_one (fun x => claspTheta_of_le)
    (fun x => claspTheta_of_ge)
    (fun x _ y _ hxy => by
      have : y / 20 * claspRadOne τ e - x / 20 * claspRadOne τ e =
          (y - x) * (claspRadOne τ e / 20) := by ring
      rw [this]
      nlinarith [sub_nonneg.2 hxy])
    (fun x hx y hy hxy => claspRadTwo_strongMono hτ hen hx hy hxy)
    (fun x hx _ hx2 => by
      have h2 := claspRadTwo_ge hτ hx.1 hx.2 hen
      have : x / 20 * claspRadOne τ e ≤ 5 / 2 / 20 * (3 / 2) :=
        mul_le_mul (by linarith) hE2 (by linarith) (by norm_num)
      show x / 20 * claspRadOne τ e ≤ claspRadTwo x τ e
      linarith) hX hY hXY
  have e1 : ∀ Z, claspRho Z τ ψ = Z / 20 * claspRadOne τ e +
      claspTheta Z * (claspRadTwo Z τ e - Z / 20 * claspRadOne τ e) := by
    intro Z
    rw [claspRho, ← he]
    ring
  rw [e1 Y, e1 X]
  exact key

/-- The radial function of the bridge is positive. -/
theorem claspRho_pos {τ : ℝ} (hτ : |τ| ≤ 1 / 10) (ψ : ℝ) {X : ℝ} (h0 : 0 < X)
    (h1 : X ≤ 11 / 2) : 0 < claspRho X τ ψ := by
  set e := Complex.exp ((ψ : ℂ) * Complex.I) with he
  have hen : ‖e‖ = 1 := norm_exp_ofReal_mul_I' ψ
  obtain ⟨hE1, -⟩ := claspRadOne_bounds hτ hen
  have h2 := claspRadTwo_ge hτ h0.le h1 hen
  have hθ0 := claspTheta_nonneg X
  have hθ1 := claspTheta_le_one X
  have h3 : 0 < X / 20 * claspRadOne τ e := by positivity
  rw [claspRho, ← he]
  rcases eq_or_lt_of_le hθ0 with h | h
  · rw [← h]
    simpa using h3
  · have : 0 ≤ (1 - claspTheta X) * (X / 20 * claspRadOne τ e) :=
      mul_nonneg (by linarith) h3.le
    have : 0 < claspTheta X * claspRadTwo X τ e := by positivity
    linarith

/-! ### The angle of the bridge increases -/

/-- The derivative of the direction angle `s + argLift (W s) s` of a moving point `W s` is
`(W × W') / |W|²`. -/
theorem hasDerivAt_add_argLift {W : ℝ → ℂ} {W' : ℂ} {s : ℝ} (hW : HasDerivAt W W' s)
    (hpos : 0 < (W s * Complex.exp (-((s : ℂ) * Complex.I))).re) :
    HasDerivAt (fun t => t + argLift (W t) t)
      (((W s).re * W'.im - (W s).im * W'.re) / Complex.normSq (W s)) s := by
  have hre : HasDerivAt (fun t => (W t).re) W'.re s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hW
  have him : HasDerivAt (fun t => (W t).im) W'.im s :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hW
  have hcos := Real.hasDerivAt_cos s
  have hsin := Real.hasDerivAt_sin s
  have ha := (hre.mul hcos).add (him.mul hsin)
  have hb := (him.mul hcos).sub (hre.mul hsin)
  have hfun : (fun t => t + argLift (W t) t) = fun t => t +
      Real.arctan (((W t).im * Real.cos t - (W t).re * Real.sin t) /
        ((W t).re * Real.cos t + (W t).im * Real.sin t)) := by
    funext t
    rw [argLift, mul_exp_neg_re, mul_exp_neg_im]
  rw [mul_exp_neg_re] at hpos
  have hd := (hasDerivAt_id s).add ((hb.div ha hpos.ne').arctan)
  rw [hfun]
  have hcs := Real.sin_sq_add_cos_sq s
  set a := (W s).re * Real.cos s + (W s).im * Real.sin s with hadef
  set b := (W s).im * Real.cos s - (W s).re * Real.sin s with hbdef
  have hab : a ^ 2 + b ^ 2 = Complex.normSq (W s) := by
    rw [Complex.normSq_apply, hadef, hbdef]
    nlinarith
  have hn : 0 < Complex.normSq (W s) := by
    rw [← hab]
    positivity
  have h1 : (1 : ℝ) + (b / a) ^ 2 = Complex.normSq (W s) / a ^ 2 := by
    rw [← hab]
    field_simp
  refine HasDerivAt.congr_deriv (f' := 1 + 1 / (1 + (b / a) ^ 2) *
    (((W'.im * Real.cos s + (W s).im * -Real.sin s - (W'.re * Real.sin s + (W s).re * Real.cos s)) *
      a - b * (W'.re * Real.cos s + (W s).re * -Real.sin s + (W'.im * Real.sin s +
        (W s).im * Real.cos s))) / a ^ 2)) hd ?_
  have key : (W'.im * Real.cos s + (W s).im * -Real.sin s - (W'.re * Real.sin s +
      (W s).re * Real.cos s)) * a - b * (W'.re * Real.cos s + (W s).re * -Real.sin s +
      (W'.im * Real.sin s + (W s).im * Real.cos s)) =
      ((W s).re * W'.im - (W s).im * W'.re) - Complex.normSq (W s) := by
    rw [← hab, hadef, hbdef]
    linear_combination ((W s).re * W'.im - (W s).im * W'.re) * hcs
  rw [h1, key]
  field_simp
  ring

theorem hasDerivAt_claspDirOne (τ s : ℝ) :
    HasDerivAt (claspDirOne τ) ⟨-Real.sin s, τ * -Real.sin s + claspRt τ * Real.cos s⟩ s := by
  have h1 : HasDerivAt (fun s : ℝ => ((Real.cos s : ℝ) : ℂ)) ((-Real.sin s : ℝ) : ℂ) s :=
    (Real.hasDerivAt_cos s).ofReal_comp
  have h2 : HasDerivAt (fun s : ℝ => ((τ * Real.cos s + claspRt τ * Real.sin s : ℝ) : ℂ))
      ((τ * -Real.sin s + claspRt τ * Real.cos s : ℝ) : ℂ) s :=
    (((Real.hasDerivAt_cos s).const_mul τ).add ((Real.hasDerivAt_sin s).const_mul _)).ofReal_comp
  have h := h1.add (h2.mul_const Complex.I)
  have e1 : claspDirOne τ = fun s : ℝ => ((Real.cos s : ℝ) : ℂ) +
      ((τ * Real.cos s + claspRt τ * Real.sin s : ℝ) : ℂ) * Complex.I := by
    funext s
    rw [claspDirOne, Complex.mk_eq_add_mul_I]
  rw [e1, Complex.mk_eq_add_mul_I]
  exact h

theorem hasDerivAt_claspDirTwo (X τ s : ℝ) :
    HasDerivAt (claspDirTwo X τ) ⟨claspLen X * -Real.sin s, claspLen X * Real.cos s⟩ s := by
  have h1 : HasDerivAt (fun s : ℝ => ((claspLen X * Real.cos s : ℝ) : ℂ))
      ((claspLen X * -Real.sin s : ℝ) : ℂ) s :=
    ((Real.hasDerivAt_cos s).const_mul _).ofReal_comp
  have h2 : HasDerivAt (fun s : ℝ => ((claspLen X * Real.sin s : ℝ) : ℂ))
      ((claspLen X * Real.cos s : ℝ) : ℂ) s :=
    ((Real.hasDerivAt_sin s).const_mul _).ofReal_comp
  have h := (h1.add (h2.mul_const Complex.I)).const_add (claspOffset τ)
  have e1 : claspDirTwo X τ = fun s : ℝ => claspOffset τ + (((claspLen X * Real.cos s : ℝ) : ℂ) +
      ((claspLen X * Real.sin s : ℝ) : ℂ) * Complex.I) := by
    funext s
    rw [claspDirTwo, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  rw [e1, Complex.mk_eq_add_mul_I]
  exact h

/-- The angle of the bridge has a positive derivative in `s`. -/
theorem exists_hasDerivAt_claspPsi {X τ : ℝ} (hτ : |τ| ≤ 1 / 10) (h0 : 0 ≤ X) (h1 : X ≤ 11 / 2)
    (s : ℝ) : ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun s => claspPsi s X τ) d s := by
  have hp1 : 0 < (claspDirOne τ s * Complex.exp (-((s : ℂ) * Complex.I))).re :=
    lt_of_lt_of_le (by norm_num) (claspDirOne_mul_exp_re hτ s)
  have hp2 : 0 < (claspDirTwo X τ s * Complex.exp (-((s : ℂ) * Complex.I))).re :=
    lt_of_lt_of_le (by norm_num) (claspDirTwo_mul_exp_re hτ h0 h1 s)
  have d1 := hasDerivAt_add_argLift (hasDerivAt_claspDirOne τ s) hp1
  have d2 := hasDerivAt_add_argLift (hasDerivAt_claspDirTwo X τ s) hp2
  have hθ0 := claspTheta_nonneg X
  have hθ1 := claspTheta_le_one X
  have hn1 : 0 < Complex.normSq (claspDirOne τ s) :=
    Complex.normSq_pos.2 (claspDirOne_ne_zero τ s)
  have hn2 : 0 < Complex.normSq (claspDirTwo X τ s) := by
    refine Complex.normSq_pos.2 fun h => ?_
    rw [h, zero_mul] at hp2
    simp at hp2
  have hl := (claspLen_bounds h0 h1).1
  have e1 : (claspDirOne τ s).re * (τ * -Real.sin s + claspRt τ * Real.cos s) -
      (claspDirOne τ s).im * -Real.sin s = claspRt τ := by
    show Real.cos s * (τ * -Real.sin s + claspRt τ * Real.cos s) -
      (τ * Real.cos s + claspRt τ * Real.sin s) * -Real.sin s = claspRt τ
    linear_combination claspRt τ * Real.sin_sq_add_cos_sq s
  have e2 : (claspDirTwo X τ s).re * (claspLen X * Real.cos s) -
      (claspDirTwo X τ s).im * (claspLen X * -Real.sin s) =
      claspLen X * (claspDirTwo X τ s * Complex.exp (-((s : ℂ) * Complex.I))).re := by
    rw [mul_exp_neg_re]
    ring
  have hd1 : 0 < claspRt τ / Complex.normSq (claspDirOne τ s) := div_pos (claspRt_pos τ) hn1
  have hd2 : 0 < claspLen X * (claspDirTwo X τ s * Complex.exp (-((s : ℂ) * Complex.I))).re /
      Complex.normSq (claspDirTwo X τ s) := div_pos (mul_pos (by linarith) hp2) hn2
  refine ⟨(1 - claspTheta X) * (claspRt τ / Complex.normSq (claspDirOne τ s)) +
    claspTheta X * (claspLen X * (claspDirTwo X τ s * Complex.exp (-((s : ℂ) * Complex.I))).re /
      Complex.normSq (claspDirTwo X τ s)), ?_, ?_⟩
  · rcases eq_or_lt_of_le hθ0 with h | h
    · rw [← h]
      simpa using hd1
    · have := mul_pos h hd2
      have := mul_nonneg (sub_nonneg.2 hθ1) hd1.le
      linarith
  · have hsum := (d1.const_mul (1 - claspTheta X)).add (d2.const_mul (claspTheta X))
    rw [e1, e2] at hsum
    refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [claspPsi, Pi.add_apply]
    ring

/-- The angle of the bridge increases strictly with `s`. -/
theorem strictMono_claspPsi {X τ : ℝ} (hτ : |τ| ≤ 1 / 10) (h0 : 0 ≤ X) (h1 : X ≤ 11 / 2) :
    StrictMono fun s => claspPsi s X τ := by
  refine strictMono_of_deriv_pos fun s => ?_
  obtain ⟨d, hd, h⟩ := exists_hasDerivAt_claspPsi hτ h0 h1 s
  rw [h.deriv]
  exact hd

theorem claspDirOne_add_int (τ s : ℝ) (n : ℤ) :
    claspDirOne τ (s + n * (2 * Real.pi)) = claspDirOne τ s := by
  simp only [claspDirOne, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem exp_add_int_mul_two_pi (s : ℝ) (n : ℤ) :
    Complex.exp (((s + n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((s : ℂ) * Complex.I) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨n, by push_cast; ring⟩

theorem exp_neg_add_int_mul_two_pi (s : ℝ) (n : ℤ) :
    Complex.exp (-(((s + n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (-((s : ℂ) * Complex.I)) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-n, by push_cast; ring⟩

theorem claspDirTwo_add_int (X τ s : ℝ) (n : ℤ) :
    claspDirTwo X τ (s + n * (2 * Real.pi)) = claspDirTwo X τ s := by
  simp only [claspDirTwo, exp_add_int_mul_two_pi]

/-- The angle of the bridge turns once when `s` does. -/
theorem claspPsi_add_int (s X τ : ℝ) (n : ℤ) :
    claspPsi (s + n * (2 * Real.pi)) X τ = claspPsi s X τ + n * (2 * Real.pi) := by
  simp only [claspPsi, argLift, claspDirOne_add_int, claspDirTwo_add_int,
    exp_neg_add_int_mul_two_pi]
  ring

/-- The radial function of the bridge is periodic in the angle. -/
theorem claspRho_add_int (X τ ψ : ℝ) (n : ℤ) :
    claspRho X τ (ψ + n * (2 * Real.pi)) = claspRho X τ ψ := by
  simp only [claspRho, exp_add_int_mul_two_pi]

/-! ### Smoothness of the planar functions of the bridge -/

section Smooth

attribute [local fun_prop] contDiff_complex_re contDiff_complex_im contDiff_complex_ofReal
  contDiff_complex_conj contDiff_complex_exp Real.contDiff_sin Real.contDiff_cos
  Real.contDiff_arctan contDiff_step ContDiffAt.sqrt

variable {p : ℝ × ℂ} {X τ s : ℝ × ℂ → ℝ} {W e : ℝ × ℂ → ℂ}

theorem contDiffAt_claspTheta (hX : ContDiffAt ℝ ∞ X p) :
    ContDiffAt ℝ ∞ (fun y => claspTheta (X y)) p := by
  unfold claspTheta
  fun_prop

theorem contDiffAt_claspMu (hX : ContDiffAt ℝ ∞ X p) :
    ContDiffAt ℝ ∞ (fun y => claspMu (X y)) p := by
  unfold claspMu claspTheta
  fun_prop

theorem contDiffAt_claspLen (hX : ContDiffAt ℝ ∞ X p) :
    ContDiffAt ℝ ∞ (fun y => claspLen (X y)) p := by
  unfold claspLen
  fun_prop

theorem contDiffAt_claspRt (hτ : ContDiffAt ℝ ∞ τ p) :
    ContDiffAt ℝ ∞ (fun y => claspRt (τ y)) p := by
  unfold claspRt
  fun_prop (disch := positivity)

theorem contDiffAt_claspPole (hτ : ContDiffAt ℝ ∞ τ p) :
    ContDiffAt ℝ ∞ (fun y => claspPole (τ y)) p := by
  have h := contDiffAt_claspRt hτ
  have e1 : (fun y => claspPole (τ y)) = fun y => ((1 + 2 / claspRt (τ y) : ℝ) : ℂ) +
      ((2 * τ y / claspRt (τ y) - τ y * (3 - τ y ^ 2) / (4 * claspRt (τ y) ^ 3) : ℝ) : ℂ) *
        Complex.I := by
    funext y
    rw [claspPole, Complex.mk_eq_add_mul_I]
  rw [e1]
  have h0 : claspRt (τ p) ≠ 0 := (claspRt_pos _).ne'
  have h1 : 4 * claspRt (τ p) ^ 3 ≠ 0 := by positivity
  fun_prop (disch := assumption)

theorem contDiffAt_claspDirOne (hτ : ContDiffAt ℝ ∞ τ p) (hs : ContDiffAt ℝ ∞ s p) :
    ContDiffAt ℝ ∞ (fun y => claspDirOne (τ y) (s y)) p := by
  have h := contDiffAt_claspRt hτ
  have e1 : (fun y => claspDirOne (τ y) (s y)) = fun y => ((Real.cos (s y) : ℝ) : ℂ) +
      ((τ y * Real.cos (s y) + claspRt (τ y) * Real.sin (s y) : ℝ) : ℂ) * Complex.I := by
    funext y
    rw [claspDirOne, Complex.mk_eq_add_mul_I]
  rw [e1]
  fun_prop

theorem contDiffAt_claspOffset (hτ : ContDiffAt ℝ ∞ τ p) :
    ContDiffAt ℝ ∞ (fun y => claspOffset (τ y)) p := by
  have h := contDiffAt_claspPole hτ
  have e1 : (fun y => claspOffset (τ y)) = fun y => (((21 / 5 : ℝ) : ℂ) +
      ((-τ y / 40 : ℝ) : ℂ) * Complex.I) - claspPole (τ y) := by
    funext y
    rw [claspOffset, Complex.mk_eq_add_mul_I]
  rw [e1]
  fun_prop

attribute [local fun_prop] contDiffAt_claspTheta contDiffAt_claspMu contDiffAt_claspLen
  contDiffAt_claspRt contDiffAt_claspPole contDiffAt_claspDirOne contDiffAt_claspOffset

theorem contDiffAt_claspDirTwo (hX : ContDiffAt ℝ ∞ X p) (hτ : ContDiffAt ℝ ∞ τ p)
    (hs : ContDiffAt ℝ ∞ s p) : ContDiffAt ℝ ∞ (fun y => claspDirTwo (X y) (τ y) (s y)) p := by
  unfold claspDirTwo
  fun_prop

theorem contDiffAt_argLift (hW : ContDiffAt ℝ ∞ W p) (hs : ContDiffAt ℝ ∞ s p)
    (h : (W p * Complex.exp (-((s p : ℂ) * Complex.I))).re ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => argLift (W y) (s y)) p := by
  unfold argLift
  fun_prop (disch := assumption)

theorem claspRadOne_radicand_pos (τ : ℝ) {e : ℂ} (he : ‖e‖ = 1) :
    0 < e.re ^ 2 + (τ * e.re - e.im) ^ 2 / (1 + τ ^ 2) := by
  have hn : e.re ^ 2 + e.im ^ 2 = 1 := by
    have := Complex.sq_norm e
    rw [he, Complex.normSq_apply] at this
    nlinarith
  have hpos : (0 : ℝ) < 1 + τ ^ 2 := by positivity
  rcases eq_or_ne e.re 0 with h | h
  · have h2 : 0 < (τ * e.re - e.im) ^ 2 := by
      rw [h] at hn ⊢
      nlinarith
    have := div_pos h2 hpos
    positivity
  · have h1 : 0 < e.re ^ 2 := by positivity
    have h2 : 0 ≤ (τ * e.re - e.im) ^ 2 / (1 + τ ^ 2) := by positivity
    linarith

theorem contDiffAt_claspRadOne (hτ : ContDiffAt ℝ ∞ τ p) (he : ContDiffAt ℝ ∞ e p)
    (h : ‖e p‖ = 1) : ContDiffAt ℝ ∞ (fun y => claspRadOne (τ y) (e y)) p := by
  have h1 := (claspRadOne_radicand_pos (τ p) h).ne'
  have h2 : Real.sqrt ((e p).re ^ 2 + (τ p * (e p).re - (e p).im) ^ 2 / (1 + τ p ^ 2)) ≠ 0 :=
    (Real.sqrt_pos.2 (claspRadOne_radicand_pos (τ p) h)).ne'
  have h3 : 1 + τ p ^ 2 ≠ 0 := by positivity
  unfold claspRadOne
  fun_prop (disch := assumption)

theorem claspRadTwo_radicand_pos {X τ : ℝ} (hτ : |τ| ≤ 1 / 10) (h0 : 0 ≤ X) (h1 : X ≤ 11 / 2)
    (e : ℂ) :
    0 < (claspOffset τ * conj e).re ^ 2 + claspLen X ^ 2 - Complex.normSq (claspOffset τ) := by
  have := normSq_claspOffset_lt hτ h0 h1
  nlinarith [sq_nonneg (claspOffset τ * conj e).re]

/-- The distance from the origin to the circle of radius `L` about `W` in the direction `e`
depends smoothly on `W`, `L` and `e`, where the radicand does not vanish. -/
theorem contDiffAt_re_add_sqrt {L : ℝ × ℂ → ℝ} (hW : ContDiffAt ℝ ∞ W p)
    (hL : ContDiffAt ℝ ∞ L p) (he : ContDiffAt ℝ ∞ e p)
    (h : (W p * conj (e p)).re ^ 2 + L p ^ 2 -
      ((W p).re * (W p).re + (W p).im * (W p).im) ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => (W y * conj (e y)).re +
      Real.sqrt ((W y * conj (e y)).re ^ 2 + L y ^ 2 -
        ((W y).re * (W y).re + (W y).im * (W y).im))) p := by
  fun_prop (disch := assumption)

theorem contDiffAt_claspRadTwo (hX : ContDiffAt ℝ ∞ X p) (hτ : ContDiffAt ℝ ∞ τ p)
    (he : ContDiffAt ℝ ∞ e p) (hτp : |τ p| ≤ 1 / 10) (h0 : 0 ≤ X p) (h1 : X p ≤ 11 / 2) :
    ContDiffAt ℝ ∞ (fun y => claspRadTwo (X y) (τ y) (e y)) p := by
  have h2 := (claspRadTwo_radicand_pos hτp h0 h1 (e p)).ne'
  simp only [Complex.normSq_apply] at h2
  have h3 := contDiffAt_re_add_sqrt (contDiffAt_claspOffset hτ) (contDiffAt_claspLen hX) he h2
  unfold claspRadTwo
  simp only [Complex.normSq_apply]
  exact h3

attribute [local fun_prop] contDiffAt_claspDirTwo

theorem contDiffAt_claspPsi (hs : ContDiffAt ℝ ∞ s p) (hX : ContDiffAt ℝ ∞ X p)
    (hτ : ContDiffAt ℝ ∞ τ p) (hτp : |τ p| ≤ 1 / 10) (h0 : 0 ≤ X p) (h1 : X p ≤ 11 / 2) :
    ContDiffAt ℝ ∞ (fun y => claspPsi (s y) (X y) (τ y)) p := by
  have hp1 : (claspDirOne (τ p) (s p) * Complex.exp (-((s p : ℂ) * Complex.I))).re ≠ 0 :=
    (lt_of_lt_of_le (by norm_num) (claspDirOne_mul_exp_re hτp (s p))).ne'
  have hp2 : (claspDirTwo (X p) (τ p) (s p) * Complex.exp (-((s p : ℂ) * Complex.I))).re ≠ 0 :=
    (lt_of_lt_of_le (by norm_num) (claspDirTwo_mul_exp_re hτp h0 h1 (s p))).ne'
  have a1 := contDiffAt_argLift (contDiffAt_claspDirOne hτ hs) hs hp1
  have a2 := contDiffAt_argLift (contDiffAt_claspDirTwo hX hτ hs) hs hp2
  unfold claspPsi
  fun_prop

theorem contDiffAt_claspRho {ψ : ℝ × ℂ → ℝ} (hX : ContDiffAt ℝ ∞ X p)
    (hτ : ContDiffAt ℝ ∞ τ p) (hψ : ContDiffAt ℝ ∞ ψ p) (hτp : |τ p| ≤ 1 / 10) (h0 : 0 ≤ X p)
    (h1 : X p ≤ 11 / 2) : ContDiffAt ℝ ∞ (fun y => claspRho (X y) (τ y) (ψ y)) p := by
  have he : ContDiffAt ℝ ∞ (fun y => Complex.exp ((ψ y : ℂ) * Complex.I)) p := by fun_prop
  have r1 := contDiffAt_claspRadOne hτ he (norm_exp_ofReal_mul_I' _)
  have r2 := contDiffAt_claspRadTwo hX hτ he hτp h0 h1
  unfold claspRho
  fun_prop

end Smooth

end Clasper
