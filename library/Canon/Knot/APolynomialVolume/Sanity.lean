/-
Tests for `Canon.Knot.APolynomialVolume`.
-/
import Canon.APolynomial.Sanity
import Canon.Hyperbolic.FigureEightVolume.Sanity
import Canon.Knot.APolynomialVolume
import Canon.Knot.Hyperbolic
import Canon.Lemmas.Knot.FigureEightHolonomy
import Canon.Lemmas.Knot.FigureEightAPolynomial
import Canon.Lemmas.Knot.FigureEightCurvePath
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Tests for the generalized volume on the A-polynomial curve

The integral of the 1-form `-log |l| d(arg m) + log |m| d(arg l)` is computed along model curves
of the plane of the logarithmic coordinates `(u, v)`, which fix the sign and the place of each of
its two terms, and along the instance of the source, the slice `l = -1`.  It does not depend on
the parametrisation of the curve, and in terms of `l = exp u` and `m = exp v` its integrand is
`-log |l| Im (m'/m) + log |m| Im (l'/l)`.

For the figure-eight knot and `0 < y < π/3` the curve `t ↦ (u, v) = (log |l| + πi, iyt)`, with `l`
the eigenvalue `Hyperbolic.figureEightVolume.longitude (y t)` of the longitude over
`m = exp (iyt)`, is a path in the sense of `LogHolonomyPath`, and the generalized volume at its
end is `Vol(K) + Hyperbolic.figureEightVolume y - 6 Λ(π/3)`: the volume function of the source
for this knot, which is smaller than `Vol(K)`.  Near their starts these paths deform Riley's faithful
representation.  The curve over `m = exp (-iyt)`, which leaves
`(-1, 1)` along the complex conjugate branch, is not a path, and neither are a curve that leaves
the A-polynomial curve and a curve that starts from an incomplete structure.  The complex
conjugate of a path is never a path.  Every path starts on the curve and stays on one component
of it, so that the unknot, whose curve `l = 1` misses `(-1, 1)`, has no path at all; the
right-handed trefoil knot has none either, because the 1-form vanishes on its curve
`l m⁶ = -1`.

Along every path the integrand is integrable, and the generalized volume does not depend on the
values of a path outside `[0, 1]`.
-/

namespace Knot

namespace APolynomialVolumeSanity

open Real MvPolynomial Hyperbolic Filter Topology MeasureTheory
open scoped Manifold ContDiff

/-! ### The integral of the 1-form along model curves -/

/-- Along the curve `s ↦ (u, v) = (log 2, iys)`, where `|l| = 2` and `arg m = ys`, the integral of
`-log |l| d(arg m) + log |m| d(arg l)` from `0` to `t` is `-(log 2) y t`. -/
theorem volumeIntegral_log_two_mul_I (y t : ℝ) :
    LogHolonomyPath.volumeIntegral
        (fun s : ℝ => ((Real.log 2 : ℂ), ((y * s : ℝ) : ℂ) * Complex.I)) t =
      -(Real.log 2 * (y * t)) := by
  have hd : ∀ s : ℝ, deriv (fun r : ℝ => (((y * r : ℝ) : ℂ) * Complex.I).im) s = y := fun s => by
    have h' : (fun r : ℝ => (((y * r : ℝ) : ℂ) * Complex.I).im) = fun r => y * r := by
      funext r
      simp
    rw [h']
    simp
  simp only [LogHolonomyPath.volumeIntegral, hd, Complex.ofReal_re, Complex.re_ofReal_mul,
    Complex.I_re, mul_zero, zero_mul, add_zero]
  rw [intervalIntegral.integral_const]
  simp
  ring

/-- Along the curve `s ↦ (u, v) = (iys, log 2)`, where `arg l = ys` and `|m| = 2`, the integral of
`-log |l| d(arg m) + log |m| d(arg l)` from `0` to `t` is `(log 2) y t`. -/
theorem volumeIntegral_mul_I_log_two (y t : ℝ) :
    LogHolonomyPath.volumeIntegral
        (fun s : ℝ => (((y * s : ℝ) : ℂ) * Complex.I, (Real.log 2 : ℂ))) t =
      Real.log 2 * (y * t) := by
  have hd : ∀ s : ℝ, deriv (fun r : ℝ => (((y * r : ℝ) : ℂ) * Complex.I).im) s = y := fun s => by
    have h' : (fun r : ℝ => (((y * r : ℝ) : ℂ) * Complex.I).im) = fun r => y * r := by
      funext r
      simp
    rw [h']
    simp
  simp only [LogHolonomyPath.volumeIntegral, hd, Complex.ofReal_re, Complex.re_ofReal_mul,
    Complex.I_re, mul_zero, neg_zero, zero_mul, zero_add]
  rw [intervalIntegral.integral_const]
  simp
  ring

/-- The instance of the source: along the curve `s ↦ (u, v) = (πi, 2πis)`, on the slice `l = -1`,
where `m = exp (2πis)` runs once round the circle `|m| = 1` for `0 ≤ s ≤ 1`, the integral of the
1-form vanishes, because `log |l| = log |m| = 0`: the volume does not change. -/
theorem volumeIntegral_slice (t : ℝ) :
    LogHolonomyPath.volumeIntegral
        (fun s : ℝ => ((π : ℂ) * Complex.I, 2 * π * Complex.I * s)) t = 0 := by
  simp [LogHolonomyPath.volumeIntegral]

/-- The curve `s ↦ (πi, 2πis)` of the instance of the source lies over the slice `l = -1`, with
`m = exp (2πis)` of modulus `1`, and it starts from `(l, m) = (-1, 1)`. -/
theorem exp_slice (s : ℝ) :
    Complex.exp ((π : ℂ) * Complex.I) = -1 ∧ ‖Complex.exp (2 * π * Complex.I * s)‖ = 1 ∧
      Complex.exp (2 * π * Complex.I * (0 : ℝ)) = 1 := by
  refine ⟨Complex.exp_pi_mul_I, ?_, by simp⟩
  rw [show (2 : ℂ) * π * Complex.I * s = ((2 * π * s : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Complex conjugation of a curve `(l, m)`, which in logarithmic coordinates is the curve
`(conj u + 2πi, conj v)` when the argument of `l` is to start from `π` again, changes the sign of
the integral of the 1-form: the moduli `|l|` and `|m|` are kept and the differentials of the
arguments change sign. -/
theorem volumeIntegral_conj (γ : ℝ → ℂ × ℂ) (t : ℝ) :
    LogHolonomyPath.volumeIntegral
        (fun s => (starRingEnd ℂ (γ s).1 + 2 * π * Complex.I, starRingEnd ℂ (γ s).2)) t =
      -LogHolonomyPath.volumeIntegral γ t := by
  rw [LogHolonomyPath.volumeIntegral, LogHolonomyPath.volumeIntegral,
    ← intervalIntegral.integral_neg]
  congr 1
  funext s
  have h1 : (fun r : ℝ => (starRingEnd ℂ (γ r).1 + 2 * π * Complex.I).im) =
      fun r => -(γ r).1.im + 2 * π := by
    funext r
    simp
  have h2 : (fun r : ℝ => (starRingEnd ℂ (γ r).2).im) = fun r => -(γ r).2.im := by
    funext r
    simp
  simp only [h1, h2, deriv_add_const, deriv.fun_neg]
  simp
  ring

/-- The integral of the 1-form from `0` to `t ≥ 0` depends only on the values of the curve at the
parameters in `[0, t]`. -/
theorem volumeIntegral_congr {f g : ℝ → ℂ × ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) t, f s = g s) :
    LogHolonomyPath.volumeIntegral f t = LogHolonomyPath.volumeIntegral g t := by
  rw [LogHolonomyPath.volumeIntegral, LogHolonomyPath.volumeIntegral,
    intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have hev : f =ᶠ[𝓝 s] g := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr using h r ⟨hr.1.le, hr.2.le⟩
  have h1 : (fun r => (f r).1.im) =ᶠ[𝓝 s] fun r => (g r).1.im := hev.mono fun r hr => by
    simp only [hr]
  have h2 : (fun r => (f r).2.im) =ᶠ[𝓝 s] fun r => (g r).2.im := hev.mono fun r hr => by
    simp only [hr]
  simp only [h s ⟨hs.1.le, hs.2.le⟩, h1.deriv_eq, h2.deriv_eq]

/-- The integral of the 1-form is a line integral: it does not depend on the parametrisation of
the curve.  For a continuously differentiable curve `γ` and a continuously differentiable change
of parameter `φ` with `φ 0 = 0`, the integral along `γ ∘ φ` from `0` to `t` is the integral along
`γ` from `0` to `φ t`. -/
theorem volumeIntegral_comp {γ : ℝ → ℂ × ℂ} {φ : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ)
    (hφ : ContDiff ℝ 1 φ) (h0 : φ 0 = 0) (t : ℝ) :
    LogHolonomyPath.volumeIntegral (fun s => γ (φ s)) t =
      LogHolonomyPath.volumeIntegral γ (φ t) := by
  have hu : ContDiff ℝ 1 fun r => (γ r).1.im := Complex.imCLM.contDiff.comp hγ.fst
  have hv : ContDiff ℝ 1 fun r => (γ r).2.im := Complex.imCLM.contDiff.comp hγ.snd
  have hG : Continuous fun x : ℝ =>
      -(γ x).1.re * deriv (fun r => (γ r).2.im) x + (γ x).2.re * deriv (fun r => (γ r).1.im) x :=
    ((Complex.continuous_re.comp hγ.continuous.fst).neg.mul (hv.continuous_deriv le_rfl)).add
      ((Complex.continuous_re.comp hγ.continuous.snd).mul (hu.continuous_deriv le_rfl))
  have hd : ∀ s : ℝ, HasDerivAt φ (deriv φ s) s := fun s =>
    (hφ.differentiable one_ne_zero s).hasDerivAt
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := t)
    (fun x _ => hd x) (hφ.continuous_deriv le_rfl).continuousOn hG
  rw [h0] at hsub
  rw [LogHolonomyPath.volumeIntegral, LogHolonomyPath.volumeIntegral, ← hsub]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have h1 : deriv (fun r => (γ (φ r)).1.im) s = deriv (fun r => (γ r).1.im) (φ s) * deriv φ s :=
    ((hu.differentiable one_ne_zero (φ s)).hasDerivAt.comp s (hd s)).deriv
  have h2 : deriv (fun r => (γ (φ r)).2.im) s = deriv (fun r => (γ r).2.im) (φ s) * deriv φ s :=
    ((hv.differentiable one_ne_zero (φ s)).hasDerivAt.comp s (hd s)).deriv
  simp only [h1, h2, Function.comp_apply]
  ring

/-- The integral of the 1-form in terms of the eigenvalues `l = exp u` and `m = exp v`.  Along a
curve `s ↦ (u s, v s)` that is differentiable on `(0, t)`, the integrand is
`-log |l| Im (m'/m) + log |m| Im (l'/l)`: the 1-form `-log |l| d(arg m) + log |m| d(arg l)`,
where the differential `d(arg z)` of a continuous branch of the argument is the imaginary part
of `dz / z`. -/
theorem volumeIntegral_eq_integral_exp {γ : ℝ → ℂ × ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hγ : ∀ s ∈ Set.Ioo 0 t, DifferentiableAt ℝ γ s) :
    LogHolonomyPath.volumeIntegral γ t =
      ∫ s in (0 : ℝ)..t,
        (-Real.log ‖Complex.exp (γ s).1‖ *
            (deriv (fun r => Complex.exp (γ r).2) s / Complex.exp (γ s).2).im +
          Real.log ‖Complex.exp (γ s).2‖ *
            (deriv (fun r => Complex.exp (γ r).1) s / Complex.exp (γ s).1).im) := by
  rw [LogHolonomyPath.volumeIntegral, intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have hu : HasDerivAt (fun r => (γ r).1) (deriv (fun r => (γ r).1) s) s :=
    (hγ s hs).fst.hasDerivAt
  have hv : HasDerivAt (fun r => (γ r).2) (deriv (fun r => (γ r).2) s) s :=
    (hγ s hs).snd.hasDerivAt
  have hui : deriv (fun r => (γ r).1.im) s = (deriv (fun r => (γ r).1) s).im :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hu).deriv
  have hvi : deriv (fun r => (γ r).2.im) s = (deriv (fun r => (γ r).2) s).im :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hv).deriv
  simp only [hu.cexp.deriv, hv.cexp.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _),
    Complex.norm_exp, Real.log_exp, hui, hvi]

/-- A point of a path is a zero of the A-polynomial, of which the curve is a part. -/
theorem aeval_eq_zero_of_mem {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (γ : LogHolonomyPath K) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) {A : MvPolynomial (Fin 2) ℤ}
    (hA : IsAPolynomial K A) :
    aeval ![Complex.exp (γ.toFun t).1, Complex.exp (γ.toFun t).2] A = 0 := by
  obtain ⟨B, rfl, hB, -⟩ := γ.smooth_point t ht A hA
  rw [map_mul, hB, mul_zero]

/-! ### The figure-eight knot -/

/-- The integral of the 1-form along the curve of the figure-eight knot over `m = exp (iys)`, in
logarithmic coordinates, from `0` to `t`. -/
private theorem volumeIntegral_figureEight (y t : ℝ) :
    LogHolonomyPath.volumeIntegral (fun s : ℝ =>
      ((Real.log ‖figureEightVolume.longitude (y * s)‖ : ℂ) + π * Complex.I,
        ((y * s : ℝ) : ℂ) * Complex.I)) t =
      -(∫ u in (0 : ℝ)..(y * t), Real.log ‖figureEightVolume.longitude u‖) :=
  FigureEightCurvePath.integral_logPath y t

/-- Example.  For `0 < y < π/3` the curve `t ↦ (u, v) = (log |l| + πi, iyt)` over the
A-polynomial curve of the figure-eight knot, where `l` is the eigenvalue of the longitude on the
geometric branch over `m = exp (iyt)`, is a path that starts from the complete structure: the
structures along it are the cone structures of the source, of cone angle `2yt`. -/
theorem exists_logHolonomyPath_figureEight {y : ℝ} (hy0 : 0 < y) (hy : y < π / 3) :
    ∃ γ : LogHolonomyPath figureEight.toSphere, γ.toFun = fun t : ℝ =>
      ((Real.log ‖figureEightVolume.longitude (y * t)‖ : ℂ) + π * Complex.I,
        ((y * t : ℝ) : ℂ) * Complex.I) := by
  have habs : |y| < π / 3 := by rwa [abs_of_pos hy0]
  refine ⟨⟨fun t : ℝ => ((Real.log ‖figureEightVolume.longitude (y * t)‖ : ℂ) + π * Complex.I,
      ((y * t : ℝ) : ℂ) * Complex.I), ?_,
      FigureEightCurvePath.piecewise_logPath habs,
    fun t ht A hA => ?_, FigureEightHolonomy.exists_deformation_log hy0.le hy,
    1, one_pos, fun t ht => ?_⟩, rfl⟩
  · rw [mul_zero, FigureEightLongitude.complex_apply_zero (Z := figureEightVolume.longitude)
      fun _ => rfl]
    simp
  · exact FigureEightCurvePath.smooth_point_geometric_logPath (mul_pos hy0 ht.1).ne'
      (by rw [abs_of_pos (mul_pos hy0 ht.1)]; nlinarith [ht.2])
      (isAPolynomial_figureEight_toSphere.eq_or_eq_neg hA)
  · rw [volumeIntegral_figureEight, neg_lt_zero]
    exact FigureEightCurvePath.integral_log_norm_pos hy0 hy ht.1 ht.2.le

/-- Value.  The generalized volume of the figure-eight knot at the end `(l, exp (iy))` of this
path, `0 < y < π/3`, is `Vol(K) + (Vol(y) - 6 Λ(π/3))`, where `Vol(y)` is the volume function
`Hyperbolic.figureEightVolume` of the source for this knot, whose value at the complete structure
is `6 Λ(π/3)`. -/
theorem generalizedVolume_figureEight {y : ℝ} (hy0 : 0 < y) (hy : y < π / 3)
    (γ : LogHolonomyPath figureEight.toSphere)
    (hγ : γ.toFun = fun t : ℝ =>
      ((Real.log ‖figureEightVolume.longitude (y * t)‖ : ℂ) + π * Complex.I,
        ((y * t : ℝ) : ℂ) * Complex.I)) :
    γ.generalizedVolume = (Hyperbolic.volume ↥figureEight.toSphere.complement).toReal +
      (figureEightVolume y - 6 * Hyperbolic.lobachevsky (π / 3)) := by
  rw [LogHolonomyPath.generalizedVolume, hγ, volumeIntegral_figureEight, mul_one,
    FigureEightVolumeSanity.figureEightVolume_of_nonneg hy0.le (by linarith)]
  ring

/-- Value.  Along this path the volume decreases: the generalized volume at its end is smaller
than `Vol(K)`. -/
theorem generalizedVolume_figureEight_lt {y : ℝ} (hy0 : 0 < y) (hy : y < π / 3)
    (γ : LogHolonomyPath figureEight.toSphere)
    (hγ : γ.toFun = fun t : ℝ =>
      ((Real.log ‖figureEightVolume.longitude (y * t)‖ : ℂ) + π * Complex.I,
        ((y * t : ℝ) : ℂ) * Complex.I)) :
    γ.generalizedVolume < (Hyperbolic.volume ↥figureEight.toSphere.complement).toReal := by
  rw [generalizedVolume_figureEight hy0 hy γ hγ]
  have h := FigureEightVolumeSanity.figureEightVolume_lt_zero hy0.ne'
    (by rw [abs_of_pos hy0]; exact hy.le)
  linarith

/-- Value.  The knot has paths along which the generalized volume is that of the source: for
`0 < y < π/3` a path ends at `m = exp (iy)`, and there the generalized volume exceeds `Vol(K)` by
`Hyperbolic.figureEightVolume y - 6 Λ(π/3)`, a negative number. -/
theorem exists_generalizedVolume_figureEight {y : ℝ} (hy0 : 0 < y) (hy : y < π / 3) :
    ∃ γ : LogHolonomyPath figureEight.toSphere,
      Complex.exp (γ.toFun 1).2 = Complex.exp ((y : ℂ) * Complex.I) ∧
        γ.generalizedVolume - (Hyperbolic.volume ↥figureEight.toSphere.complement).toReal =
          figureEightVolume y - 6 * Hyperbolic.lobachevsky (π / 3) ∧
        γ.generalizedVolume < (Hyperbolic.volume ↥figureEight.toSphere.complement).toReal := by
  obtain ⟨γ, hγ⟩ := exists_logHolonomyPath_figureEight hy0 hy
  exact ⟨γ, by simp [hγ], by rw [generalizedVolume_figureEight hy0 hy γ hγ]; ring,
    generalizedVolume_figureEight_lt hy0 hy γ hγ⟩

/-- Non-example.  For `-π/3 < y < 0` the curve `t ↦ (log |l| + πi, iyt)` of the figure-eight knot,
over `m = exp (iyt)`, is not a path: it is the complex conjugate of the path of `-y` and leaves
`(-1, 1)` along the complex conjugate branch, on which the integral of the 1-form is positive. -/
theorem not_exists_logHolonomyPath_figureEight_conj {y : ℝ} (hy0 : y < 0) (hy : -(π / 3) < y) :
    ¬ ∃ γ : LogHolonomyPath figureEight.toSphere, γ.toFun = fun t : ℝ =>
      ((Real.log ‖figureEightVolume.longitude (y * t)‖ : ℂ) + π * Complex.I,
        ((y * t : ℝ) : ℂ) * Complex.I) := by
  rintro ⟨γ, hγ⟩
  obtain ⟨δ, hδ, h⟩ := γ.volume_decreasing
  have ht0 : 0 < min δ 1 / 2 := by positivity
  have ht1 : min δ 1 / 2 < δ := by
    have := min_le_left δ 1
    linarith
  have ht2 : min δ 1 / 2 ≤ 1 := by
    have := min_le_right δ 1
    linarith
  have h1 := h _ ⟨ht0, ht1⟩
  rw [hγ, volumeIntegral_figureEight] at h1
  have h2 := FigureEightCurvePath.integral_log_norm_neg hy0 hy ht0 ht2
  linarith

/-- Non-example.  For `a ≠ 0` the curve `t ↦ (log |l| + πi, i(a + bt))` over the A-polynomial
curve of the figure-eight knot, over `m = exp (i(a + bt))`, does not start from `(u, v) = (πi, 0)`:
for `0 < a < π/3` it starts from an incomplete structure, the cone structure of cone angle `2a`.
It is not a path. -/
theorem not_exists_logHolonomyPath_figureEight_add {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ¬ ∃ γ : LogHolonomyPath figureEight.toSphere, γ.toFun = fun t : ℝ =>
      ((Real.log ‖figureEightVolume.longitude (a + b * t)‖ : ℂ) + π * Complex.I,
        ((a + b * t : ℝ) : ℂ) * Complex.I) := by
  rintro ⟨γ, hγ⟩
  have h0 := congrArg Prod.snd γ.map_zero
  rw [hγ] at h0
  simp only [mul_zero, add_zero, mul_eq_zero, Complex.ofReal_eq_zero, Complex.I_ne_zero,
    or_false] at h0
  exact ha h0

/-- Non-example.  The same curve with the branch `3π` of `arg l` at the start is not a path: the
branches of the arguments start at `π` and `0`. -/
theorem not_exists_logHolonomyPath_figureEight_branch (y : ℝ) :
    ¬ ∃ γ : LogHolonomyPath figureEight.toSphere, γ.toFun = fun t : ℝ =>
      ((Real.log ‖figureEightVolume.longitude (y * t)‖ : ℂ) + π * Complex.I + 2 * π * Complex.I,
        ((y * t : ℝ) : ℂ) * Complex.I) := by
  rintro ⟨γ, hγ⟩
  have h0 := congrArg (fun p : ℂ × ℂ => p.1.im) γ.map_zero
  rw [hγ] at h0
  simp at h0

/-- Non-example.  The curve `t ↦ (u, v) = (πi, log (1 + t))`, the segment `(l, m) = (-1, 1 + t)`,
starts from `(-1, 1)` and leaves the A-polynomial curve of the figure-eight knot: it is not a
path. -/
theorem not_exists_logHolonomyPath_figureEight_segment :
    ¬ ∃ γ : LogHolonomyPath figureEight.toSphere, γ.toFun = fun t : ℝ =>
      ((π : ℂ) * Complex.I, (Real.log (1 + t) : ℂ)) := by
  rintro ⟨γ, hγ⟩
  have h1 := aeval_eq_zero_of_mem γ ⟨one_pos, le_rfl⟩ isAPolynomial_figureEight_toSphere
  rw [hγ, FigureEightCurvePath.aeval_poly, Complex.exp_pi_mul_I, ← Complex.ofReal_exp,
    Real.exp_log (by norm_num)] at h1
  norm_num at h1

/-! ### The starting point and the component of the curve -/

/-- Every path starts on the A-polynomial curve: the point `(-1, 1)` is a zero of the
A-polynomial of every knot that has a path. -/
theorem aeval_start {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (γ : LogHolonomyPath K) {A : MvPolynomial (Fin 2) ℤ} (hA : IsAPolynomial K A) :
    aeval ![(-1 : ℂ), 1] A = 0 := by
  obtain ⟨n, c, hc, h0, h1, hsm⟩ := γ.piecewise_smooth
  have hb : 0 < c (Fin.succ 0) := by
    rw [← h0]
    exact hc (Fin.succ_pos 0)
  have hcont : ContinuousOn γ.toFun (Set.Icc 0 (c (Fin.succ 0))) := by
    have := (hsm 0).continuousOn
    rwa [Fin.castSucc_zero, h0] at this
  have hev : Continuous fun p : ℂ × ℂ => aeval ![Complex.exp p.1, Complex.exp p.2] A := by
    have h : ∀ p : ℂ × ℂ, aeval ![Complex.exp p.1, Complex.exp p.2] A =
        eval ![Complex.exp p.1, Complex.exp p.2] (map (algebraMap ℤ ℂ) A) := fun p => by
      rw [aeval_def, eval₂_eq_eval_map]
    simp_rw [h]
    refine (MvPolynomial.continuous_eval _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Complex.continuous_exp.comp continuous_fst
    · exact Complex.continuous_exp.comp continuous_snd
  set b := min (c (Fin.succ 0)) 1 with hbdef
  have hb' : 0 < b := lt_min hb one_pos
  have hne : (𝓝[Set.Ioo 0 b] (0 : ℝ)).NeBot := left_nhdsWithin_Ioo_neBot hb'
  have hsub : Set.Ioo 0 b ⊆ Set.Icc 0 (c (Fin.succ 0)) := fun t ht =>
    ⟨ht.1.le, (ht.2.trans_le (min_le_left _ _)).le⟩
  have hcw : ContinuousWithinAt
      (fun t => aeval ![Complex.exp (γ.toFun t).1, Complex.exp (γ.toFun t).2] A)
      (Set.Ioo 0 b) 0 :=
    (hev.comp_continuousOn hcont).continuousWithinAt ⟨le_rfl, hb.le⟩ |>.mono hsub
  have h2 : Tendsto (fun t => aeval ![Complex.exp (γ.toFun t).1, Complex.exp (γ.toFun t).2] A)
      (𝓝[Set.Ioo 0 b] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (aeval_eq_zero_of_mem γ ⟨ht.1, (ht.2.trans_le (min_le_right _ _)).le⟩ hA).symm
  have h3 := tendsto_nhds_unique hcw.tendsto h2
  rw [γ.map_zero] at h3
  simpa [Complex.exp_pi_mul_I] using h3

/-- The condition on the points of a path is never empty: every knot has an A-polynomial, and
every point of a path, the starting point included, lies on its zero set. -/
theorem exists_isAPolynomial_aeval_eq_zero
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (γ : LogHolonomyPath K) :
    ∃ A : MvPolynomial (Fin 2) ℤ, IsAPolynomial K A ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      aeval ![Complex.exp (γ.toFun t).1, Complex.exp (γ.toFun t).2] A = 0 := by
  obtain ⟨A, hA⟩ := exists_isAPolynomial K
  refine ⟨A, hA, fun t ht => ?_⟩
  rcases ht.1.eq_or_lt with h | h
  · rw [← h, γ.map_zero]
    simpa [Complex.exp_pi_mul_I] using aeval_start γ hA
  · exact aeval_eq_zero_of_mem γ ⟨h, ht.2⟩ hA

/-- A path is continuous on `[0, 1]`: its smooth pieces fit together. -/
theorem continuousOn_toFun {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (γ : LogHolonomyPath K) : ContinuousOn γ.toFun (Set.Icc 0 1) := by
  obtain ⟨n, c, hc, h0, h1, hsm⟩ := γ.piecewise_smooth
  have hall : ∀ k : Fin (n + 2), ContinuousOn γ.toFun (Set.Icc (c 0) (c k)) := by
    intro k
    induction k using Fin.induction with
    | zero => simp
    | succ i ih =>
      rw [← Set.Icc_union_Icc_eq_Icc (hc.monotone (Fin.zero_le _))
        (hc.monotone (Fin.castSucc_lt_succ (i := i)).le)]
      exact ih.union_of_isClosed (hsm i).continuousOn isClosed_Icc isClosed_Icc
  have := hall (Fin.last (n + 1))
  rwa [h0, h1] at this

/-- When `(l - 1) B` is the A-polynomial, every point of a path after the start is a smooth
point of the curve `B = 0`. -/
theorem smooth_geometric {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (γ : LogHolonomyPath K) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) {B : MvPolynomial (Fin 2) ℤ}
    (hA : IsAPolynomial K ((X 0 - 1) * B)) :
    aeval ![Complex.exp (γ.toFun t).1, Complex.exp (γ.toFun t).2] B = 0 ∧
      (aeval ![Complex.exp (γ.toFun t).1, Complex.exp (γ.toFun t).2] (pderiv 0 B) ≠ 0 ∨
        aeval ![Complex.exp (γ.toFun t).1, Complex.exp (γ.toFun t).2] (pderiv 1 B) ≠ 0) := by
  obtain ⟨B', hB', h⟩ := γ.smooth_point t ht _ hA
  have hne : (X 0 - 1 : MvPolynomial (Fin 2) ℤ) ≠ 0 := fun h0 => by
    simpa using congrArg (eval (0 : Fin 2 → ℤ)) h0
  rw [← mul_left_cancel₀ hne hB'] at h
  exact h

/-- A path may pass a point where the curve meets the line `l = 1` of the abelian
representations.  For the figure-eight knot `(l, m) = (1, (1 + √5) / 2)` is such a point: it is a
singular point of the zero set of the whole A-polynomial `(l - 1) B`, both partial derivatives
vanishing there, and a smooth point of the curve `B = 0`. -/
theorem smooth_geometric_of_singular_figureEight :
    let B : MvPolynomial (Fin 2) ℤ := X 1 ^ 4 * X 0 ^ 2 -
      (X 1 ^ 8 - X 1 ^ 6 - 2 * X 1 ^ 4 - X 1 ^ 2 + 1) * X 0 + X 1 ^ 4
    let p : Fin 2 → ℂ := ![1, ((((1 + √5) / 2 : ℝ)) : ℂ)]
    (aeval p (pderiv 0 ((X 0 - 1) * B)) = 0 ∧ aeval p (pderiv 1 ((X 0 - 1) * B)) = 0) ∧
      aeval p B = 0 ∧ aeval p (pderiv 1 B) ≠ 0 := by
  intro B p
  obtain ⟨r, hr, hp⟩ : ∃ r : ℝ, r ^ 2 = r + 1 ∧ 1 < r ∧ p = ![1, (r : ℂ)] := by
    refine ⟨(1 + √5) / 2, ?_, ?_, rfl⟩
    · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
    · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  have hm : (r : ℂ) ^ 2 = r + 1 := by exact_mod_cast hr
  have hB : aeval p B = 0 := by
    rw [hp.2]
    simp only [B, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (1 - (r : ℂ) + (r : ℂ) ^ 2 - 2 * (r : ℂ) ^ 3 - (r : ℂ) ^ 4 -
      (r : ℂ) ^ 5 - (r : ℂ) ^ 6) * hm
  refine ⟨⟨?_, ?_⟩, hB, ?_⟩
  · rw [FigureEightCurvePath.aeval_pderiv_X_sub_one_mul hB, hp.2]
    simp
  · rw [FigureEightCurvePath.aeval_pderiv_X_sub_one_mul hB, hp.2]
    simp
  · have h2 : pderiv (1 : Fin 2) (2 : MvPolynomial (Fin 2) ℤ) = 0 := by
      rw [show (2 : MvPolynomial (Fin 2) ℤ) = C 2 from (map_ofNat C 2).symm]
      exact pderiv_C
    have hv : aeval p (pderiv 1 B) = ((-40 * r - 30 : ℝ) : ℂ) := by
      rw [hp.2]
      simp [B, pderiv_X, h2]
      linear_combination (-8 * (r : ℂ) ^ 5 - 8 * (r : ℂ) ^ 4 - 10 * (r : ℂ) ^ 3 -
        18 * (r : ℂ) ^ 2 - 12 * (r : ℂ) - 30) * hm
    rw [hv, Complex.ofReal_ne_zero]
    linarith [hp.1]

/-- A path stays on one component of the A-polynomial curve, a component through `(-1, 1)`:
whenever the factor `B` left in the A-polynomial `(l - 1) B` of the knot is a product `P * Q` over
the complex numbers, one of the two factors vanishes at all the points of the path, the starting
point included.  The reason is that only one of them can vanish at a smooth point of the curve. -/
theorem forall_eval_eq_zero_or_of_map_eq_mul
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (γ : LogHolonomyPath K)
    {A : MvPolynomial (Fin 2) ℤ} (hA : IsAPolynomial K ((X 0 - 1) * A))
    {P Q : MvPolynomial (Fin 2) ℂ} (hPQ : map (algebraMap ℤ ℂ) A = P * Q) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
        eval ![Complex.exp (γ.toFun t).1, Complex.exp (γ.toFun t).2] P = 0) ∨
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        eval ![Complex.exp (γ.toFun t).1, Complex.exp (γ.toFun t).2] Q = 0 := by
  have hpt : ContinuousOn (fun t : ℝ => ![Complex.exp (γ.toFun t).1, Complex.exp (γ.toFun t).2])
      (Set.Icc 0 1) := by
    refine continuousOn_pi.2 fun i => ?_
    fin_cases i
    · exact Complex.continuous_exp.comp_continuousOn (continuous_fst.comp_continuousOn
        (continuousOn_toFun γ))
    · exact Complex.continuous_exp.comp_continuousOn (continuous_snd.comp_continuousOn
        (continuousOn_toFun γ))
  have hclosed : ∀ R : MvPolynomial (Fin 2) ℂ, IsClosed (Set.Icc (0 : ℝ) 1 ∩
      (fun t : ℝ => eval ![Complex.exp (γ.toFun t).1, Complex.exp (γ.toFun t).2] R) ⁻¹' {0}) :=
    fun R => ((MvPolynomial.continuous_eval R).comp_continuousOn hpt).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
  have hsub : Set.Ioc (0 : ℝ) 1 ⊆ Set.Icc 0 1 := Set.Ioc_subset_Icc_self
  have hcover : Set.Ioc (0 : ℝ) 1 ⊆
      (Set.Icc (0 : ℝ) 1 ∩
        (fun t : ℝ => eval ![Complex.exp (γ.toFun t).1, Complex.exp (γ.toFun t).2] P) ⁻¹' {0}) ∪
      (Set.Icc (0 : ℝ) 1 ∩
        (fun t : ℝ => eval ![Complex.exp (γ.toFun t).1, Complex.exp (γ.toFun t).2] Q) ⁻¹' {0}) := by
    intro t ht
    have h := (smooth_geometric γ ht hA).1
    rw [aeval_def, eval₂_eq_eval_map, hPQ, eval_mul] at h
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl ⟨hsub ht, h⟩
    · exact Or.inr ⟨hsub ht, h⟩
  have hdisj : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ¬ (eval ![Complex.exp (γ.toFun t).1, Complex.exp (γ.toFun t).2] P = 0 ∧
        eval ![Complex.exp (γ.toFun t).1, Complex.exp (γ.toFun t).2] Q = 0) := by
    rintro t ht ⟨hP, hQ⟩
    have hd : ∀ i : Fin 2,
        aeval ![Complex.exp (γ.toFun t).1, Complex.exp (γ.toFun t).2] (pderiv i A) = 0 := by
      intro i
      rw [aeval_def, eval₂_eq_eval_map, ← pderiv_map, hPQ, Derivation.leibniz]
      simp [hP, hQ]
    rcases (smooth_geometric γ ht hA).2 with h | h
    · exact h (hd 0)
    · exact h (hd 1)
  have hone : (Set.Ioc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 ∩
        (fun t : ℝ => eval ![Complex.exp (γ.toFun t).1, Complex.exp (γ.toFun t).2] P) ⁻¹' {0}) ∨
      Set.Ioc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 ∩
        (fun t : ℝ => eval ![Complex.exp (γ.toFun t).1, Complex.exp (γ.toFun t).2] Q) ⁻¹' {0} := by
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨t, ht, htP⟩ := Set.not_subset.1 hcon.1
    obtain ⟨s, hs, hsQ⟩ := Set.not_subset.1 hcon.2
    have htQ := (hcover ht).resolve_left htP
    have hsP := (hcover hs).resolve_right hsQ
    obtain ⟨r, hr, hrP, hrQ⟩ := isPreconnected_closed_iff.1 isPreconnected_Ioc _ _ (hclosed P)
      (hclosed Q) hcover ⟨s, hs, hsP⟩ ⟨t, ht, htQ⟩
    exact hdisj r hr ⟨hrP.2, hrQ.2⟩
  have hcl : closure (Set.Ioc (0 : ℝ) 1) = Set.Icc 0 1 := closure_Ioc zero_ne_one
  rcases hone with h | h
  · exact Or.inl fun t ht => ((hclosed P).closure_subset_iff.2 h (hcl ▸ ht)).2
  · exact Or.inr fun t ht => ((hclosed Q).closure_subset_iff.2 h (hcl ▸ ht)).2

/-- Non-example.  The unknot, the great circle of the 3-sphere, has no path: its A-polynomial
curve is the line `l = 1`, which does not pass through `(-1, 1)`. -/
theorem isEmpty_logHolonomyPath_greatCircle :
    IsEmpty (LogHolonomyPath SphereTube.greatCircle) := by
  refine ⟨fun γ => ?_⟩
  have h := aeval_start γ isAPolynomial_greatCircle
  norm_num at h

/-- Non-example.  The right-handed trefoil knot, a torus knot, has no path, although its
A-polynomial curve `(l - 1) (l m⁶ + 1) = 0` passes through `(-1, 1)`: on the branch `l m⁶ = -1`
the 1-form `-log |l| d(arg m) + log |m| d(arg l)` vanishes identically, so that the volume does
not decrease in any direction.  A torus knot is not hyperbolic. -/
theorem isEmpty_logHolonomyPath_torusKnot_two_three :
    IsEmpty (LogHolonomyPath (torusKnot 2 3 (by decide))) := by
  refine ⟨fun γ => ?_⟩
  obtain ⟨n, c, hc, h0, -, hsm⟩ := γ.piecewise_smooth
  obtain ⟨δ, hδ, hdec⟩ := γ.volume_decreasing
  have hb : 0 < c (Fin.succ 0) := by
    rw [← h0]
    exact hc (Fin.succ_pos 0)
  have hsm0 : ContDiffOn ℝ ∞ γ.toFun (Set.Icc 0 (c (Fin.succ 0))) := by
    have := hsm 0
    rwa [Fin.castSucc_zero, h0] at this
  -- near the start the eigenvalue of the longitude is not `1`
  have hopen : {p : ℂ × ℂ | Complex.exp p.1 ≠ 1} ∈ 𝓝 (γ.toFun 0) := by
    refine (isOpen_ne.preimage (Complex.continuous_exp.comp continuous_fst)).mem_nhds ?_
    rw [γ.map_zero]
    show Complex.exp ((π : ℂ) * Complex.I) ≠ 1
    rw [Complex.exp_pi_mul_I]
    norm_num
  have hcw : ContinuousWithinAt γ.toFun (Set.Icc 0 (c (Fin.succ 0))) 0 :=
    hsm0.continuousOn.continuousWithinAt ⟨le_rfl, hb.le⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hcw hopen)
  set t := min (min ε (c (Fin.succ 0))) (min δ 1) / 2 with htdef
  have ht0 : 0 < t := by positivity
  have htε : t < ε := by
    have := min_le_left (min ε (c (Fin.succ 0))) (min δ 1)
    have := min_le_left ε (c (Fin.succ 0))
    linarith
  have htb : t < c (Fin.succ 0) := by
    have := min_le_left (min ε (c (Fin.succ 0))) (min δ 1)
    have := min_le_right ε (c (Fin.succ 0))
    linarith
  have htδ : t < δ := by
    have := min_le_right (min ε (c (Fin.succ 0))) (min δ 1)
    have := min_le_left δ 1
    linarith
  have ht1 : t < 1 := by
    have := min_le_right (min ε (c (Fin.succ 0))) (min δ 1)
    have := min_le_right δ 1
    linarith
  -- on `(0, t)` the path runs on the curve `l m⁶ = -1`
  have hcurve : ∀ s ∈ Set.Ioo 0 t,
      Complex.exp ((γ.toFun s).1 + 6 * (γ.toFun s).2) = -1 := by
    intro s hs
    have h1 := aeval_eq_zero_of_mem γ ⟨hs.1, (hs.2.trans ht1).le⟩
      isAPolynomial_torusKnot_two_three
    have hne : Complex.exp (γ.toFun s).1 ≠ 1 := by
      have : s ∈ Metric.ball (0 : ℝ) ε ∩ Set.Icc 0 (c (Fin.succ 0)) := by
        refine ⟨?_, hs.1.le, (hs.2.trans htb).le⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]
        exact hs.2.trans htε
      exact hball this
    simp only [map_mul, map_sub, map_add, map_pow, aeval_X, map_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1
    rw [Complex.exp_add, show (6 : ℂ) * (γ.toFun s).2 = ((6 : ℕ) : ℂ) * (γ.toFun s).2 by norm_num,
      Complex.exp_nat_mul]
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd (sub_eq_zero.1 h2) hne
    · linear_combination h2
  -- the integrand vanishes on `(0, t)`
  have hzero : LogHolonomyPath.volumeIntegral γ.toFun t = 0 := by
    rw [LogHolonomyPath.volumeIntegral, intervalIntegral.integral_of_le ht0.le,
      integral_Ioc_eq_integral_Ioo]
    rw [setIntegral_congr_fun (g := fun _ => (0 : ℝ)) measurableSet_Ioo, integral_zero]
    intro s hs
    have hdiff : DifferentiableAt ℝ γ.toFun s :=
      (hsm0.differentiableOn (by simp)).differentiableAt
        (Icc_mem_nhds hs.1 (hs.2.trans htb))
    have hdu := hdiff.fst.hasDerivAt
    have hdv := hdiff.snd.hasDerivAt
    have hsum := (hdu.add (hdv.const_mul (6 : ℂ))).cexp
    have hconst : HasDerivAt (fun r => Complex.exp ((γ.toFun r).1 + 6 * (γ.toFun r).2)) 0 s := by
      refine (hasDerivAt_const s (-1 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr using hcurve r hr
    have hrel := hsum.unique hconst
    have hrel' : deriv (fun r => (γ.toFun r).1) s = -6 * deriv (fun r => (γ.toFun r).2) s := by
      rcases mul_eq_zero.1 hrel with h | h
      · exact absurd h (Complex.exp_ne_zero _)
      · linear_combination h
    have hui : deriv (fun r => (γ.toFun r).1.im) s = (deriv (fun r => (γ.toFun r).1) s).im :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hdu).deriv
    have hvi : deriv (fun r => (γ.toFun r).2.im) s = (deriv (fun r => (γ.toFun r).2) s).im :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hdv).deriv
    have hre : (γ.toFun s).1.re = -6 * (γ.toFun s).2.re := by
      have h1 := congrArg norm (hcurve s hs)
      rw [Complex.norm_exp, norm_neg, norm_one] at h1
      have h2 := Real.exp_eq_one_iff _ |>.1 h1
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        zero_mul, sub_zero] at h2
      linarith
    beta_reduce
    rw [hui, hvi, hrel', hre]
    simp only [Complex.mul_im, Complex.neg_im, Complex.neg_re, Complex.re_ofNat,
      Complex.im_ofNat]
    ring
  have := hdec t ⟨ht0, htδ⟩
  linarith

/-! ### Integrability, the values outside `[0, 1]`, and hyperbolic knots -/

/-- The complex conjugate of a path is never a path: the curve `(conj u + 2πi, conj v)` of the
points `(conj l, conj m)`, which starts from `(πi, 0)` again, is not a path, because along it
the integral of the 1-form is positive near the start.  It leaves `(-1, 1)` along the complex
conjugate branch. -/
theorem not_forall_toFun_eq_conj
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (γ γ' : LogHolonomyPath K) :
    ¬ ∀ t ∈ Set.Icc (0 : ℝ) 1, γ'.toFun t =
      (starRingEnd ℂ (γ.toFun t).1 + 2 * π * Complex.I, starRingEnd ℂ (γ.toFun t).2) := by
  intro h
  obtain ⟨δ, hδ, hd⟩ := γ.volume_decreasing
  obtain ⟨δ', hδ', hd'⟩ := γ'.volume_decreasing
  have ht0 : 0 < min (min δ δ') 1 / 2 := by positivity
  have h3 := min_le_left (min δ δ') 1
  have h4 := min_le_right (min δ δ') 1
  have h5 := min_le_left δ δ'
  have h6 := min_le_right δ δ'
  have h1 := hd _ ⟨ht0, by linarith⟩
  have h2 := hd' _ ⟨ht0, by linarith⟩
  rw [volumeIntegral_congr ht0.le (fun s hs => h s ⟨hs.1, by linarith [hs.2]⟩),
    volumeIntegral_conj] at h2
  linarith

/-- Near its start a path runs in the deformation variety of the knot: the pairs `(l, m)` are
eigenvalues of representations of the knot group. -/
theorem exists_mem_deformationVariety
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (γ : LogHolonomyPath K) :
    ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) δ,
      ![Complex.exp (γ.toFun t).1, Complex.exp (γ.toFun t).2] ∈ deformationVariety K := by
  obtain ⟨δ, hδ, x, μ, ℓ, hp, ρ, -, -, -, h⟩ := γ.deforms_faithful
  exact ⟨δ, hδ, fun t ht => ⟨x, μ, ℓ, hp, ρ t, by simpa using h t ht⟩⟩

/-- For a hyperbolic knot the term `Vol(K)` of the generalized volume is the hyperbolic volume of
the complement, a finite number: the generalized volume minus twice the integral along the path
is this volume, with nothing lost in the passage to real numbers. -/
theorem ofReal_generalizedVolume_sub
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hK : K.IsHyperbolic)
    (γ : LogHolonomyPath K) :
    ENNReal.ofReal (γ.generalizedVolume - 2 * LogHolonomyPath.volumeIntegral γ.toFun 1) =
      Hyperbolic.volume ↥K.complement := by
  obtain ⟨S, -, hS⟩ := hK
  have hne : Hyperbolic.volume ↥K.complement ≠ ⊤ :=
    ((iInf_le (fun S : Hyperbolic.CompleteStructure ↥K.complement => S.volume) S).trans_lt
      hS).ne
  rw [LogHolonomyPath.generalizedVolume, add_sub_cancel_right, ENNReal.ofReal_toReal hne]

/-- Along every path the integrand of the volume integral is integrable over `[0, 1]`, because
the path is piecewise smooth there: the integral of the generalized volume is an integral in
earnest and not a default value. -/
theorem intervalIntegrable_integrand
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (γ : LogHolonomyPath K) :
    IntervalIntegrable (fun s : ℝ =>
      -(γ.toFun s).1.re * deriv (fun r => (γ.toFun r).2.im) s +
        (γ.toFun s).2.re * deriv (fun r => (γ.toFun r).1.im) s) volume 0 1 := by
  obtain ⟨n, c, hc, h0, h1, hsm⟩ := γ.piecewise_smooth
  have hpiece : ∀ i : Fin (n + 1), IntervalIntegrable (fun s : ℝ =>
      -(γ.toFun s).1.re * deriv (fun r => (γ.toFun r).2.im) s +
        (γ.toFun s).2.re * deriv (fun r => (γ.toFun r).1.im) s)
      volume (c i.castSucc) (c i.succ) := by
    intro i
    have hab : c i.castSucc < c i.succ := hc Fin.castSucc_lt_succ
    have hud : UniqueDiffOn ℝ (Set.Icc (c i.castSucc) (c i.succ)) := uniqueDiffOn_Icc hab
    have hf1 : ContDiffOn ℝ ∞ (fun r => (γ.toFun r).1.im) (Set.Icc (c i.castSucc) (c i.succ)) :=
      Complex.imCLM.contDiff.comp_contDiffOn (hsm i).fst
    have hf2 : ContDiffOn ℝ ∞ (fun r => (γ.toFun r).2.im) (Set.Icc (c i.castSucc) (c i.succ)) :=
      Complex.imCLM.contDiff.comp_contDiffOn (hsm i).snd
    have hd1 := hf1.continuousOn_derivWithin hud (by simp)
    have hd2 := hf2.continuousOn_derivWithin hud (by simp)
    have hr1 : ContinuousOn (fun s => (γ.toFun s).1.re) (Set.Icc (c i.castSucc) (c i.succ)) :=
      Complex.continuous_re.comp_continuousOn (hsm i).fst.continuousOn
    have hr2 : ContinuousOn (fun s => (γ.toFun s).2.re) (Set.Icc (c i.castSucc) (c i.succ)) :=
      Complex.continuous_re.comp_continuousOn (hsm i).snd.continuousOn
    have hG : ContinuousOn (fun s : ℝ =>
        -(γ.toFun s).1.re *
            derivWithin (fun r => (γ.toFun r).2.im) (Set.Icc (c i.castSucc) (c i.succ)) s +
          (γ.toFun s).2.re *
            derivWithin (fun r => (γ.toFun r).1.im) (Set.Icc (c i.castSucc) (c i.succ)) s)
        (Set.Icc (c i.castSucc) (c i.succ)) :=
      (hr1.neg.mul hd2).add (hr2.mul hd1)
    refine (hG.intervalIntegrable_of_Icc hab.le).congr_ae ?_
    rw [Set.uIoc_of_le hab.le]
    have hb : ∀ᵐ s : ℝ ∂volume.restrict (Set.Ioc (c i.castSucc) (c i.succ)), s ≠ c i.succ := by
      refine ae_restrict_of_ae ?_
      rw [ae_iff]
      simp
    filter_upwards [hb, ae_restrict_mem measurableSet_Ioc] with s hs hmem
    have hmem' : Set.Icc (c i.castSucc) (c i.succ) ∈ nhds s :=
      Icc_mem_nhds hmem.1 (lt_of_le_of_ne hmem.2 hs)
    rw [derivWithin_of_mem_nhds hmem', derivWithin_of_mem_nhds hmem']
  have hall : ∀ k : Fin (n + 2), IntervalIntegrable (fun s : ℝ =>
      -(γ.toFun s).1.re * deriv (fun r => (γ.toFun r).2.im) s +
        (γ.toFun s).2.re * deriv (fun r => (γ.toFun r).1.im) s) volume (c 0) (c k) := by
    intro k
    induction k using Fin.induction with
    | zero => exact IntervalIntegrable.refl
    | succ i ih => exact ih.trans (hpiece i)
  have := hall (Fin.last (n + 1))
  rwa [h0, h1] at this

/-- The generalized volume depends only on the values of the path at the parameters in `[0, 1]`:
the values of `toFun` outside this interval are not used. -/
theorem generalizedVolume_congr
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (γ γ' : LogHolonomyPath K) (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ.toFun t = γ'.toFun t) :
    γ.generalizedVolume = γ'.generalizedVolume := by
  rw [LogHolonomyPath.generalizedVolume, LogHolonomyPath.generalizedVolume,
    volumeIntegral_congr zero_le_one h]

end APolynomialVolumeSanity

end Knot
