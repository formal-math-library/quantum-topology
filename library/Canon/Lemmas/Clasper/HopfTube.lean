/-
The Hopf link in `ℝ × ℂ` in Clifford position: stereographic coordinates on the 3-sphere and the
standard tubes around the two core circles.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The Hopf link in Clifford position

The unit sphere of `ℂ²` is the union of the two solid tori `|z₂| ≤ |z₁|` and `|z₁| ≤ |z₂|`,
neighbourhoods of the great circles `z₂ = 0` and `z₁ = 0`, which form a Hopf link.  This file
describes the picture in `ℝ × ℂ`, seen through the stereographic projection from the point
`(1, 1)/√2` of the Clifford torus `|z₁| = |z₂|`.

## Main definitions

* `Clasper.hopfProj`, `Clasper.hopfLift`: the stereographic projection from `(1, 1)/√2` of the
  unit sphere of `ℂ²` to `ℝ × ℂ`, and its inverse.
* `Clasper.cliffordTube c b`: the tube `(t, w) ↦ (e^{it}, c w)/√(1 + c²|w|²)` around the great
  circle `z₂ = 0` (for `b = false`), and its image under the exchange of the two coordinates
  (for `b = true`).
* `Clasper.hopfTube c b`: the same tubes in `ℝ × ℂ`.

## Main results

* `Clasper.hopfTube_den_pos`, `Clasper.contDiffOn_hopfTube`: the tubes are defined and smooth
  where `|c| ‖w‖ < 1`.
* `Clasper.hopfTube_false_zero`, `Clasper.hopfTube_true`, `Clasper.hopfTube_add_two_pi`,
  `Clasper.hopfTube_mul`: the cores, the symmetry, the period and the scaling of the width.
* `Clasper.hasDerivAt_hopfTube_false`: the derivative of the tube across its core.
-/

open scoped ContDiff

noncomputable section

namespace Clasper

/-- The stereographic projection of the unit sphere of `ℂ²` from its point `(1, 1)/√2`, as a
map to `ℝ × ℂ`: in the coordinates `u = (z₁ + z₂)/√2`, `v = (z₁ - z₂)/√2` it is
`(u, v) ↦ (-Im u, v)/(1 - Re u)`. -/
def hopfProj (z : ℂ × ℂ) : ℝ × ℂ :=
  (-(z.1 + z.2).im / (Real.sqrt 2 - (z.1 + z.2).re),
    (z.1 - z.2) / ((Real.sqrt 2 - (z.1 + z.2).re : ℝ) : ℂ))

/-- The inverse of the stereographic projection `Clasper.hopfProj`: the point `(h, ζ)` with
`s = h² + |ζ|²` goes to the point with `u = (s - 1 - 2ih)/(s + 1)` and `v = 2ζ/(s + 1)`. -/
def hopfLift (x : ℝ × ℂ) : ℂ × ℂ :=
  ((((x.1 ^ 2 + ‖x.2‖ ^ 2 - 1 : ℝ) : ℂ) - 2 * x.1 * Complex.I + 2 * x.2) /
      ((Real.sqrt 2 * (x.1 ^ 2 + ‖x.2‖ ^ 2 + 1) : ℝ) : ℂ),
    (((x.1 ^ 2 + ‖x.2‖ ^ 2 - 1 : ℝ) : ℂ) - 2 * x.1 * Complex.I - 2 * x.2) /
      ((Real.sqrt 2 * (x.1 ^ 2 + ‖x.2‖ ^ 2 + 1) : ℝ) : ℂ))

/-- The tube of width `c` around the great circle `z₂ = 0` of the unit sphere of `ℂ²`
(for `b = false`): `(t, w) ↦ (e^{it}, c w)/√(1 + c²|w|²)`; for `b = true` the two coordinates
are exchanged, which gives a tube around the great circle `z₁ = 0`. -/
def cliffordTube (c : ℝ) (b : Bool) (x : ℝ × ℂ) : ℂ × ℂ :=
  let p : ℂ × ℂ := (Complex.exp (x.1 * Complex.I) / (Real.sqrt (1 + c ^ 2 * ‖x.2‖ ^ 2) : ℂ),
    c * x.2 / (Real.sqrt (1 + c ^ 2 * ‖x.2‖ ^ 2) : ℂ))
  if b then (p.2, p.1) else p

/-- The tubes `Clasper.cliffordTube c b` seen in `ℝ × ℂ` through the stereographic projection
`Clasper.hopfProj`.  The core of the tube `b = false` is the circle
`t ↦ (-sin t, e^{it})/(√2 - cos t)`, and the tube `b = true` is the image of the tube `b = false`
under the half turn `(h, ζ) ↦ (h, -ζ)`. -/
def hopfTube (c : ℝ) (b : Bool) (x : ℝ × ℂ) : ℝ × ℂ :=
  (-(Real.sin x.1 + c * x.2.im) /
      (Real.sqrt (2 * (1 + c ^ 2 * ‖x.2‖ ^ 2)) - Real.cos x.1 - c * x.2.re),
    (if b then -1 else 1) * ((Complex.exp (x.1 * Complex.I) - c * x.2) /
      ((Real.sqrt (2 * (1 + c ^ 2 * ‖x.2‖ ^ 2)) - Real.cos x.1 - c * x.2.re : ℝ) : ℂ)))

/-- The two core circles of the Hopf link in `ℝ × ℂ`. -/
def hopfCores : Set (ℝ × ℂ) :=
  (Set.range fun t : ℝ => hopfTube 1 false (t, 0)) ∪ Set.range fun t : ℝ => hopfTube 1 true (t, 0)

/-- The denominator of `Clasper.hopfTube` is positive on the tube `|c| ‖w‖ < 1`. -/
theorem hopfTube_den_pos {c : ℝ} (t : ℝ) {w : ℂ} (h : |c| * ‖w‖ < 1) :
    0 < Real.sqrt (2 * (1 + c ^ 2 * ‖w‖ ^ 2)) - Real.cos t - c * w.re := by
  have h0 : 0 ≤ |c| * ‖w‖ := by positivity
  have h1 : c * w.re ≤ |c| * ‖w‖ := by
    calc c * w.re ≤ |c * w.re| := le_abs_self _
      _ = |c| * |w.re| := abs_mul _ _
      _ ≤ |c| * ‖w‖ := by gcongr; exact Complex.abs_re_le_norm w
  have h2 : c ^ 2 * ‖w‖ ^ 2 = (|c| * ‖w‖) ^ 2 := by rw [mul_pow, sq_abs]
  have h3 : 1 + |c| * ‖w‖ < Real.sqrt (2 * (1 + c ^ 2 * ‖w‖ ^ 2)) := by
    apply Real.lt_sqrt_of_sq_lt
    rw [h2]
    nlinarith [sq_nonneg (1 - |c| * ‖w‖), mul_pos (sub_pos.2 h) (sub_pos.2 h)]
  linarith [Real.cos_le_one t]

/-- The core of the tube `b = false` is the circle `t ↦ (-sin t, e^{it})/(√2 - cos t)`. -/
theorem hopfTube_false_zero (c t : ℝ) :
    hopfTube c false (t, 0) = (-Real.sin t / (Real.sqrt 2 - Real.cos t),
      Complex.exp (t * Complex.I) / ((Real.sqrt 2 - Real.cos t : ℝ) : ℂ)) := by
  simp [hopfTube]

/-- The tube `b = true` is the image of the tube `b = false` under the half turn
`(h, ζ) ↦ (h, -ζ)`. -/
theorem hopfTube_true (c : ℝ) (x : ℝ × ℂ) :
    hopfTube c true x = ((hopfTube c false x).1, -(hopfTube c false x).2) := by
  simp [hopfTube]

/-- The tubes are `2π`-periodic in the angle. -/
theorem hopfTube_add_two_pi (c : ℝ) (b : Bool) (t : ℝ) (w : ℂ) :
    hopfTube c b (t + 2 * Real.pi, w) = hopfTube c b (t, w) := by
  have h : Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) = Complex.exp (t * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [hopfTube, h, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- Scaling the disc coordinate by a real factor amounts to scaling the width of the tube. -/
theorem hopfTube_mul (c a : ℝ) (b : Bool) (t : ℝ) (w : ℂ) :
    hopfTube c b (t, (a : ℂ) * w) = hopfTube (c * a) b (t, w) := by
  have h1 : c ^ 2 * ‖(a : ℂ) * w‖ ^ 2 = (c * a) ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
    ring
  have h2 : c * ((a : ℂ) * w).im = c * a * w.im := by
    rw [Complex.im_ofReal_mul]; ring
  have h3 : c * ((a : ℂ) * w).re = c * a * w.re := by
    rw [Complex.re_ofReal_mul]; ring
  have h4 : (c : ℂ) * ((a : ℂ) * w) = ((c * a : ℝ) : ℂ) * w := by
    push_cast; ring
  simp only [hopfTube, h1, h2, h3, h4]

/-- The tubes are smooth where `|c| ‖w‖ < 1`. -/
theorem contDiffOn_hopfTube (c : ℝ) (b : Bool) :
    ContDiffOn ℝ ∞ (hopfTube c b) {x : ℝ × ℂ | |c| * ‖x.2‖ < 1} := by
  have hsq : ContDiff ℝ ∞ fun x : ℝ × ℂ => Real.sqrt (2 * (1 + c ^ 2 * ‖x.2‖ ^ 2)) := by
    refine ContDiff.sqrt ?_ fun x => ?_
    · exact contDiff_const.mul (contDiff_const.add
        (contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_snd)))
    · positivity
  have hd : ContDiff ℝ ∞ fun x : ℝ × ℂ =>
      Real.sqrt (2 * (1 + c ^ 2 * ‖x.2‖ ^ 2)) - Real.cos x.1 - c * x.2.re :=
    (hsq.sub (Real.contDiff_cos.comp contDiff_fst)).sub
      (contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_snd))
  have hd0 : ∀ x ∈ {x : ℝ × ℂ | |c| * ‖x.2‖ < 1},
      Real.sqrt (2 * (1 + c ^ 2 * ‖x.2‖ ^ 2)) - Real.cos x.1 - c * x.2.re ≠ 0 :=
    fun x hx => (hopfTube_den_pos x.1 hx).ne'
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℂ => -(Real.sin x.1 + c * x.2.im) :=
    ((Real.contDiff_sin.comp contDiff_fst).add
      (contDiff_const.mul (Complex.imCLM.contDiff.comp contDiff_snd))).neg
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℂ => Complex.exp (x.1 * Complex.I) - c * x.2 :=
    (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
      contDiff_const)).sub (contDiff_const.mul contDiff_snd)
  have hinv : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ =>
      (((Real.sqrt (2 * (1 + c ^ 2 * ‖x.2‖ ^ 2)) - Real.cos x.1 - c * x.2.re)⁻¹ : ℝ) : ℂ))
      {x : ℝ × ℂ | |c| * ‖x.2‖ < 1} :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hd.contDiffOn.inv hd0)
  have h3 : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => (Complex.exp (x.1 * Complex.I) - c * x.2) /
      ((Real.sqrt (2 * (1 + c ^ 2 * ‖x.2‖ ^ 2)) - Real.cos x.1 - c * x.2.re : ℝ) : ℂ))
      {x : ℝ × ℂ | |c| * ‖x.2‖ < 1} := by
    refine (hinv.mul h2.contDiffOn).congr fun x _ => ?_
    rw [Complex.ofReal_inv, div_eq_inv_mul]
  exact (h1.contDiffOn.div hd.contDiffOn hd0).prodMk (contDiffOn_const.mul h3)

/-- The derivative of the tube `b = false` across its core: the disc coordinate `w` moves the
point `(-sin t, e^{it})/(√2 - cos t)` of the core by `c/(√2 - cos t)` times
`Re w ((-sin t, e^{it})/(√2 - cos t) - (0, 1)) + Im w (-1, -i)` to first order. -/
theorem hasDerivAt_hopfTube_false (c t : ℝ) (w : ℂ) :
    HasDerivAt (fun ε : ℝ => hopfTube c false (t, (ε : ℂ) * w))
      ((c / (Real.sqrt 2 - Real.cos t)) •
        (w.re • ((-Real.sin t / (Real.sqrt 2 - Real.cos t),
            Complex.exp (t * Complex.I) / ((Real.sqrt 2 - Real.cos t : ℝ) : ℂ) - 1) : ℝ × ℂ) +
          w.im • ((-1, -Complex.I) : ℝ × ℂ))) 0 := by
  have hD : 0 < Real.sqrt 2 - Real.cos t := by
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith [Real.cos_le_one t]
  -- the denominator along the line
  have hg : HasDerivAt (fun ε : ℝ => 2 * (1 + c ^ 2 * ‖(ε : ℂ) * w‖ ^ 2)) 0 0 := by
    have h : ∀ ε : ℝ, 2 * (1 + c ^ 2 * ‖(ε : ℂ) * w‖ ^ 2) = 2 + (2 * c ^ 2 * ‖w‖ ^ 2) * ε ^ 2 := by
      intro ε
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    simp_rw [h]
    have := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (2 * c ^ 2 * ‖w‖ ^ 2)).const_add 2
    simpa using this
  have hs : HasDerivAt (fun ε : ℝ => Real.sqrt (2 * (1 + c ^ 2 * ‖(ε : ℂ) * w‖ ^ 2))) 0 0 := by
    have := hg.sqrt (by simp)
    simpa using this
  have hd : HasDerivAt (fun ε : ℝ => Real.sqrt (2 * (1 + c ^ 2 * ‖(ε : ℂ) * w‖ ^ 2)) -
      Real.cos t - c * ((ε : ℂ) * w).re) (-(c * w.re)) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ => c * ((ε : ℂ) * w).re) (c * w.re) 0 := by
      have h : ∀ ε : ℝ, c * ((ε : ℂ) * w).re = (c * w.re) * ε := by
        intro ε
        rw [Complex.re_ofReal_mul]
        ring
      simp_rw [h]
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (c * w.re)
    have h2 := (hs.sub_const (Real.cos t)).sub h1
    rw [zero_sub] at h2
    exact h2
  have hd0 : Real.sqrt (2 * (1 + c ^ 2 * ‖((0 : ℝ) : ℂ) * w‖ ^ 2)) - Real.cos t -
      c * (((0 : ℝ) : ℂ) * w).re = Real.sqrt 2 - Real.cos t := by
    simp
  -- the two numerators
  have hn1 : HasDerivAt (fun ε : ℝ => -(Real.sin t + c * ((ε : ℂ) * w).im)) (-(c * w.im)) 0 := by
    have h : ∀ ε : ℝ, -(Real.sin t + c * ((ε : ℂ) * w).im) = -Real.sin t + (-(c * w.im)) * ε := by
      intro ε
      rw [Complex.im_ofReal_mul]
      ring
    simp_rw [h]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-(c * w.im))).const_add (-Real.sin t)
  have hn2 : HasDerivAt (fun ε : ℝ => Complex.exp (t * Complex.I) - c * ((ε : ℂ) * w))
      (-(c * w)) 0 := by
    have h : ∀ ε : ℝ, Complex.exp (t * Complex.I) - c * ((ε : ℂ) * w) =
        Complex.exp (t * Complex.I) + (ε : ℂ) * (-(c * w)) := by
      intro ε
      ring
    simp_rw [h]
    have h2 : HasDerivAt (fun ε : ℝ => (ε : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
    simpa using (h2.mul_const (-(c * w))).const_add (Complex.exp (t * Complex.I))
  have hq1 := hn1.div hd (by rw [hd0]; exact hD.ne')
  have hq2 := hn2.div hd.ofReal_comp (by rw [hd0]; exact_mod_cast hD.ne')
  have hq := hq1.prodMk hq2
  simp only [hd0] at hq
  refine (hq.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with ε
    simp [hopfTube]
  · have hDc : ((Real.sqrt 2 - Real.cos t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Complex.ofReal_zero, zero_mul,
        Complex.zero_im, mul_zero, add_zero]
      field_simp
      ring
    · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Complex.real_smul,
        Complex.ofReal_zero, zero_mul, mul_zero, sub_zero]
      rw [show (-((c : ℂ) * w) : ℂ) = -((c : ℂ) * ((w.re : ℂ) + (w.im : ℂ) * Complex.I)) by
        rw [Complex.re_add_im], Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_mul]
      generalize ((Real.sqrt 2 - Real.cos t : ℝ) : ℂ) = D at hDc ⊢
      field_simp
      ring

end Clasper
