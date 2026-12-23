/-
The bridge between the two cores of the clasp: an embedding of a sector which is the thin tube
around one core at one end and the standard tube around the other core at the other end.
-/
import Canon.Lemmas.Clasper.HopfClasp.Planar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# The bridge of the clasp

`Clasper.claspBridge` maps the sector `Clasper.claspSector` of the points `(s, X + i 𝔶)`,
`0 < X < 11/2`, `|𝔶| < μ(X) / 10`, into `ℝ × ℂ`.  It is the composition of seven maps each of
which changes one coordinate: the planar part `Clasper.claspEarly` places the point in the plane
of index `τ = 𝔶 / μ(X)` at the angle `claspPsi` and the radius `claspRho`
(see `Canon.Lemmas.Clasper.HopfClasp.Planar`), and the spatial part `Clasper.claspLate` places
that plane in space, with a cut-off between the two families of planes and a shear near the
second core.

* `Clasper.smoothPosAt_claspBridge`: the bridge is smooth with positive Jacobian determinant;
* `Clasper.claspBridge_add_int`, `Clasper.claspBridge_inj`: it is periodic in `s` and injective
  up to the period;
* `Clasper.claspBridge_eq_polar`: for `X ≤ 3/2` it is the thin tube around the first core, in
  the coordinates `Clasper.claspPolar`;
* `Clasper.claspBridge_eq_flip`: for `5/2 ≤ X` it is the standard tube around the second core.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open SmoothReparam (step contDiff_step step_of_le step_of_ge step_nonneg step_le_one
  monotone_step)

noncomputable section

namespace Clasper

/-! ### The planar part of the bridge -/

theorem claspMu_pos {X : ℝ} (hX : 0 < X) : 0 < claspMu X := by
  have h0 := claspTheta_nonneg X
  have h1 := claspTheta_le_one X
  have e : claspMu X = (1 - claspTheta X) * X + claspTheta X * (5 / 2) := by
    unfold claspMu
    ring
  rw [e]
  rcases eq_or_lt_of_le h0 with h | h
  · rw [← h]
    simpa using hX
  · have := mul_nonneg (sub_nonneg.2 h1) hX.le
    have := mul_pos h (by norm_num : (0 : ℝ) < 5 / 2)
    linarith

theorem claspMu_of_le {X : ℝ} (hX : X ≤ 3 / 2) : claspMu X = X := by
  rw [claspMu, claspTheta_of_le hX]
  ring

theorem claspMu_of_ge {X : ℝ} (hX : 5 / 2 ≤ X) : claspMu X = 5 / 2 := by
  rw [claspMu, claspTheta_of_ge hX]
  ring

/-- The first map of the bridge: the transverse coordinate `𝔶` becomes the index
`τ = 𝔶 / μ(X)`. -/
def claspPar : ℝ × ℂ → ℝ × ℂ := updIm fun p => p.2.im / claspMu p.2.re

/-- The second map of the bridge: the angle `s` becomes the direction `ψ`. -/
def claspAng : ℝ × ℂ → ℝ × ℂ := updFst fun p => claspPsi p.1 p.2.re p.2.im

/-- The third map of the bridge: the parameter `X` becomes the radius `ϱ`. -/
def claspRad : ℝ × ℂ → ℝ × ℂ := updRe fun p => claspRho p.2.re p.2.im p.1

/-- The fourth map of the bridge: the point `(τ, u + i x)` with `x + i u` at the distance `ϱ`
from the centre `claspPole τ` in the direction `ψ`. -/
def claspPol (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.2.im, (((claspPole p.2.im).im + p.2.re * Real.sin p.1 : ℝ) : ℂ) +
    (((claspPole p.2.im).re + p.2.re * Real.cos p.1 : ℝ) : ℂ) * Complex.I)

@[simp] theorem claspPol_fst (p : ℝ × ℂ) : (claspPol p).1 = p.2.im := rfl

@[simp] theorem claspPol_snd_re (p : ℝ × ℂ) :
    (claspPol p).2.re = (claspPole p.2.im).im + p.2.re * Real.sin p.1 :=
  re_ofReal_add_ofReal_mul_I _ _

@[simp] theorem claspPol_snd_im (p : ℝ × ℂ) :
    (claspPol p).2.im = (claspPole p.2.im).re + p.2.re * Real.cos p.1 :=
  im_ofReal_add_ofReal_mul_I _ _

section Smooth

attribute [local fun_prop] contDiff_complex_re contDiff_complex_im contDiff_complex_ofReal
  contDiff_complex_conj contDiff_complex_exp Real.contDiff_sin Real.contDiff_cos
  contDiffAt_claspPole contDiffAt_claspMu

/-- The point `(τ, u + i x)` with `x + i u` at the distance `ϱ` from a centre in the direction
`ψ` depends smoothly on the centre and on `(ψ, ϱ + i τ)`. -/
theorem contDiffAt_polar_of_centre {C : ℝ × ℂ → ℂ} {p : ℝ × ℂ} (hC : ContDiffAt ℝ ∞ C p) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => (q.2.im, (((C q).im + q.2.re * Real.sin q.1 : ℝ) : ℂ) +
      (((C q).re + q.2.re * Real.cos q.1 : ℝ) : ℂ) * Complex.I)) p := by
  fun_prop

/-- A point at a fixed displacement from a centre depends smoothly on the parameter of the
centre. -/
theorem contDiffAt_add_of_centre {C : ℝ → ℂ} {t a b : ℝ} (hC : ContDiffAt ℝ ∞ C t) :
    ContDiffAt ℝ ∞ (fun t : ℝ => (((C t).im + a : ℝ) : ℂ) +
      (((C t).re + b : ℝ) : ℂ) * Complex.I) t := by
  fun_prop

theorem smoothPosAt_claspPar {p : ℝ × ℂ} (hp : 0 < p.2.re) : SmoothPosAt claspPar p := by
  have hμ := claspMu_pos hp
  refine smoothPosAt_updIm (m := 1 / claspMu p.2.re) (by positivity) ?_ ?_
  · have := hμ.ne'
    fun_prop (disch := assumption)
  · refine Filter.Eventually.of_forall fun a => ?_
    simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    apply le_of_eq
    simp only [mul_zero, sub_zero, add_zero, mul_one]
    ring

theorem smoothPosAt_claspAng {p : ℝ × ℂ} (hτ : |p.2.im| ≤ 1 / 10) (h0 : 0 ≤ p.2.re)
    (h1 : p.2.re ≤ 11 / 2) : SmoothPosAt claspAng p := by
  obtain ⟨d, hd, h⟩ := exists_hasDerivAt_claspPsi hτ h0 h1 p.1
  refine smoothPosAt_updFst_of_hasDerivAt hd ?_ h
  exact contDiffAt_claspPsi (by fun_prop) (by fun_prop) (by fun_prop) hτ h0 h1

theorem smoothPosAt_claspRad {p : ℝ × ℂ} (hτ : |p.2.im| ≤ 1 / 10) (h0 : 0 ≤ p.2.re)
    (h1 : p.2.re < 11 / 2) : SmoothPosAt claspRad p := by
  refine smoothPosAt_updRe (m := 1 / 100) (by norm_num) ?_ ?_
  · exact contDiffAt_claspRho (by fun_prop) (by fun_prop) (by fun_prop) hτ h0 h1.le
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h1)] with a ha
    simp only [Complex.add_im, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, add_zero]
    have := claspRho_strongMono hτ p.1 (X := p.2.re) (Y := p.2.re + a) ⟨h0, h1.le⟩
      ⟨by linarith [ha.1], by linarith [ha.2]⟩ (by linarith [ha.1])
    linarith

theorem smoothPosAt_claspPol {p : ℝ × ℂ} (hp : 0 < p.2.re) : SmoothPosAt claspPol p := by
  have hc : ContDiffAt ℝ ∞ claspPol p :=
    contDiffAt_polar_of_centre (C := fun q => claspPole q.2.im)
      (contDiffAt_claspPole (by fun_prop))
  refine ⟨hc, ?_⟩
  have hd : DifferentiableAt ℝ claspPol p := hc.differentiableAt (by simp)
  -- the partial derivatives
  have h₀ : HasDerivAt (fun t : ℝ => claspPol (t, p.2))
      (0, ((p.2.re * Real.cos p.1 : ℝ) : ℂ) + ((p.2.re * -Real.sin p.1 : ℝ) : ℂ) * Complex.I)
      p.1 := by
    have a1 := (((Real.hasDerivAt_sin p.1).const_mul p.2.re).const_add
      (claspPole p.2.im).im).ofReal_comp
    have a2 := (((Real.hasDerivAt_cos p.1).const_mul p.2.re).const_add
      (claspPole p.2.im).re).ofReal_comp
    exact HasDerivAt.prodMk (hasDerivAt_const p.1 p.2.im) (a1.add (a2.mul_const Complex.I))
  have h₁ : HasDerivAt (fun t : ℝ => claspPol (p.1, (t : ℂ) + (p.2.im : ℂ) * Complex.I))
      (0, ((Real.sin p.1 : ℝ) : ℂ) + ((Real.cos p.1 : ℝ) : ℂ) * Complex.I) p.2.re := by
    have e : (fun t : ℝ => claspPol (p.1, (t : ℂ) + (p.2.im : ℂ) * Complex.I)) = fun t : ℝ =>
        (p.2.im, (((claspPole p.2.im).im + t * Real.sin p.1 : ℝ) : ℂ) +
          (((claspPole p.2.im).re + t * Real.cos p.1 : ℝ) : ℂ) * Complex.I) := by
      funext t
      simp only [claspPol, re_ofReal_add_ofReal_mul_I, im_ofReal_add_ofReal_mul_I]
    rw [e]
    have a1 := (((hasDerivAt_id p.2.re).mul_const (Real.sin p.1)).const_add
      (claspPole p.2.im).im).ofReal_comp
    have a2 := (((hasDerivAt_id p.2.re).mul_const (Real.cos p.1)).const_add
      (claspPole p.2.im).re).ofReal_comp
    refine (HasDerivAt.prodMk (hasDerivAt_const p.2.re p.2.im)
      (a1.add (a2.mul_const Complex.I))).congr_deriv ?_
    simp
  obtain ⟨c, h₂⟩ : ∃ c : ℂ, HasDerivAt (fun t : ℝ => claspPol (p.1, (p.2.re : ℂ) +
      (t : ℂ) * Complex.I)) (1, c) p.2.im := by
    have e : (fun t : ℝ => claspPol (p.1, (p.2.re : ℂ) + (t : ℂ) * Complex.I)) = fun t : ℝ =>
        (t, (((claspPole t).im + p.2.re * Real.sin p.1 : ℝ) : ℂ) +
          (((claspPole t).re + p.2.re * Real.cos p.1 : ℝ) : ℂ) * Complex.I) := by
      funext t
      simp only [claspPol, re_ofReal_add_ofReal_mul_I, im_ofReal_add_ofReal_mul_I]
    rw [e]
    have hdiff : DifferentiableAt ℝ (fun t : ℝ =>
        (((claspPole t).im + p.2.re * Real.sin p.1 : ℝ) : ℂ) +
          (((claspPole t).re + p.2.re * Real.cos p.1 : ℝ) : ℂ) * Complex.I) p.2.im := by
      have : ContDiffAt ℝ ∞ (fun t : ℝ =>
          (((claspPole t).im + p.2.re * Real.sin p.1 : ℝ) : ℂ) +
            (((claspPole t).re + p.2.re * Real.cos p.1 : ℝ) : ℂ) * Complex.I) p.2.im := by
        have hcen : ContDiffAt ℝ ∞ (fun t : ℝ => claspPole t) p.2.im := by
          have := contDiffAt_claspPole (p := ((0 : ℝ), (p.2.im : ℂ) * Complex.I))
            (τ := fun q => q.2.im) (by fun_prop)
          have h2 : ContDiffAt ℝ ∞ (fun t : ℝ => (((0 : ℝ), (t : ℂ) * Complex.I) : ℝ × ℂ))
              p.2.im := by fun_prop
          have h3 := ContDiffAt.comp (x := p.2.im) (g := fun q : ℝ × ℂ => claspPole q.2.im)
            (f := fun t : ℝ => (((0 : ℝ), (t : ℂ) * Complex.I) : ℝ × ℂ)) this h2
          refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
          simp
        exact contDiffAt_add_of_centre hcen
      exact this.differentiableAt (by simp)
    exact ⟨_, HasDerivAt.prodMk (hasDerivAt_id p.2.im) hdiff.hasDerivAt⟩
  rw [det_fderiv_of_hasDerivAt hd h₀ h₁ h₂]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have := Real.sin_sq_add_cos_sq p.1
  nlinarith

end Smooth

/-! ### The planar part of the bridge on the sector -/

/-- The domain of the bridge: the points `(s, X + i 𝔶)` with `0 < X < 11/2` and
`|𝔶| < μ(X) / 10`. -/
def claspSector : Set (ℝ × ℂ) :=
  {p | 0 < p.2.re ∧ p.2.re < 11 / 2 ∧ |p.2.im| < claspMu p.2.re / 10}

/-- The index `τ = 𝔶 / μ(X)` of a point `(s, X + i 𝔶)`. -/
def claspIndex (p : ℝ × ℂ) : ℝ := p.2.im / claspMu p.2.re

/-- The direction `ψ` of a point `(s, X + i 𝔶)`. -/
def claspAngle (p : ℝ × ℂ) : ℝ := claspPsi p.1 p.2.re (claspIndex p)

/-- The radius `ϱ` of a point `(s, X + i 𝔶)`. -/
def claspRadius (p : ℝ × ℂ) : ℝ := claspRho p.2.re (claspIndex p) (claspAngle p)

/-- The planar part of the bridge: `(s, X + i 𝔶) ↦ (τ, u + i x)`. -/
def claspEarly : ℝ × ℂ → ℝ × ℂ := claspPol ∘ claspRad ∘ claspAng ∘ claspPar

theorem abs_claspIndex_lt {p : ℝ × ℂ} (hp : p ∈ claspSector) : |claspIndex p| < 1 / 10 := by
  obtain ⟨h0, -, h2⟩ := hp
  have hμ := claspMu_pos h0
  rw [claspIndex, abs_div, abs_of_pos hμ, div_lt_iff₀ hμ]
  linarith

theorem isOpen_claspSector : IsOpen claspSector := by
  have hμ : Continuous fun p : ℝ × ℂ => claspMu p.2.re := by
    unfold claspMu claspTheta
    have := (contDiff_step (3 / 2) (5 / 2)).continuous
    fun_prop
  have h1 : Continuous fun p : ℝ × ℂ => p.2.re := by fun_prop
  have h2 : Continuous fun p : ℝ × ℂ => |p.2.im| := by fun_prop
  exact (isOpen_lt continuous_const h1).inter
    ((isOpen_lt h1 continuous_const).inter (isOpen_lt h2 (hμ.div_const _)))

@[simp] theorem claspEarly_fst (p : ℝ × ℂ) : (claspEarly p).1 = claspIndex p := by
  simp [claspEarly, claspRad, claspAng, claspPar, claspIndex]

theorem claspEarly_snd_re (p : ℝ × ℂ) : (claspEarly p).2.re =
    (claspPole (claspIndex p)).im + claspRadius p * Real.sin (claspAngle p) := by
  simp [claspEarly, claspRad, claspAng, claspPar, claspIndex, claspRadius, claspAngle]

theorem claspEarly_snd_im (p : ℝ × ℂ) : (claspEarly p).2.im =
    (claspPole (claspIndex p)).re + claspRadius p * Real.cos (claspAngle p) := by
  simp [claspEarly, claspRad, claspAng, claspPar, claspIndex, claspRadius, claspAngle]

theorem claspRadius_pos {p : ℝ × ℂ} (hp : p ∈ claspSector) : 0 < claspRadius p :=
  claspRho_pos (abs_claspIndex_lt hp).le _ hp.1 hp.2.1.le

theorem smoothPosAt_claspEarly {p : ℝ × ℂ} (hp : p ∈ claspSector) :
    SmoothPosAt claspEarly p := by
  have hτ := (abs_claspIndex_lt hp).le
  obtain ⟨h0, h1, -⟩ := hp
  have hpar := smoothPosAt_claspPar h0
  have hang : SmoothPosAt claspAng (claspPar p) :=
    smoothPosAt_claspAng (by simpa [claspPar, claspIndex] using hτ)
      (by simpa [claspPar] using h0.le) (by simpa [claspPar] using h1.le)
  have hrad : SmoothPosAt claspRad (claspAng (claspPar p)) :=
    smoothPosAt_claspRad (by simpa [claspPar, claspAng, claspIndex] using hτ)
      (by simpa [claspPar, claspAng] using h0.le) (by simpa [claspPar, claspAng] using h1)
  have hpol : SmoothPosAt claspPol (claspRad (claspAng (claspPar p))) := by
    refine smoothPosAt_claspPol ?_
    have := claspRho_pos hτ (claspPsi p.1 p.2.re (claspIndex p)) h0 h1.le
    simpa [claspPar, claspAng, claspRad, claspIndex] using this
  exact SmoothPosAt.comp (F := claspRad ∘ claspAng ∘ claspPar) hpol
    (SmoothPosAt.comp (F := claspAng ∘ claspPar) hrad (hang.comp hpar))

/-- The planar part of the bridge is periodic in the angle. -/
theorem claspEarly_add_int (s : ℝ) (v : ℂ) (n : ℤ) :
    claspEarly (s + n * (2 * Real.pi), v) = claspEarly (s, v) := by
  refine prod_complex_ext ?_ ?_ ?_
  · simp [claspIndex]
  · simp only [claspEarly_snd_re, claspRadius, claspAngle, claspIndex, claspPsi_add_int,
      claspRho_add_int, Real.sin_add_int_mul_two_pi]
  · simp only [claspEarly_snd_im, claspRadius, claspAngle, claspIndex, claspPsi_add_int,
      claspRho_add_int, Real.cos_add_int_mul_two_pi]

/-- The planar part of the bridge is injective on the sector, up to the period of the angle. -/
theorem claspEarly_inj {p p' : ℝ × ℂ} (hp : p ∈ claspSector) (hp' : p' ∈ claspSector)
    (h : claspEarly p = claspEarly p') :
    p.2 = p'.2 ∧ ∃ n : ℤ, p'.1 = p.1 + n * (2 * Real.pi) := by
  have hτ := (abs_claspIndex_lt hp).le
  have hϱ := claspRadius_pos hp
  have hϱ' := claspRadius_pos hp'
  have e1 : claspIndex p = claspIndex p' := by
    have := congrArg Prod.fst h
    simpa using this
  have e2 := congrArg (fun q : ℝ × ℂ => q.2.re) h
  have e3 := congrArg (fun q : ℝ × ℂ => q.2.im) h
  simp only [claspEarly_snd_re, claspEarly_snd_im, ← e1] at e2 e3
  have e2' : claspRadius p * Real.sin (claspAngle p) =
      claspRadius p' * Real.sin (claspAngle p') := by linarith
  have e3' : claspRadius p * Real.cos (claspAngle p) =
      claspRadius p' * Real.cos (claspAngle p') := by linarith
  have eϱ : claspRadius p = claspRadius p' := by
    have h1 := Real.sin_sq_add_cos_sq (claspAngle p)
    have h2 := Real.sin_sq_add_cos_sq (claspAngle p')
    have h3 : claspRadius p ^ 2 = claspRadius p' ^ 2 := by
      have : claspRadius p ^ 2 = (claspRadius p * Real.sin (claspAngle p)) ^ 2 +
          (claspRadius p * Real.cos (claspAngle p)) ^ 2 := by
        linear_combination -(claspRadius p ^ 2) * h1
      rw [this, e2', e3']
      linear_combination (claspRadius p' ^ 2) * h2
    nlinarith
  rw [← eϱ] at e2' e3'
  have es : Real.sin (claspAngle p) = Real.sin (claspAngle p') :=
    mul_left_cancel₀ hϱ.ne' e2'
  have ec : Real.cos (claspAngle p) = Real.cos (claspAngle p') :=
    mul_left_cancel₀ hϱ.ne' e3'
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj ec.symm
    es.symm)
  have hψ : claspAngle p' = claspAngle p + n * (2 * Real.pi) := by linarith
  -- the parameters `X` agree
  have eX : p.2.re = p'.2.re := by
    have h1 : claspRho p.2.re (claspIndex p) (claspAngle p) =
        claspRho p'.2.re (claspIndex p) (claspAngle p) := by
      have := eϱ
      rw [claspRadius, claspRadius, hψ, claspRho_add_int, ← e1] at this
      exact this
    have hX : p.2.re ∈ Set.Icc (0 : ℝ) (11 / 2) := ⟨hp.1.le, hp.2.1.le⟩
    have hX' : p'.2.re ∈ Set.Icc (0 : ℝ) (11 / 2) := ⟨hp'.1.le, hp'.2.1.le⟩
    rcases le_total p.2.re p'.2.re with hle | hle
    · have := claspRho_strongMono hτ (claspAngle p) hX hX' hle
      linarith
    · have := claspRho_strongMono hτ (claspAngle p) hX' hX hle
      linarith
  -- the angles agree up to the period
  have es' : p'.1 = p.1 + n * (2 * Real.pi) := by
    have h1 : claspPsi p'.1 p.2.re (claspIndex p) =
        claspPsi (p.1 + n * (2 * Real.pi)) p.2.re (claspIndex p) := by
      have := hψ
      rw [claspAngle, claspAngle, ← e1, ← eX] at this
      rw [claspPsi_add_int]
      exact this
    exact (strictMono_claspPsi hτ hp.1.le hp.2.1.le).injective h1
  refine ⟨Complex.ext eX ?_, n, es'⟩
  have hμ := claspMu_pos hp.1
  have h1 : p.2.im = claspIndex p * claspMu p.2.re := by
    rw [claspIndex, div_mul_cancel₀ _ hμ.ne']
  have h2 : p'.2.im = claspIndex p' * claspMu p'.2.re := by
    rw [claspIndex, div_mul_cancel₀ _ (claspMu_pos hp'.1).ne']
  rw [h1, h2, e1, eX]

/-! ### The planar part of the bridge: position and ends -/

theorem claspRho_le_radTwo {X τ : ℝ} (hτ : |τ| ≤ 1 / 10) (h0 : 0 ≤ X) (h1 : X ≤ 11 / 2)
    (ψ : ℝ) : claspRho X τ ψ ≤ claspRadTwo X τ (Complex.exp ((ψ : ℂ) * Complex.I)) := by
  have hen := norm_exp_ofReal_mul_I' ψ
  obtain ⟨-, hE⟩ := claspRadOne_bounds hτ hen
  have hC := claspRadTwo_ge hτ h0 h1 hen
  have hθ0 := claspTheta_nonneg X
  have hθ1 := claspTheta_le_one X
  have hE0 : 0 ≤ claspRadOne τ (Complex.exp ((ψ : ℂ) * Complex.I)) :=
    le_trans (by norm_num) (claspRadOne_bounds hτ hen).1
  have h2 : X / 20 * claspRadOne τ (Complex.exp ((ψ : ℂ) * Complex.I)) ≤ 1 / 2 := by
    nlinarith
  rw [claspRho]
  nlinarith

/-- The planar point of the bridge lies in the disc bounded by the parallel of the second
core. -/
theorem claspEarly_mem_disc {p : ℝ × ℂ} (hp : p ∈ claspSector) :
    ((claspEarly p).2.im - 21 / 5) ^ 2 + ((claspEarly p).2.re + claspIndex p / 40) ^ 2 ≤
      claspLen p.2.re ^ 2 := by
  have hτ := (abs_claspIndex_lt hp).le
  have hϱ0 := (claspRadius_pos hp).le
  have hϱ : claspRadius p ≤ claspRadTwo p.2.re (claspIndex p)
      (Complex.exp ((claspAngle p : ℂ) * Complex.I)) :=
    claspRho_le_radTwo hτ hp.1.le hp.2.1.le _
  have hD := normSq_claspOffset_lt hτ hp.1.le hp.2.1.le
  rw [claspEarly_snd_re, claspEarly_snd_im]
  set τ := claspIndex p
  set ψ := claspAngle p
  set ϱ := claspRadius p
  set D := claspOffset τ with hDdef
  have hDre : D.re = 21 / 5 - (claspPole τ).re := rfl
  have hDim : D.im = -τ / 40 - (claspPole τ).im := rfl
  have hcs := Real.sin_sq_add_cos_sq ψ
  have hg : (D * conj (Complex.exp ((ψ : ℂ) * Complex.I))).re =
      D.re * Real.cos ψ + D.im * Real.sin ψ := by
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ring
  rw [claspRadTwo, hg] at hϱ
  rw [Complex.normSq_apply] at hD
  set g := D.re * Real.cos ψ + D.im * Real.sin ψ with hgdef
  have hrad : 0 ≤ g ^ 2 + claspLen p.2.re ^ 2 - Complex.normSq D := by
    rw [Complex.normSq_apply]
    nlinarith [sq_nonneg g]
  set S := Real.sqrt (g ^ 2 + claspLen p.2.re ^ 2 - Complex.normSq D) with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hSsq : S ^ 2 = g ^ 2 + claspLen p.2.re ^ 2 - Complex.normSq D := Real.sq_sqrt hrad
  rw [Complex.normSq_apply] at hSsq
  have hSg : |g| ≤ S := by
    apply abs_le_of_sq_le_sq _ hS0
    nlinarith
  have hSg' := abs_le.1 hSg
  have key : ((claspPole τ).re + ϱ * Real.cos ψ - 21 / 5) ^ 2 +
      ((claspPole τ).im + ϱ * Real.sin ψ + τ / 40) ^ 2 =
      (ϱ - g) ^ 2 - S ^ 2 + claspLen p.2.re ^ 2 := by
    rw [hSsq, hgdef, hDre, hDim]
    linear_combination (ϱ ^ 2) * hcs
  rw [key]
  nlinarith

theorem claspLen_le {X : ℝ} (h1 : X ≤ 11 / 2) : claspLen X ≤ 403 / 200 := by
  unfold claspLen
  linarith

/-- The planar point of the bridge has `x > 1`. -/
theorem two_lt_claspEarly_im {p : ℝ × ℂ} (hp : p ∈ claspSector) :
    2 < (claspEarly p).2.im := by
  have h := claspEarly_mem_disc hp
  have hl := claspLen_le hp.2.1.le
  have hl0 := (claspLen_bounds hp.1.le hp.2.1.le).1
  nlinarith [sq_nonneg ((claspEarly p).2.re + claspIndex p / 40)]

/-- Near the first core, the planar point of the bridge is the point of the meridian circle. -/
theorem claspEarly_of_le {p : ℝ × ℂ} (hp : p ∈ claspSector) (hX : p.2.re ≤ 3 / 2) :
    (claspEarly p).2.re = (claspPole (claspIndex p)).im +
        p.2.re / 20 * (claspIndex p * Real.cos p.1 + claspRt (claspIndex p) * Real.sin p.1) ∧
      (claspEarly p).2.im = (claspPole (claspIndex p)).re + p.2.re / 20 * Real.cos p.1 := by
  have hτ := (abs_claspIndex_lt hp).le
  have h := claspRho_mul_exp_of_theta_zero (s := p.1) (claspTheta_of_le hX) hτ
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.re_ofReal_mul] at hre
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Complex.im_ofReal_mul] at him
  rw [claspEarly_snd_re, claspEarly_snd_im]
  exact ⟨by rw [claspRadius, claspAngle, him]; rfl, by rw [claspRadius, claspAngle, hre]; rfl⟩

/-- Near the second core, the planar point of the bridge is the point of the parallel. -/
theorem claspEarly_of_ge {p : ℝ × ℂ} (hp : p ∈ claspSector) (hX : 5 / 2 ≤ p.2.re) :
    (claspEarly p).2.re = -claspIndex p / 40 + claspLen p.2.re * Real.sin p.1 ∧
      (claspEarly p).2.im = 21 / 5 + claspLen p.2.re * Real.cos p.1 := by
  have hτ := (abs_claspIndex_lt hp).le
  have h := claspRho_mul_exp_of_theta_one (s := p.1) (claspTheta_of_ge hX) hτ hp.1.le hp.2.1.le
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, claspDirTwo, Complex.add_re,
    Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at hre
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, claspDirTwo, Complex.add_im,
    Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at him
  have hDre : (claspOffset (claspIndex p)).re = 21 / 5 - (claspPole (claspIndex p)).re := rfl
  have hDim : (claspOffset (claspIndex p)).im =
      -claspIndex p / 40 - (claspPole (claspIndex p)).im := rfl
  rw [claspEarly_snd_re, claspEarly_snd_im]
  constructor
  · rw [claspRadius, claspAngle, him, hDim]
    ring
  · rw [claspRadius, claspAngle, hre, hDre]
    ring

/-! ### The spatial part of the bridge -/

/-- The cut-off between the two families of planes: `0` near the first core, `1` away from
it, as a function of the slanted coordinates `(x, u)`. -/
def claspCut (x u : ℝ) : ℝ := step (9 / 100) (9 / 25) ((x - 3) ^ 2 + u ^ 2)

/-- The coordinate `c = y - h` of the point of slanted coordinates `(x, u)` in the plane of
index `τ`, for a point `(τ, u + i x)`. -/
def claspGamFun (p : ℝ × ℂ) : ℝ :=
  (2 * (1 - claspCut p.2.im p.2.re) * (p.2.im - 1) + claspCut p.2.im p.2.re / 20) * p.1 +
    (2 * claspCut p.2.im p.2.re - 1) * p.2.re

/-- The fifth map of the bridge: the index `τ` becomes the coordinate `c`. -/
def claspGam : ℝ × ℂ → ℝ × ℂ := updFst claspGamFun

/-- The sixth map of the bridge: `(c, u + i x) ↦ ((u - c) / 2, x + i (u + c) / 2)`. -/
def claspLift (p : ℝ × ℂ) : ℝ × ℂ :=
  ((p.2.re - p.1) / 2, ((p.2.im : ℝ) : ℂ) + (((p.2.re + p.1) / 2 : ℝ) : ℂ) * Complex.I)

/-- The cut-off of the shear: `1` for `361/100 ≤ r ≤ 441/100`, `0` for `r ≤ 81/25` and for
`121/25 ≤ r`. -/
def claspRing (r : ℝ) : ℝ := step (81 / 25) (361 / 100) r * (1 - step (441 / 100) (121 / 25) r)

/-- The height by which the shear lowers the points over `ζ`: near the parallels of the second
core it is the height of the core. -/
def claspWave (ζ : ℂ) : ℝ :=
  claspRing ((21 / 5 - ζ.re) ^ 2 + ζ.im ^ 2) * (ζ.im ^ 3 - 3 * (21 / 5 - ζ.re) ^ 2 * ζ.im) /
    (4 * Real.sqrt ((21 / 5 - ζ.re) ^ 2 + ζ.im ^ 2) ^ 3)

/-- The seventh map of the bridge: the vertical shear by `claspWave`. -/
def claspShear : ℝ × ℂ → ℝ × ℂ := updFst fun p => p.1 - claspWave p.2

/-- The spatial part of the bridge: `(τ, u + i x) ↦ (h, x + i y)`. -/
def claspLate : ℝ × ℂ → ℝ × ℂ := claspShear ∘ claspLift ∘ claspGam

@[simp] theorem claspLift_fst (p : ℝ × ℂ) : (claspLift p).1 = (p.2.re - p.1) / 2 := rfl

@[simp] theorem claspLift_snd_re (p : ℝ × ℂ) : (claspLift p).2.re = p.2.im :=
  re_ofReal_add_ofReal_mul_I _ _

@[simp] theorem claspLift_snd_im (p : ℝ × ℂ) : (claspLift p).2.im = (p.2.re + p.1) / 2 :=
  im_ofReal_add_ofReal_mul_I _ _

theorem claspLate_snd_re (p : ℝ × ℂ) : (claspLate p).2.re = p.2.im := by
  simp [claspLate, claspShear, claspGam]

theorem claspLate_snd_im (p : ℝ × ℂ) : (claspLate p).2.im = (p.2.re + claspGamFun p) / 2 := by
  simp [claspLate, claspShear, claspGam]

theorem claspLate_fst (p : ℝ × ℂ) :
    (claspLate p).1 = (p.2.re - claspGamFun p) / 2 - claspWave (claspLate p).2 := by
  simp [claspLate, claspShear, claspGam]

theorem claspCut_nonneg (x u : ℝ) : 0 ≤ claspCut x u := step_nonneg _ _ _

theorem claspCut_le_one (x u : ℝ) : claspCut x u ≤ 1 := step_le_one _ _ _

theorem claspRing_nonneg (r : ℝ) : 0 ≤ claspRing r :=
  mul_nonneg (step_nonneg _ _ _) (sub_nonneg.2 (step_le_one _ _ _))

theorem claspRing_le_one (r : ℝ) : claspRing r ≤ 1 := by
  have h1 := step_nonneg (81 / 25) (361 / 100) r
  have h2 := step_le_one (81 / 25) (361 / 100) r
  have h3 := step_nonneg (441 / 100) (121 / 25) r
  have h4 := step_le_one (441 / 100) (121 / 25) r
  unfold claspRing
  nlinarith

theorem claspRing_of_le {r : ℝ} (h : r ≤ 81 / 25) : claspRing r = 0 := by
  rw [claspRing, step_of_le (by norm_num) h, zero_mul]

theorem claspRing_of_mem {r : ℝ} (h1 : 361 / 100 ≤ r) (h2 : r ≤ 441 / 100) : claspRing r = 1 := by
  rw [claspRing, step_of_ge (by norm_num) h1, step_of_le (by norm_num) h2]
  norm_num

theorem claspWave_of_le {ζ : ℂ} (h : (21 / 5 - ζ.re) ^ 2 + ζ.im ^ 2 ≤ 81 / 25) :
    claspWave ζ = 0 := by
  rw [claspWave, claspRing_of_le h, zero_mul, zero_div]

/-- The shear is bounded by `1/4`. -/
theorem abs_claspWave_le (ζ : ℂ) : |claspWave ζ| ≤ 1 / 4 := by
  set a := 21 / 5 - ζ.re
  set b := ζ.im
  set r := a ^ 2 + b ^ 2 with hr
  have hr0 : 0 ≤ r := by positivity
  rcases eq_or_lt_of_le hr0 with h | h
  · rw [claspWave, ← hr, ← h]
    simp
  · have hs : 0 < Real.sqrt r := Real.sqrt_pos.2 h
    have hs2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0
    have hnum : |b ^ 3 - 3 * a ^ 2 * b| ≤ Real.sqrt r ^ 3 := by
      apply abs_le_of_sq_le_sq _ (by positivity)
      have : (Real.sqrt r ^ 3) ^ 2 = r ^ 3 := by
        calc (Real.sqrt r ^ 3) ^ 2 = (Real.sqrt r ^ 2) ^ 3 := by ring
          _ = r ^ 3 := by rw [hs2]
      rw [this, hr]
      nlinarith [sq_nonneg (a ^ 3 - 3 * a * b ^ 2)]
    rw [claspWave, ← hr, abs_div, abs_mul, abs_of_nonneg (claspRing_nonneg r),
      abs_of_pos (by positivity : 0 < 4 * Real.sqrt r ^ 3), div_le_iff₀ (by positivity)]
    have h1 := claspRing_le_one r
    have h2 := claspRing_nonneg r
    have h3 : (0 : ℝ) ≤ |b ^ 3 - 3 * a ^ 2 * b| := abs_nonneg _
    nlinarith [pow_pos hs 3]

/-- Over the points `ζ` with `0 ≤ Im ζ` and `(Im ζ)² ≤ 3 (21/5 - Re ζ)²` the shear is
nonpositive. -/
theorem claspWave_nonpos {ζ : ℂ} (h1 : 0 ≤ ζ.im) (h2 : ζ.im ^ 2 ≤ 3 * (21 / 5 - ζ.re) ^ 2) :
    claspWave ζ ≤ 0 := by
  rw [claspWave]
  apply div_nonpos_of_nonpos_of_nonneg
  · apply mul_nonpos_of_nonneg_of_nonpos (claspRing_nonneg _)
    nlinarith
  · positivity

/-- Over the points `ζ` with `Im ζ ≤ 0` and `(Im ζ)² ≤ 3 (21/5 - Re ζ)²` the shear is
nonnegative. -/
theorem claspWave_nonneg {ζ : ℂ} (h1 : ζ.im ≤ 0) (h2 : ζ.im ^ 2 ≤ 3 * (21 / 5 - ζ.re) ^ 2) :
    0 ≤ claspWave ζ := by
  rw [claspWave]
  apply div_nonneg
  · apply mul_nonneg (claspRing_nonneg _)
    nlinarith
  · positivity

section Smooth

attribute [local fun_prop] contDiff_complex_re contDiff_complex_im contDiff_complex_ofReal
  contDiff_step ContDiffAt.sqrt

theorem contDiffAt_claspWave (ζ : ℂ) : ContDiffAt ℝ ∞ claspWave ζ := by
  rcases lt_or_ge ((21 / 5 - ζ.re) ^ 2 + ζ.im ^ 2) (81 / 25) with h | h
  · have hc : Continuous fun ζ : ℂ => (21 / 5 - ζ.re) ^ 2 + ζ.im ^ 2 := by fun_prop
    have : claspWave =ᶠ[𝓝 ζ] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h] with z hz
      exact claspWave_of_le (le_of_lt hz)
    exact contDiffAt_const.congr_of_eventuallyEq this
  · have h1 : (21 / 5 - ζ.re) ^ 2 + ζ.im ^ 2 ≠ 0 := by linarith
    have h2 : 4 * Real.sqrt ((21 / 5 - ζ.re) ^ 2 + ζ.im ^ 2) ^ 3 ≠ 0 := by
      have : 0 < Real.sqrt ((21 / 5 - ζ.re) ^ 2 + ζ.im ^ 2) := Real.sqrt_pos.2 (by linarith)
      positivity
    unfold claspWave claspRing
    fun_prop (disch := assumption)

theorem contDiffAt_claspGamFun (p : ℝ × ℂ) : ContDiffAt ℝ ∞ claspGamFun p := by
  unfold claspGamFun claspCut
  fun_prop

theorem smoothPosAt_claspGam {p : ℝ × ℂ} (hp : 1 < p.2.im) : SmoothPosAt claspGam p := by
  have h0 := claspCut_nonneg p.2.im p.2.re
  have h1 := claspCut_le_one p.2.im p.2.re
  have hA : 0 < 2 * (1 - claspCut p.2.im p.2.re) * (p.2.im - 1) + claspCut p.2.im p.2.re / 20 := by
    rcases eq_or_lt_of_le h1 with h | h
    · rw [h]
      norm_num
    · have := mul_pos (sub_pos.2 h) (sub_pos.2 hp)
      linarith
  refine smoothPosAt_updFst hA (contDiffAt_claspGamFun p) (Filter.Eventually.of_forall fun a => ?_)
  simp only [claspGamFun]
  apply le_of_eq
  ring

theorem smoothPosAt_claspLift (p : ℝ × ℂ) : SmoothPosAt claspLift p := by
  have hc : ContDiffAt ℝ ∞ claspLift p := by
    unfold claspLift
    fun_prop
  refine ⟨hc, ?_⟩
  have hd : DifferentiableAt ℝ claspLift p := hc.differentiableAt (by simp)
  have h₀ : HasDerivAt (fun t : ℝ => claspLift (t, p.2))
      (-(1 / 2), ((0 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I) p.1 := by
    have a1 : HasDerivAt (fun t : ℝ => (p.2.re - t) / 2) (-(1 / 2)) p.1 := by
      refine (((hasDerivAt_id p.1).const_sub p.2.re).div_const 2).congr_deriv ?_
      norm_num
    have a2 : HasDerivAt (fun t : ℝ => (((p.2.re + t) / 2 : ℝ) : ℂ)) (((1 / 2 : ℝ) : ℂ)) p.1 :=
      (((hasDerivAt_id p.1).const_add p.2.re).div_const 2).ofReal_comp
    have a3 := (hasDerivAt_const p.1 ((p.2.im : ℝ) : ℂ)).add (a2.mul_const Complex.I)
    refine (HasDerivAt.prodMk a1 a3).congr_deriv ?_
    simp
  have h₁ : HasDerivAt (fun t : ℝ => claspLift (p.1, (t : ℂ) + (p.2.im : ℂ) * Complex.I))
      (1 / 2, ((0 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I) p.2.re := by
    have e : (fun t : ℝ => claspLift (p.1, (t : ℂ) + (p.2.im : ℂ) * Complex.I)) = fun t : ℝ =>
        ((t - p.1) / 2, ((p.2.im : ℝ) : ℂ) + (((t + p.1) / 2 : ℝ) : ℂ) * Complex.I) := by
      funext t
      simp only [claspLift, re_ofReal_add_ofReal_mul_I, im_ofReal_add_ofReal_mul_I]
    rw [e]
    have a1 : HasDerivAt (fun t : ℝ => (t - p.1) / 2) (1 / 2) p.2.re :=
      ((hasDerivAt_id p.2.re).sub_const p.1).div_const 2
    have a2 : HasDerivAt (fun t : ℝ => (((t + p.1) / 2 : ℝ) : ℂ)) (((1 / 2 : ℝ) : ℂ))
        p.2.re :=
      (((hasDerivAt_id p.2.re).add_const p.1).div_const 2).ofReal_comp
    have a3 := (hasDerivAt_const p.2.re ((p.2.im : ℝ) : ℂ)).add (a2.mul_const Complex.I)
    refine (HasDerivAt.prodMk a1 a3).congr_deriv ?_
    simp
  have h₂ : HasDerivAt (fun t : ℝ => claspLift (p.1, (p.2.re : ℂ) + (t : ℂ) * Complex.I))
      (0, ((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) p.2.im := by
    have e : (fun t : ℝ => claspLift (p.1, (p.2.re : ℂ) + (t : ℂ) * Complex.I)) = fun t : ℝ =>
        ((p.2.re - p.1) / 2, ((t : ℝ) : ℂ) + (((p.2.re + p.1) / 2 : ℝ) : ℂ) * Complex.I) := by
      funext t
      simp only [claspLift, re_ofReal_add_ofReal_mul_I, im_ofReal_add_ofReal_mul_I]
    rw [e]
    have a3 := ((hasDerivAt_id p.2.im).ofReal_comp).add_const
      ((((p.2.re + p.1) / 2 : ℝ) : ℂ) * Complex.I)
    refine (HasDerivAt.prodMk (hasDerivAt_const p.2.im ((p.2.re - p.1) / 2)) a3).congr_deriv ?_
    simp
  rw [det_fderiv_of_hasDerivAt hd h₀ h₁ h₂]
  simp only [re_ofReal_add_ofReal_mul_I, im_ofReal_add_ofReal_mul_I]
  norm_num

theorem smoothPosAt_claspShear (p : ℝ × ℂ) : SmoothPosAt claspShear p := by
  refine smoothPosAt_updFst (m := 1) one_pos ?_ (Filter.Eventually.of_forall fun a => ?_)
  · have := contDiffAt_claspWave p.2
    have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => claspWave q.2) p :=
      ContDiffAt.comp (g := claspWave) (f := fun q : ℝ × ℂ => q.2) p this contDiffAt_snd
    fun_prop
  · simp

theorem smoothPosAt_claspLate {p : ℝ × ℂ} (hp : 1 < p.2.im) : SmoothPosAt claspLate p :=
  SmoothPosAt.comp (F := claspLift ∘ claspGam) (smoothPosAt_claspShear _)
    ((smoothPosAt_claspLift _).comp (smoothPosAt_claspGam hp))

end Smooth

/-- The spatial part of the bridge is injective on the points `(τ, u + i x)` with `1 < x`. -/
theorem claspLate_injOn : Set.InjOn claspLate {p | 1 < p.2.im} := by
  intro p hp q hq h
  have hx : p.2.im = q.2.im := by
    have := congrArg (fun z : ℝ × ℂ => z.2.re) h
    simpa only [claspLate_snd_re] using this
  have hy : (p.2.re + claspGamFun p) / 2 = (q.2.re + claspGamFun q) / 2 := by
    have := congrArg (fun z : ℝ × ℂ => z.2.im) h
    simpa only [claspLate_snd_im] using this
  have hh : (p.2.re - claspGamFun p) / 2 = (q.2.re - claspGamFun q) / 2 := by
    have h1 := congrArg (fun z : ℝ × ℂ => z.1) h
    have h2 : (claspLate p).2 = (claspLate q).2 := congrArg Prod.snd h
    simp only [claspLate_fst, h2] at h1
    linarith
  have hu : p.2.re = q.2.re := by linarith
  have hc : claspGamFun p = claspGamFun q := by linarith
  have h0 := claspCut_nonneg p.2.im p.2.re
  have h1 := claspCut_le_one p.2.im p.2.re
  have hA : 0 < 2 * (1 - claspCut p.2.im p.2.re) * (p.2.im - 1) + claspCut p.2.im p.2.re / 20 := by
    rcases eq_or_lt_of_le h1 with h | h
    · rw [h]
      norm_num
    · have := mul_pos (sub_pos.2 h) (sub_pos.2 hp)
      linarith
  refine prod_complex_ext ?_ hu hx
  simp only [claspGamFun, ← hx, ← hu] at hc
  have : (2 * (1 - claspCut p.2.im p.2.re) * (p.2.im - 1) + claspCut p.2.im p.2.re / 20) *
      (p.1 - q.1) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hA.ne'
  · linarith

/-! ### The bridge -/

/-- The bridge between the two cores: a map of the sector `claspSector` into `ℝ × ℂ` which
near the first core is the thin tube around it, in the coordinates `claspPolar`, and near the
second core is the standard tube around it. -/
def claspBridge : ℝ × ℂ → ℝ × ℂ := claspLate ∘ claspEarly

/-- The thin tube around the first core, in the coordinates `(s, v)` for which `v` runs over
the punctured plane and `s` is the angle around the core. -/
def claspPolar (p : ℝ × ℂ) : ℝ × ℂ :=
  stdTube (Complex.arg p.2, (‖p.2‖ : ℂ) * Complex.exp (-((p.1 : ℂ) * Complex.I)))

theorem smoothPosAt_claspBridge {p : ℝ × ℂ} (hp : p ∈ claspSector) :
    SmoothPosAt claspBridge p :=
  (smoothPosAt_claspLate (by linarith [two_lt_claspEarly_im hp])).comp
    (smoothPosAt_claspEarly hp)

theorem claspBridge_add_int (s : ℝ) (v : ℂ) (n : ℤ) :
    claspBridge (s + n * (2 * Real.pi), v) = claspBridge (s, v) := by
  simp only [claspBridge, Function.comp_apply, claspEarly_add_int]

/-- The bridge is injective on the sector, up to the period of the angle. -/
theorem claspBridge_inj {p p' : ℝ × ℂ} (hp : p ∈ claspSector) (hp' : p' ∈ claspSector)
    (h : claspBridge p = claspBridge p') :
    p.2 = p'.2 ∧ ∃ n : ℤ, p'.1 = p.1 + n * (2 * Real.pi) :=
  claspEarly_inj hp hp' (claspLate_injOn
    (show (1 : ℝ) < (claspEarly p).2.im by linarith [two_lt_claspEarly_im hp])
    (show (1 : ℝ) < (claspEarly p').2.im by linarith [two_lt_claspEarly_im hp']) h)

theorem abs_mul_cos_add_mul_sin_le (a b s : ℝ) :
    |a * Real.cos s + b * Real.sin s| ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (a * Real.sin s - b * Real.cos s), Real.sin_sq_add_cos_sq s]

theorem abs_mul_le_mul {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem sq_le_sq_of_abs_le {a b : ℝ} (h : |a| ≤ b) : a ^ 2 ≤ b ^ 2 :=
  sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2

/-- The spatial part of the bridge on the meridian discs of the first core: the point of
slanted coordinates `claspPole τ + c (cos s, τ cos s + √(1 + τ²) sin s)` in the plane of
index `τ` is the point at the distance `c √(1 + τ²)` from the core, in the direction `s`, in the
half-plane through the axis of the core at the angle `arctan τ`. -/
theorem claspLate_near_centre {τ c : ℝ} (hτ : |τ| ≤ 1 / 10) (hc0 : 0 ≤ c) (hc : c ≤ 3 / 40)
    (s : ℝ) :
    claspLate (τ, (((claspPole τ).im + c * (τ * Real.cos s + claspRt τ * Real.sin s) : ℝ) : ℂ) +
        (((claspPole τ).re + c * Real.cos s : ℝ) : ℂ) * Complex.I) =
      (-(τ * (3 - τ ^ 2) / (4 * claspRt τ ^ 3)) + c * claspRt τ * Real.sin s,
        ((1 + (2 / claspRt τ + c * Real.cos s) : ℝ) : ℂ) +
          (((2 / claspRt τ + c * Real.cos s) * τ : ℝ) : ℂ) * Complex.I) := by
  set rt := claspRt τ with hrt
  have hrt0 : 0 < rt := claspRt_pos τ
  obtain ⟨hc1, hc2, hc3⟩ := claspPole_bounds hτ
  have hc3' := abs_le.1 hc3
  have hcre : (claspPole τ).re = 1 + 2 / rt := rfl
  have hcim : (claspPole τ).im = 2 * τ / rt - τ * (3 - τ ^ 2) / (4 * rt ^ 3) := rfl
  set x := (claspPole τ).re + c * Real.cos s with ex
  set u := (claspPole τ).im + c * (τ * Real.cos s + rt * Real.sin s) with eu
  set q : ℝ × ℂ := (τ, ((u : ℝ) : ℂ) + ((x : ℝ) : ℂ) * Complex.I) with hq
  have hq1 : q.1 = τ := rfl
  have hqre : q.2.re = u := re_ofReal_add_ofReal_mul_I u x
  have hqim : q.2.im = x := im_ofReal_add_ofReal_mul_I u x
  have hcabs : |c| ≤ 3 / 40 := by rwa [abs_of_nonneg hc0]
  have hdx : |x - (claspPole τ).re| ≤ 3 / 40 := by
    rw [ex, add_sub_cancel_left]
    simpa using abs_mul_le_mul hcabs (Real.abs_cos_le_one s)
  have hdu : |u - (claspPole τ).im| ≤ 9 / 100 := by
    have h1 : |τ * Real.cos s + rt * Real.sin s| ≤ 11 / 10 := by
      refine (abs_mul_cos_add_mul_sin_le τ rt s).trans ?_
      rw [Real.sqrt_le_left (by norm_num)]
      have : τ ^ 2 ≤ 1 / 100 := by
        have := sq_le_sq_of_abs_le hτ
        linarith
      have := claspRt_sq τ
      linarith
    rw [eu, add_sub_cancel_left]
    refine (abs_mul_le_mul hcabs h1).trans (by norm_num)
  have hdx' := abs_le.1 hdx
  have hdu' := abs_le.1 hdu
  have hx3 : |x - 3| ≤ 17 / 200 := abs_le.2 ⟨by linarith, by linarith⟩
  have hu3 : |u| ≤ 22 / 100 := abs_le.2 ⟨by linarith, by linarith⟩
  have hcut : claspCut x u = 0 := by
    refine step_of_le (by norm_num) ?_
    have h1 := sq_le_sq_of_abs_le hx3
    have h2 := sq_le_sq_of_abs_le hu3
    linarith
  have hgam : claspGamFun q = 2 * (x - 1) * τ - u := by
    rw [claspGamFun, hqre, hqim, hq1, hcut]
    ring
  have hy : (claspLate q).2.im = (x - 1) * τ := by
    rw [claspLate_snd_im, hgam, hqre]
    ring
  have hwave : claspWave (claspLate q).2 = 0 := by
    refine claspWave_of_le ?_
    rw [hy, claspLate_snd_re, hqim]
    have h1 : |21 / 5 - x| ≤ 257 / 200 := abs_le.2 ⟨by linarith [(abs_le.1 hx3).2],
      by linarith [(abs_le.1 hx3).1]⟩
    have h2 : |(x - 1) * τ| ≤ 417 / 200 * (1 / 10) :=
      abs_mul_le_mul (abs_le.2 ⟨by linarith [(abs_le.1 hx3).1], by linarith [(abs_le.1 hx3).2]⟩)
        hτ
    have h3 := sq_le_sq_of_abs_le h1
    have h4 := sq_le_sq_of_abs_le h2
    linarith
  refine prod_complex_ext ?_ ?_ ?_
  · rw [claspLate_fst, hwave, hgam, hqre, eu, ex, hcre, hcim]
    field_simp
    ring
  · rw [claspLate_snd_re, hqim, re_ofReal_add_ofReal_mul_I, ex, hcre]
    ring
  · rw [hy, im_ofReal_add_ofReal_mul_I, ex, hcre]
    ring

/-- Near the first core the bridge is the thin tube around it. -/
theorem claspBridge_eq_polar {p : ℝ × ℂ} (hp : p ∈ claspSector) (hX : p.2.re ≤ 3 / 2) :
    claspBridge p = claspPolar p := by
  have hτ := (abs_claspIndex_lt hp).le
  obtain ⟨eu, ex⟩ := claspEarly_of_le hp hX
  have hX0 := hp.1
  have hidx : claspIndex p = p.2.im / p.2.re := by rw [claspIndex, claspMu_of_le hX]
  have hearly : claspEarly p = (claspIndex p, (((claspPole (claspIndex p)).im + p.2.re / 20 *
      (claspIndex p * Real.cos p.1 + claspRt (claspIndex p) * Real.sin p.1) : ℝ) : ℂ) +
      (((claspPole (claspIndex p)).re + p.2.re / 20 * Real.cos p.1 : ℝ) : ℂ) * Complex.I) :=
    prod_complex_ext (claspEarly_fst p) (by rw [eu, re_ofReal_add_ofReal_mul_I])
      (by rw [ex, im_ofReal_add_ofReal_mul_I])
  have hbr : claspBridge p = claspLate (claspEarly p) := rfl
  rw [hbr, hearly, claspLate_near_centre hτ (by positivity) (by linarith)]
  set τ := claspIndex p with hτdef
  set rt := claspRt τ with hrt
  have hrt0 : 0 < rt := claspRt_pos τ
  have hrtsq : rt ^ 2 = 1 + τ ^ 2 := claspRt_sq τ
  set s := p.1 with hs
  -- the polar coordinates
  have hv0 : p.2 ≠ 0 := fun h => by
    rw [h] at hX0
    simp at hX0
  have hnorm : ‖p.2‖ = p.2.re * rt := by
    have h1 : ‖p.2‖ ^ 2 = (p.2.re * rt) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, hrtsq, hidx]
      field_simp
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h1
  have hcosarg : Real.cos (Complex.arg p.2) = 1 / rt := by
    rw [Complex.cos_arg hv0, hnorm]
    field_simp
  have hsinarg : Real.sin (Complex.arg p.2) = τ / rt := by
    rw [Complex.sin_arg, hnorm, hidx]
    field_simp
  set w : ℂ := (‖p.2‖ : ℂ) * Complex.exp (-((s : ℂ) * Complex.I)) with hw
  have hwre : w.re = p.2.re * rt * Real.cos s := by
    rw [hw, mul_exp_neg_re, Complex.ofReal_re, Complex.ofReal_im, hnorm]
    ring
  have hwim : w.im = -(p.2.re * rt * Real.sin s) := by
    rw [hw, mul_exp_neg_im, Complex.ofReal_re, Complex.ofReal_im, hnorm]
    ring
  obtain ⟨t1, t2, t3⟩ := stdTube_coords (Complex.arg p.2) w
  rw [hwre, hcosarg] at t2
  rw [hwre, hsinarg] at t3
  rw [hwim, Real.sin_three_mul, hsinarg] at t1
  have hpol : claspPolar p = stdTube (Complex.arg p.2, w) := rfl
  rw [hpol]
  refine prod_complex_ext ?_ ?_ ?_
  · rw [t1]
    field_simp
    linear_combination (60 * τ) * hrtsq
  · rw [t2, re_ofReal_add_ofReal_mul_I]
    field_simp
  · rw [t3, im_ofReal_add_ofReal_mul_I]
    field_simp

/-- Near the second core the bridge is the standard tube around it. -/
theorem claspBridge_eq_flip {p : ℝ × ℂ} (hp : p ∈ claspSector) (hX : 5 / 2 ≤ p.2.re) :
    claspBridge p = stdFlip false (stdTube (Real.pi + p.1, (p.2 - 4) / 5)) := by
  have hτ := (abs_claspIndex_lt hp).le
  obtain ⟨eu, ex⟩ := claspEarly_of_ge hp hX
  have hidx : claspIndex p = p.2.im / (5 / 2) := by rw [claspIndex, claspMu_of_ge hX]
  set τ := claspIndex p with hτdef
  set s := p.1 with hs
  set l := claspLen p.2.re with hl
  have hl1 : 397 / 200 ≤ l := by
    rw [hl, claspLen]
    linarith
  have hl2 : l ≤ 403 / 200 := claspLen_le hp.2.1.le
  have hl0 : 0 < l := by linarith
  have hcs := Real.sin_sq_add_cos_sq s
  have hcos := abs_le.1 (Real.abs_cos_le_one s)
  set x := (claspEarly p).2.im with hx
  set u := (claspEarly p).2.re with hu
  have hcut : claspCut x u = 1 := by
    refine step_of_ge (by norm_num) ?_
    have key : (x - 3) ^ 2 + u ^ 2 = 36 / 25 + l ^ 2 + 12 / 5 * (l * Real.cos s) -
        (τ * Real.sin s) * (l / 20) + τ ^ 2 / 1600 := by
      rw [ex, eu]
      linear_combination (l ^ 2) * hcs
    have h1 : -l ≤ l * Real.cos s := by nlinarith
    have h2 : |τ * Real.sin s| ≤ 1 / 10 * 1 := abs_mul_le_mul hτ (Real.abs_sin_le_one s)
    have h3 : τ * Real.sin s * (l / 20) ≤ 1 / 10 * (l / 20) :=
      mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 h2).2]) (by positivity)
    rw [key]
    nlinarith [sq_nonneg τ]
  have hgam : claspGamFun (claspEarly p) = τ / 20 + u := by
    rw [claspGamFun, ← hx, ← hu, hcut, claspEarly_fst]
    ring
  have hy : (claspLate (claspEarly p)).2.im = l * Real.sin s := by
    rw [claspLate_snd_im, hgam, ← hu, eu]
    ring
  have hxx : (claspLate (claspEarly p)).2.re = 21 / 5 + l * Real.cos s := by
    rw [claspLate_snd_re, ← hx, ex]
  have hr : (21 / 5 - (claspLate (claspEarly p)).2.re) ^ 2 + (claspLate (claspEarly p)).2.im ^ 2 =
      l ^ 2 := by
    rw [hy, hxx]
    linear_combination (l ^ 2) * hcs
  have hwave : claspWave (claspLate (claspEarly p)).2 =
      (Real.sin s ^ 3 - 3 * Real.cos s ^ 2 * Real.sin s) / 4 := by
    rw [claspWave, hr, claspRing_of_mem (by nlinarith) (by nlinarith), Real.sqrt_sq hl0.le, hy,
      hxx]
    field_simp
    ring
  have hh : (claspLate (claspEarly p)).1 =
      -τ / 40 - (Real.sin s ^ 3 - 3 * Real.cos s ^ 2 * Real.sin s) / 4 := by
    rw [claspLate_fst, hwave, hgam, ← hu]
    ring
  set w : ℂ := (p.2 - 4) / 5 with hw
  have hwre : w.re = (p.2.re - 4) / 5 := by
    rw [hw]
    simp
  have hwim : w.im = p.2.im / 5 := by
    rw [hw]
    simp
  obtain ⟨t1, t2, t3⟩ := stdTube_coords (Real.pi + s) w
  rw [hwim, Real.sin_three_mul, add_comm Real.pi s, Real.sin_add_pi] at t1
  rw [hwre, add_comm Real.pi s, Real.cos_add_pi] at t2
  rw [hwre, add_comm Real.pi s, Real.sin_add_pi] at t3
  have hflip : ∀ q : ℝ × ℂ, stdFlip false q = (q.1, 26 / 5 - q.2) := fun q => by
    simp [stdFlip]
  rw [hflip]
  refine prod_complex_ext ?_ ?_ ?_
  · show (claspLate (claspEarly p)).1 = (stdTube (Real.pi + s, w)).1
    rw [hh, add_comm Real.pi s, t1, hidx]
    linear_combination (3 / 4 * Real.sin s) * hcs
  · show (claspLate (claspEarly p)).2.re = (26 / 5 - (stdTube (Real.pi + s, w)).2).re
    have h26 : ((26 / 5 : ℂ)).re = 26 / 5 := by norm_num
    rw [hxx, Complex.sub_re, add_comm Real.pi s, t2, hl, claspLen, h26]
    ring
  · show (claspLate (claspEarly p)).2.im = (26 / 5 - (stdTube (Real.pi + s, w)).2).im
    have h26 : ((26 / 5 : ℂ)).im = 0 := by norm_num
    rw [hy, Complex.sub_im, add_comm Real.pi s, t3, hl, claspLen, h26]
    ring

end Clasper
