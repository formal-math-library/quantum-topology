import Canon.Bridge.Proofs.Gauge.SeifertChernSimons.Axis
import Canon.Bridge.Proofs.Gauge.SeifertChernSimons.Density
import Canon.Other.Proofs.Lemmas.Manifold.ChernSimonsWinding.Degree
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The flat model connection on a solid torus

In coordinates `(r, μ, λ)` of a solid torus, `μ` and `λ` in turns, the model is the gauge
transform of `2π l J dλ` by a map which is constant near the core and winds `m` times along the
meridian further out, `J` the diagonal axis of `su(2)`.  Near the core it is `-2π l J dλ`, far out
it is `2π (m dμ + l dλ) J`, everywhere conjugated by a fixed `u`; it is flat and its density is
`8π² l m` times the derivative of the squared sine of the profile.

## Main results

* `Gauge.torusModel_inner`, `Gauge.torusModel_outer`, `Gauge.curvature_torusModel`.
* `Gauge.chernSimonsDensity_torusModel`.
-/

noncomputable section

open Matrix Complex Real Set
open scoped ContDiff Topology

attribute [-simp] Complex.ofReal_sin Complex.ofReal_cos

namespace Gauge

/-- The profile of the winding: `0` up to the radius `1/4` and `π/2` from `1/2` on. -/
def windingProfile (r : ℝ) : ℝ := π / 2 * smoothTransition (4 * r - 1)

/-- The winding as a unit vector of four-space. -/
def windingVector (m : ℤ) (t : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[Real.sin (windingProfile (t 0)) * Real.cos (2 * π * m * t 1),
    Real.sin (windingProfile (t 0)) * Real.sin (2 * π * m * t 1),
    Real.cos (windingProfile (t 0)), 0]

/-- The gauge of the model. -/
def torusWinding (m : ℤ) (u : Matrix (Fin 2) (Fin 2) ℂ) (t : Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Canon.suTwoOfVector (windingVector m t) * uᴴ

/-- The form `2π l J dλ`. -/
def longitudeForm (l : ℝ) (_ v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 * π * l * v 2) • suAxis

/-- The model connection. -/
def torusModel (m : ℤ) (l : ℝ) (u : Matrix (Fin 2) (Fin 2) ℂ) :
    (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ :=
  Canon.gaugeTransformed (torusWinding m u) (longitudeForm l)

theorem contDiff_windingProfile : ContDiff ℝ ∞ windingProfile :=
  contDiff_const.mul (smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem windingProfile_of_le {r : ℝ} (h : r ≤ 1 / 4) : windingProfile r = 0 := by
  rw [windingProfile, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem windingProfile_of_ge {r : ℝ} (h : 1 / 2 ≤ r) : windingProfile r = π / 2 := by
  rw [windingProfile, smoothTransition.one_of_one_le (by linarith), mul_one]

theorem contDiff_windingVector (m : ℤ) : ContDiff ℝ ∞ (windingVector m) := by
  have hf : ContDiff ℝ ∞ fun t : Fin 3 → ℝ => windingProfile (t 0) :=
    contDiff_windingProfile.comp (contDiff_apply ℝ ℝ 0)
  have hφ : ContDiff ℝ ∞ fun t : Fin 3 → ℝ => 2 * π * m * t 1 :=
    contDiff_const.mul (contDiff_apply ℝ ℝ 1)
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm.contDiff.comp
    (contDiff_pi.2 fun i => ?_)
  fin_cases i
  exacts [hf.sin.mul hφ.cos, hf.sin.mul hφ.sin, hf.cos, contDiff_const]

theorem windingVector_mem (m : ℤ) (t : Fin 3 → ℝ) :
    windingVector m t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
  simp [windingVector, mul_pow]
  linear_combination (Real.sin (windingProfile (t 0)) ^ 2) *
    Real.sin_sq_add_cos_sq (2 * π * m * t 1) + Real.sin_sq_add_cos_sq (windingProfile (t 0))

theorem contDiff_torusWinding (m : ℤ) (u : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    ContDiff ℝ ∞ fun t => torusWinding m u t i j := by
  have h : ∀ k, ContDiff ℝ ∞ fun t => Canon.suTwoOfVector (windingVector m t) i k := fun k =>
    (Canon.contDiff_suTwoOfVector i k).comp (contDiff_windingVector m)
  simp only [torusWinding, Matrix.mul_apply]
  exact ContDiff.sum fun k _ => (h k).mul contDiff_const

theorem conjTranspose_mul_self_torusWinding (m : ℤ) {u : Matrix (Fin 2) (Fin 2) ℂ}
    (hu : u * uᴴ = 1) (t : Fin 3 → ℝ) : (torusWinding m u t)ᴴ * torusWinding m u t = 1 := by
  have h := mem_unitaryGroup_iff'.1
    (mem_specialUnitaryGroup_iff.1 (Canon.suTwoOfVector_mem (windingVector_mem m t))).1
  rw [star_eq_conjTranspose] at h
  rw [torusWinding, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc,
    ← mul_assoc (Canon.suTwoOfVector _)ᴴ, h, one_mul, hu]

theorem differentiableAt_longitudeForm (l : ℝ) (t v : Fin 3 → ℝ) (i j : Fin 2) :
    DifferentiableAt ℝ (fun z => longitudeForm l z v i j) t := by
  unfold longitudeForm
  exact differentiableAt_const _

/-- The winding is constant near the core, so the model is `-2π l J dλ` there. -/
theorem torusModel_inner (m : ℤ) (l : ℝ) (u : Matrix (Fin 2) (Fin 2) ℂ) {t : Fin 3 → ℝ}
    (ht : t 0 < 1 / 4) (v : Fin 3 → ℝ) :
    torusModel m l u t v = (-(2 * π * l * v 2)) • (u * suAxis * uᴴ) := by
  have he : torusWinding m u =ᶠ[𝓝 t] fun _ => Canon.suTwoOfVector !₂[0, 0, 1, 0] * uᴴ := by
    filter_upwards [(isOpen_lt (continuous_apply 0) continuous_const).mem_nhds ht] with z hz
    have hz' := windingProfile_of_le (le_of_lt hz)
    simp [torusWinding, windingVector, hz']
  have hd : Canon.matrixDeriv (torusWinding m u) t v = 0 := by
    ext i j
    have e : (fun z => torusWinding m u z i j) =ᶠ[𝓝 t]
        fun _ => (Canon.suTwoOfVector !₂[0, 0, 1, 0] * uᴴ) i j :=
      he.mono fun z hz => congrFun (congrFun hz i) j
    simp [Canon.matrixDeriv, e.fderiv_eq]
  have hJ : (Canon.suTwoOfVector !₂[0, 0, 1, 0])ᴴ * suAxis *
      Canon.suTwoOfVector !₂[0, 0, 1, 0] = -suAxis := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Canon.suTwoOfVector, suAxis, Matrix.mul_apply, Fin.sum_univ_two]
  rw [torusModel, Canon.gaugeTransformed, Canon.pureGauge, hd, mul_zero, add_zero,
    he.self_of_nhds, longitudeForm, mul_smul_comm, smul_mul_assoc, conjTranspose_mul,
    conjTranspose_conjTranspose, neg_smul, ← smul_neg]
  congr 1
  calc u * (Canon.suTwoOfVector !₂[0, 0, 1, 0])ᴴ * suAxis *
        (Canon.suTwoOfVector !₂[0, 0, 1, 0] * uᴴ)
      = u * ((Canon.suTwoOfVector !₂[0, 0, 1, 0])ᴴ * suAxis *
          Canon.suTwoOfVector !₂[0, 0, 1, 0]) * uᴴ := by simp only [mul_assoc]
    _ = -(u * suAxis * uᴴ) := by rw [hJ, mul_neg, neg_mul]

theorem hasFDerivAt_outer (m : ℤ) (t : Fin 3 → ℝ) :
    HasFDerivAt (fun z : Fin 3 → ℝ => 2 * π * m * z 1)
      ((2 * π * m : ℝ) • (ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ)) t :=
  (hasFDerivAt_apply 1 t).const_mul _

/-- Far out the model is `2π (m dμ + l dλ) J`. -/
theorem torusModel_outer (m : ℤ) (l : ℝ) (u : Matrix (Fin 2) (Fin 2) ℂ) {t : Fin 3 → ℝ}
    (ht : 1 / 2 < t 0) (v : Fin 3 → ℝ) :
    torusModel m l u t v = (2 * π * (m * v 1 + l * v 2)) • (u * suAxis * uᴴ) := by
  set φ := fun z : Fin 3 → ℝ => 2 * π * m * z 1
  have he : torusWinding m u =ᶠ[𝓝 t] fun z => diagonalRotation (φ z) * uᴴ := by
    filter_upwards [(isOpen_lt continuous_const (continuous_apply 0)).mem_nhds ht] with z hz
    have hz' := windingProfile_of_ge (le_of_lt hz)
    refine congrArg (· * uᴴ) (Matrix.ext fun i j => ?_)
    fin_cases i <;> fin_cases j <;>
      simp [diagonalRotation, φ, Canon.suTwoOfVector, windingVector, hz']
  have hd : Canon.matrixDeriv (torusWinding m u) t v =
      (2 * π * m * v 1) • (diagonalRotation (φ t) * suAxis) * uᴴ := by
    rw [show Canon.matrixDeriv (torusWinding m u) t v =
        Canon.matrixDeriv (fun z => diagonalRotation (φ z) * uᴴ) t v by
      ext i j
      have e : (fun z => torusWinding m u z i j) =ᶠ[𝓝 t]
          fun z => (diagonalRotation (φ z) * uᴴ) i j :=
        he.mono fun z hz => congrFun (congrFun hz i) j
      simp [Canon.matrixDeriv, e.fderiv_eq],
      Canon.matrixDeriv_mul (g := fun z => diagonalRotation (φ z)) (h := fun _ : Fin 3 → ℝ => uᴴ)
        (fun i j => (hasFDerivAt_axisRotation_comp (hasFDerivAt_outer m t) i j).differentiableAt)
        (fun i j => differentiableAt_const _),
      show Canon.matrixDeriv (fun _ : Fin 3 → ℝ => uᴴ) t v = 0 by
        ext i j; simp [Canon.matrixDeriv],
      mul_zero, add_zero, matrixDeriv_axisRotation_comp (hasFDerivAt_outer m t)]
    rfl
  rw [torusModel, Canon.gaugeTransformed, Canon.pureGauge, hd, he.self_of_nhds, longitudeForm,
    conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [mul_smul_comm, smul_mul_assoc]
  set D := diagonalRotation (φ t)
  rw [show u * Dᴴ * suAxis * (D * uᴴ) = u * (Dᴴ * suAxis * D) * uᴴ by simp only [mul_assoc],
    show u * Dᴴ * (D * suAxis * uᴴ) = u * (Dᴴ * D * suAxis) * uᴴ by simp only [mul_assoc],
    conjTranspose_axisRotation_conj_suAxis, conjTranspose_mul_self_axisRotation, one_mul,
    ← add_smul]
  exact congrArg (· • (u * suAxis * uᴴ)) (by ring)

/-- The model is flat. -/
theorem curvature_torusModel (m : ℤ) (l : ℝ) {u : Matrix (Fin 2) (Fin 2) ℂ} (hu : u * uᴴ = 1)
    (t v w : Fin 3 → ℝ) : Canon.curvature (torusModel m l u) t v w = 0 := by
  refine (Canon.curvature_gaugeTransformed
    (fun i j => ((contDiff_torusWinding m u i j).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffAt)
    (.of_forall (conjTranspose_mul_self_torusWinding m hu))
    (differentiableAt_longitudeForm l t) v w).trans ?_
  have h : Canon.curvature (longitudeForm l) t v w = 0 := by
    ext i j
    simp [Canon.curvature, Canon.directionalDerivative, longitudeForm]
    ring
  simp [h]

/-- The trace of `d G Gᴴ J` for `G` a unit vector read in `SU(2)`. -/
theorem re_trace_deriv_suTwoOfVector_suAxis {q : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 4)}
    {t : Fin 3 → ℝ} (hq : DifferentiableAt ℝ q t) (v : Fin 3 → ℝ) :
    (Matrix.trace (Canon.matrixDeriv (fun z => Canon.suTwoOfVector (q z)) t v *
      (Canon.suTwoOfVector (q t))ᴴ * suAxis)).re =
      -2 * (q t 0 * fderiv ℝ q t v 1 - q t 1 * fderiv ℝ q t v 0) +
        2 * (q t 2 * fderiv ℝ q t v 3 - q t 3 * fderiv ℝ q t v 2) := by
  have hc : ∀ k, HasFDerivAt (fun z => (q z k : ℂ))
      (Complex.ofRealCLM.comp ((EuclideanSpace.proj k).comp (fderiv ℝ q t))) t := fun k =>
    Complex.ofRealCLM.hasFDerivAt.comp t
      ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp t hq.hasFDerivAt)
  have hI : ∀ k, HasFDerivAt (fun z => (q z k : ℂ) * Complex.I) _ t := fun k =>
    (hc k).mul_const Complex.I
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, Canon.matrixDeriv,
    Canon.suTwoOfVector, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.conjTranspose_apply]
  rw [((hc 0).fun_add (hI 1)).fderiv, ((hc 2).fun_neg.fun_add (hI 3)).fderiv,
    ((hc 2).fun_add (hI 3)).fderiv, ((hc 0).fun_sub (hI 1)).fderiv]
  simp [suAxis]
  ring

/-- The trace of `d G Gᴴ` against the longitude form, for the gauge of the model. -/
theorem gaugeBoundaryTerm_torusWinding (m : ℤ) (l : ℝ) {u : Matrix (Fin 2) (Fin 2) ℂ}
    (hu : uᴴ * u = 1) (j k : Fin 3) (t : Fin 3 → ℝ) :
    Canon.gaugeBoundaryTerm (torusWinding m u) (longitudeForm l) j k t =
      if j = 1 ∧ k = 2 then -(8 * π ^ 2 * l * m) * Real.sin (windingProfile (t 0)) ^ 2 else 0 := by
  have hq : DifferentiableAt ℝ (windingVector m) t :=
    (contDiff_windingVector m).differentiable (by simp) t
  rw [Canon.gaugeBoundaryTerm]
  have hd : Canon.matrixDeriv (torusWinding m u) t (Canon.coordinateVector j) *
      (torusWinding m u t)ᴴ = Canon.matrixDeriv (fun z => Canon.suTwoOfVector (windingVector m z))
        t (Canon.coordinateVector j) * (Canon.suTwoOfVector (windingVector m t))ᴴ := by
    rw [show torusWinding m u = fun z => Canon.suTwoOfVector (windingVector m z) * uᴴ from rfl]
    beta_reduce
    rw [Canon.matrixDeriv_mul (g := fun z => Canon.suTwoOfVector (windingVector m z))
        (h := fun _ : Fin 3 → ℝ => uᴴ) (fun a b => ((Canon.contDiff_suTwoOfVector a b).comp
        (contDiff_windingVector m)).differentiable (by simp) t)
        (fun a b => differentiableAt_const _),
      show Canon.matrixDeriv (fun _ : Fin 3 → ℝ => uᴴ) t (Canon.coordinateVector j) = 0 by
        ext a b; simp [Canon.matrixDeriv], mul_zero, add_zero, conjTranspose_mul,
      conjTranspose_conjTranspose, mul_assoc, ← mul_assoc uᴴ, hu, one_mul]
  rw [hd, longitudeForm, mul_smul_comm, Matrix.trace_smul, Complex.smul_re, smul_eq_mul,
    re_trace_deriv_suTwoOfVector_suAxis hq]
  have hS : DifferentiableAt ℝ (fun z : Fin 3 → ℝ => windingProfile (z 0)) t :=
    (contDiff_windingProfile.comp (contDiff_apply ℝ ℝ 0)).differentiable (by simp) t
  have hk : ∀ i (f : (Fin 3 → ℝ) → ℝ), (fun z => windingVector m z i) = f →
      fderiv ℝ (windingVector m) t (Canon.coordinateVector j) i =
        fderiv ℝ f t (Canon.coordinateVector j) := by
    rintro i f rfl
    exact (congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L (Canon.coordinateVector j))
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp t hq.hasFDerivAt).fderiv).symm
  rw [hk 0 (fun z => Real.sin (windingProfile (z 0)) * Real.cos (2 * π * m * z 1)) (by
      funext z; simp [windingVector]),
    hk 1 (fun z => Real.sin (windingProfile (z 0)) * Real.sin (2 * π * m * z 1)) (by
      funext z; simp [windingVector]),
    hk 3 (fun _ => 0) (by funext z; simp [windingVector]),
    (hS.hasFDerivAt.sin.fun_mul (hasFDerivAt_outer m t).cos).fderiv,
    (hS.hasFDerivAt.sin.fun_mul (hasFDerivAt_outer m t).sin).fderiv]
  have h1 := Real.sin_sq_add_cos_sq (2 * π * m * t 1)
  fin_cases j <;> fin_cases k <;>
    simp [windingVector, Canon.coordinateVector] <;>
    first
      | linear_combination (8 * π ^ 2 * l * m * Real.sin (windingProfile (t 0)) ^ 2) * h1
      | exact Or.inr (by ring)

/-- The density of the model. -/
theorem chernSimonsDensity_torusModel (m : ℤ) (l : ℝ) {u : Matrix (Fin 2) (Fin 2) ℂ}
    (hu : uᴴ * u = 1) (hu' : u * uᴴ = 1) (t : Fin 3 → ℝ) :
    Canon.chernSimonsDensity (torusModel m l u) t =
      8 * π ^ 2 * l * m * deriv (fun r => Real.sin (windingProfile r) ^ 2) (t 0) := by
  have hg : ∀ i j, ContDiffAt ℝ 2 (fun z => torusWinding m u z i j) t := fun i j =>
    ((contDiff_torusWinding m u i j).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffAt
  have hunit : ∀ᶠ z in 𝓝 t, (torusWinding m u z)ᴴ * torusWinding m u z = 1 :=
    .of_forall (conjTranspose_mul_self_torusWinding m hu')
  rw [torusModel, chernSimonsDensity_gaugeTransformed_of_eq_zero hg hunit
    (differentiableAt_longitudeForm l t)
    (chernSimonsDensity_of_const_multiples suAxis ![0, 0, 2 * π * l] (.of_forall fun z k => by
      fin_cases k <;> simp [longitudeForm, Canon.coordinateVector]))
    (chernSimonsDensity_pureGauge_of_eq_zero hg hunit (by
      ext i j
      have e : ∀ z : Fin 3 → ℝ, ∀ s : ℝ,
          torusWinding m u (z + s • Canon.coordinateVector 2) i j = torusWinding m u z i j := by
        intro z s
        simp [torusWinding, windingVector, Canon.coordinateVector]
      have h := ((contDiff_torusWinding m u i j).differentiable (by simp) t).hasFDerivAt
        |>.hasLineDerivAt (Canon.coordinateVector 2)
      have h' : HasLineDerivAt ℝ (fun z => torusWinding m u z i j) 0 t
          (Canon.coordinateVector 2) := by
        simp only [HasLineDerivAt, e]
        exact hasDerivAt_const _ _
      simpa [Canon.matrixDeriv] using h.unique h'))]
  have hF : HasFDerivAt (fun z : Fin 3 → ℝ => Real.sin (windingProfile (z 0)) ^ 2)
      (deriv (fun r => Real.sin (windingProfile r) ^ 2) (t 0) •
        (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ)) t :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun r => Real.sin (windingProfile r) ^ 2)
      (f := fun z : Fin 3 → ℝ => z 0) t
      (((contDiff_windingProfile.sin.pow 2).differentiable (by simp) (t 0)).hasDerivAt)
      (hasFDerivAt_apply 0 t)
  have hβ : ∀ j k, Canon.gaugeBoundaryTerm (torusWinding m u) (longitudeForm l) j k =
      fun z => if j = 1 ∧ k = 2 then
        -(8 * π ^ 2 * l * m) * Real.sin (windingProfile (z 0)) ^ 2 else 0 :=
    fun j k => funext (gaugeBoundaryTerm_torusWinding m l hu j k)
  rw [Canon.gaugeExactTerm, Canon.ChernSimonsForm.alternation_apply fun i j k =>
    fderiv ℝ (Canon.gaugeBoundaryTerm (torusWinding m u) (longitudeForm l) j k) t
      (Canon.coordinateVector i)]
  simp [hβ, (hF.const_mul (8 * π ^ 2 * l * m)).fderiv, Canon.coordinateVector]

end Gauge

end
