import Canon.Geometry.Manifold.ChernSimons.Wilson
import Canon.Models.ChernSimonsLevelEuclideanModels
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

open MeasureTheory Complex
open scoped Manifold ContDiff Real

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

namespace ChernSimons.WilsonHelicity

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- The Gaussian profile `g(x) = e^{-|x|²}` on `ℝ³`. -/
def profile (x : 𝔼) : ℝ := Real.exp (-‖x‖ ^ 2)

/-- The Gaussian profile is differentiable. -/
theorem differentiable_profile : Differentiable ℝ profile :=
  (Differentiable.norm_sq ℝ differentiable_id).neg.exp

/-- The second coefficient `x ↦ g(x) x₂` of the field. -/
def tilt (x : 𝔼) : ℝ := profile x * EuclideanSpace.proj (2 : Fin 3) x

/-- The second coefficient is differentiable. -/
theorem differentiable_tilt : Differentiable ℝ tilt :=
  differentiable_profile.mul (EuclideanSpace.proj (2 : Fin 3) : 𝔼 →L[ℝ] ℝ).differentiable

/-- The derivative of `g x₂`: `D(g x₂)(w) = g w₂ + x₂ Dg(w)`. -/
theorem fderiv_tilt_apply (x w : 𝔼) :
    fderiv ℝ tilt x w = profile x * EuclideanSpace.proj (2 : Fin 3) w +
      EuclideanSpace.proj (2 : Fin 3) x * fderiv ℝ profile x w := by
  have h : fderiv ℝ tilt x = profile x • (EuclideanSpace.proj (2 : Fin 3) : 𝔼 →L[ℝ] ℝ) +
      EuclideanSpace.proj (2 : Fin 3) x • fderiv ℝ profile x :=
    fderiv_mul (differentiable_profile x) (EuclideanSpace.proj (2 : Fin 3)).differentiableAt
      |>.trans (by rw [ContinuousLinearMap.fderiv])
  rw [h]
  simp

/-- The coordinate 1-form `dxⁱ` with values in `ℝ^Unit` (the coefficient of the generator). -/
def dx (i : Fin 3) : 𝔼 →L[ℝ] (Unit → ℝ) :=
  ContinuousLinearMap.pi fun _ ↦ EuclideanSpace.proj i

/-- `dxⁱ(w) = wᵢ`. -/
theorem dx_apply (i : Fin 3) (w : 𝔼) (b : Unit) : dx i w b = EuclideanSpace.proj i w := rfl

/-- The gauge field `A = g dx⁰ + g x₂ dx¹` with values in `𝔲(1) = ℝ`. -/
def helicityA : ∀ x : 𝔼, TangentSpace (𝓡 3) x →L[ℝ] (Unit → ℝ) :=
  fun x ↦ profile x • dx 0 + tilt x • dx 1

/-- The field is smooth: `(x, v) ↦ g(x) v₀ + g(x) x₂ v₁` is a smooth map on the tangent bundle
`Tℝ³ = ℝ³ × ℝ³` (the real part; the imaginary part is `0`). -/
theorem isSmooth_helicityA : (⟨helicityA, 0⟩ : GaugeField Unit 𝔼).IsSmooth := by
  have hp : ContDiff ℝ ∞ profile := (contDiff_norm_sq ℝ).neg.exp
  have ht : ContDiff ℝ ∞ tilt :=
    hp.mul (EuclideanSpace.proj (2 : Fin 3) : 𝔼 →L[ℝ] ℝ).contDiff
  have hπ : ContMDiff (𝓡 3).tangent (𝓡 3) ∞ fun v : TangentBundle (𝓡 3) 𝔼 ↦ v.1 :=
    Bundle.contMDiff_proj (TangentSpace (𝓡 3))
  have hs := contMDiff_snd_tangentBundle_modelSpace 𝔼 (𝓡 3) (n := ∞)
  exact ⟨((hp.contMDiff.comp hπ).smul ((dx 0).contMDiff.comp hs)).add
    ((ht.contMDiff.comp hπ).smul ((dx 1).contMDiff.comp hs)), contMDiff_const⟩

/-- The zero 1-form has zero exterior derivative. -/
theorem dForm_zero (x v z : 𝔼) (b : Unit) :
    dForm (0 : ∀ x : 𝔼, TangentSpace (𝓡 3) x →L[ℝ] (Unit → ℝ)) x v z b = 0 := by
  have h : (fun y : 𝔼 ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ 𝔼 (Unit → ℝ) (0 : Fin 1)
        ((0 : ∀ x : 𝔼, TangentSpace (𝓡 3) x →L[ℝ] (Unit → ℝ)) ((extChartAt (𝓡 3) x).symm y) ∘L
          mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm y)) = fun _ ↦ 0 := by
    funext y
    ext w
    rfl
  unfold dForm
  rw [h, extDeriv, fderiv_const_apply,
    ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]
  rfl

/-- `dA(v, z) = D_v A(z) - D_z A(v)` for `A = g dx⁰ + g x₂ dx¹`. -/
theorem dForm_helicityA (x v z : 𝔼) (b : Unit) :
    dForm helicityA x v z b =
      (fderiv ℝ profile x v * EuclideanSpace.proj (0 : Fin 3) z +
        fderiv ℝ tilt x v * EuclideanSpace.proj (1 : Fin 3) z) -
      (fderiv ℝ profile x z * EuclideanSpace.proj (0 : Fin 3) v +
        fderiv ℝ tilt x z * EuclideanSpace.proj (1 : Fin 3) v) := by
  have h : (fun y : 𝔼 ↦ ContinuousAlternatingMap.ofSubsingleton ℝ 𝔼 (Unit → ℝ) (0 : Fin 1)
      (helicityA ((extChartAt (𝓡 3) x).symm y) ∘L
        mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm y)) =
      fun y ↦ profile y •
          ContinuousAlternatingMap.ofSubsingleton ℝ 𝔼 (Unit → ℝ) (0 : Fin 1) (dx 0) +
        tilt y • ContinuousAlternatingMap.ofSubsingleton ℝ 𝔼 (Unit → ℝ) (0 : Fin 1) (dx 1) := by
    funext y
    rw [extChartAt_model_space_eq_id]
    ext w
    simp [helicityA, mfderiv_id]
    rfl
  have hx : extChartAt (𝓡 3) x x = x := by
    rw [extChartAt_model_space_eq_id]
    rfl
  have hp := differentiable_profile x
  have ht := differentiable_tilt x
  unfold dForm
  rw [h, hx, extDeriv_apply ((hp.smul_const _).add (ht.smul_const _))]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply]
  rw [Fin.sum_univ_two, fderiv_fun_add (hp.smul_const _) (ht.smul_const _),
    fderiv_fun_add (hp.smul_const _) (ht.smul_const _), fderiv_smul_const hp, fderiv_smul_const hp,
    fderiv_smul_const ht, fderiv_smul_const ht]
  simp [Fin.removeNth, dx_apply]
  ring

/-- The Chern–Simons form of `A` on the standard frame: `g(x)²` (quadratic term alone). -/
theorem csForm_helicityA_frame (x : 𝔼) :
    csForm EuclideanModels.u1Trace ⟨helicityA, 0⟩ x (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1) = ((profile x ^ 2 : ℝ) : ℂ) := by
  have hc (u : 𝔼) (a : Unit) :
      GaugeField.coeff (⟨helicityA, 0⟩ : GaugeField Unit 𝔼) x u a =
        ((profile x * EuclideanSpace.proj (0 : Fin 3) u +
          tilt x * EuclideanSpace.proj (1 : Fin 3) u : ℝ) : ℂ) := by
    change ((profile x * EuclideanSpace.proj (0 : Fin 3) u +
      tilt x * EuclideanSpace.proj (1 : Fin 3) u : ℝ) : ℂ) + I * ((0 : ℝ) : ℂ) = _
    simp
  have hd (v z : 𝔼) (b : Unit) :
      dForm (⟨helicityA, 0⟩ : GaugeField Unit 𝔼).re x v z b +
        I * dForm (⟨helicityA, 0⟩ : GaugeField Unit 𝔼).im x v z b =
      (((fderiv ℝ profile x v * EuclideanSpace.proj (0 : Fin 3) z +
        fderiv ℝ tilt x v * EuclideanSpace.proj (1 : Fin 3) z) -
      (fderiv ℝ profile x z * EuclideanSpace.proj (0 : Fin 3) v +
        fderiv ℝ tilt x z * EuclideanSpace.proj (1 : Fin 3) v) : ℝ) : ℂ) := by
    have h1 := dForm_helicityA x v z b
    have h0 := dForm_zero x v z b
    change ((dForm helicityA x v z b : ℝ) : ℂ) + I * ((dForm 0 x v z b : ℝ) : ℂ) = _
    rw [h1, h0]
    simp
  simp only [csForm, hc, hd]
  simp [EuclideanModels.u1Trace, fderiv_tilt_apply, tilt]
  ring

/-- The standard volume form takes the value `1` on the standard frame. -/
theorem stdVolume_frame (x : 𝔼) :
    EuclideanModels.stdVolume.ν x (fun i ↦ EuclideanSpace.single i 1) = 1 := by
  have h : (fun i : Fin 3 ↦ (EuclideanSpace.single i 1 : 𝔼)) = ⇑EuclideanModels.stdBasis := by
    funext i
    simp
  change EuclideanModels.stdBasis.det (fun i ↦ EuclideanSpace.single i 1) = 1
  rw [h, Module.Basis.det_self]

/-- The Chern–Simons functional of the abelian field `A = g dx⁰ + g x₂ dx¹`, `g = e^{-|x|²}`, on
`ℝ³` (standard orientation and volume, `Tr(x y) = -x y` on `𝔲(1)`):
`CS(A) = (1/8π²) (π/2)^{3/2}`, carried by the term `Tr(A ∧ dA)` alone. -/
theorem chernSimonsFunctional_helicityA :
    ((OrientedVolume.integral EuclideanModels.stdVolume fun x u v z ↦
      ((csForm EuclideanModels.u1Trace ⟨helicityA, 0⟩ x u v z).re : ℂ)).re / (8 * π ^ 2)) =
      (π / 2) ^ (3 / 2 : ℝ) / (8 * π ^ 2) := by
  have hx (x : 𝔼) : (EuclideanModels.stdVolume.ν x fun i ↦ EuclideanSpace.single i 1)⁻¹ •
      ((csForm EuclideanModels.u1Trace ⟨helicityA, 0⟩ x (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)).re : ℂ) =
        ((Real.exp (-2 * ‖x‖ ^ 2) : ℝ) : ℂ) := by
    rw [stdVolume_frame, csForm_helicityA_frame, inv_one, one_smul, Complex.ofReal_re]
    have he : profile x ^ 2 = Real.exp (-2 * ‖x‖ ^ 2) := by
      rw [profile, ← Real.exp_nat_mul]
      ring_nf
    rw [he]
  unfold OrientedVolume.integral OrientedVolumeN.integral
  rw [show EuclideanModels.stdVolume.μ = volume from rfl]
  simp only [hx]
  rw [integral_complex_ofReal, Complex.ofReal_re,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num : (0 : ℝ) < 2),
    finrank_euclideanSpace_fin]
  norm_num

/-- The example is not degenerate: the functional is positive on the helicity field. -/
theorem chernSimonsFunctional_helicityA_pos :
    0 < ((OrientedVolume.integral EuclideanModels.stdVolume fun x u v z ↦
      ((csForm EuclideanModels.u1Trace ⟨helicityA, 0⟩ x u v z).re : ℂ)).re / (8 * π ^ 2)) := by
  rw [chernSimonsFunctional_helicityA]
  positivity

end ChernSimons.WilsonHelicity
