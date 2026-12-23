/-
The differential of the argument of a nonvanishing complex valued function.
-/
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The differential of the argument

For a nonvanishing complex valued function `f` on a normed space `Complex.argDeriv f` is the
one-form `Im (df / f)`, locally the differential of an argument of `f`.

## Main definitions and results

* `Complex.argDeriv f`: the one-form.
* `Complex.argDeriv_mul`, `Complex.argDeriv_conj`, `Complex.argDeriv_ofReal`: its values on
  products, conjugates and real functions.
* `Complex.extDeriv_argDeriv`: it is closed.
-/

open Filter
open scoped ContDiff Topology ComplexConjugate

noncomputable section

namespace Complex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The differential `Im (df / f)` of the argument of `f`. -/
def argDeriv (f : E → ℂ) (x : E) : E →L[ℝ] ℝ :=
  imCLM ∘L ((f x)⁻¹ • fderiv ℝ f x)

theorem argDeriv_apply (f : E → ℂ) (x v : E) :
    argDeriv f x v = ((f x)⁻¹ * fderiv ℝ f x v).im :=
  rfl

/-- The one-form is determined by the function near the point. -/
theorem argDeriv_congr {f g : E → ℂ} {x : E} (h : f =ᶠ[𝓝 x] g) : argDeriv f x = argDeriv g x := by
  rw [argDeriv, argDeriv, h.eq_of_nhds, h.fderiv_eq]

/-- The argument of a product. -/
theorem argDeriv_mul {f g : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hfx : f x ≠ 0) (hgx : g x ≠ 0) :
    argDeriv (fun y => f y * g y) x = argDeriv f x + argDeriv g x := by
  ext v
  have h : fderiv ℝ (fun y => f y * g y) x v = f x * fderiv ℝ g x v + g x * fderiv ℝ f x v := by
    rw [fderiv_fun_mul hf hg]
    rfl
  rw [add_apply, argDeriv_apply, argDeriv_apply, argDeriv_apply, h, ← add_im]
  congr 1
  field_simp
  ring

/-- A real function has a constant argument. -/
theorem argDeriv_ofReal {ρ : E → ℝ} {x : E} (h : DifferentiableAt ℝ ρ x) :
    argDeriv (fun y => (ρ y : ℂ)) x = 0 := by
  ext v
  have h1 : fderiv ℝ (fun y => (ρ y : ℂ)) x v = (fderiv ℝ ρ x v : ℝ) :=
    DFunLike.congr_fun (ofRealCLM.hasFDerivAt.comp x h.hasFDerivAt).fderiv v
  rw [argDeriv_apply, h1, ← ofReal_inv, ← ofReal_mul, ofReal_im]
  rfl

/-- The argument of the conjugate. -/
theorem argDeriv_conj (f : E → ℂ) (x : E) :
    argDeriv (fun y => conj (f y)) x = -argDeriv f x := by
  ext v
  have h1 : fderiv ℝ (fun y => conj (f y)) x v = conj (fderiv ℝ f x v) := by
    rw [show (fun y => conj (f y)) = conjCLE ∘ f from rfl, conjCLE.comp_fderiv]
    rfl
  rw [neg_apply, argDeriv_apply, argDeriv_apply, h1, ← map_inv₀, ← map_mul,
    conj_im]

/-- The argument of a composition. -/
theorem argDeriv_comp {f : F → ℂ} {g : E → F} {x : E} (hf : DifferentiableAt ℝ f (g x))
    (hg : DifferentiableAt ℝ g x) :
    argDeriv (fun y => f (g y)) x = argDeriv f (g x) ∘L fderiv ℝ g x := by
  ext v
  rw [argDeriv_apply, show (fun y => f (g y)) = f ∘ g from rfl, fderiv_comp x hf hg]
  rfl

/-- The argument of a constant. -/
theorem argDeriv_const (c : ℂ) (x : E) : argDeriv (fun _ => c) x = 0 := by
  ext v
  rw [argDeriv_apply, fderiv_fun_const]
  simp

/-- A constant factor does not matter. -/
theorem argDeriv_const_mul {f : E → ℂ} {x : E} {c : ℂ} (hf : DifferentiableAt ℝ f x) (hc : c ≠ 0)
    (hfx : f x ≠ 0) : argDeriv (fun y => c * f y) x = argDeriv f x := by
  rw [argDeriv_mul (differentiableAt_const c) hf hc hfx, argDeriv_const, zero_add]

/-- Where the function is smooth and not zero, the one-form is smooth. -/
theorem contDiffAt_argDeriv {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ ∞ f x) (hfx : f x ≠ 0) :
    ContDiffAt ℝ ∞ (argDeriv f) x := by
  have h1 : ContDiffAt ℝ ∞ (fun y => (f y)⁻¹ • fderiv ℝ f y) x :=
    (hf.inv hfx).smul (hf.fderiv_right (by simp))
  exact (ContinuousLinearMap.compL ℝ E ℂ ℝ imCLM).contDiff.contDiffAt.comp x h1

/-- Locally the one-form is the differential of a smooth argument. -/
theorem exists_fderiv_eq_argDeriv {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ ∞ f x) (hfx : f x ≠ 0) :
    ∃ θ : E → ℝ, ContDiffAt ℝ ∞ θ x ∧ ∀ᶠ y in 𝓝 x, fderiv ℝ θ y = argDeriv f y := by
  have h1 : (f x)⁻¹ * f x ∈ slitPlane := by
    rw [inv_mul_cancel₀ hfx]
    exact one_mem_slitPlane
  refine ⟨fun y => (log ((f x)⁻¹ * f y)).im, ?_, ?_⟩
  · have h2 : ContDiffAt ℝ ∞ (fun y => log ((f x)⁻¹ * f y)) x :=
      ((contDiffAt_log h1).restrict_scalars ℝ).fun_comp x (contDiffAt_const.mul hf)
    exact imCLM.contDiff.contDiffAt.fun_comp x h2
  · have h3 : ∀ᶠ y in 𝓝 x, (f x)⁻¹ * f y ∈ slitPlane :=
      (continuousAt_const.mul hf.continuousAt).eventually (isOpen_slitPlane.mem_nhds h1)
    have h4 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 f y := (hf.of_le (by simp)).eventually (by simp)
    filter_upwards [h3, h4] with y hy hfy
    have hd : DifferentiableAt ℝ f y := hfy.differentiableAt (by simp)
    have h5 := imCLM.hasFDerivAt.comp y
      ((hasStrictFDerivAt_log_real hy).hasFDerivAt.comp y (hd.hasFDerivAt.const_mul (f x)⁻¹))
    have hfy0 : f y ≠ 0 := fun h0 => slitPlane_ne_zero hy (by rw [h0, mul_zero])
    refine (h5.fderiv : fderiv ℝ (fun y => (log ((f x)⁻¹ * f y)).im) y = _).trans ?_
    ext v
    show (((f x)⁻¹ * f y)⁻¹ * ((f x)⁻¹ * fderiv ℝ f y v)).im = ((f y)⁻¹ * fderiv ℝ f y v).im
    congr 1
    field_simp

/-- The differential of the argument is closed. -/
theorem extDeriv_argDeriv {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ ∞ f x) (hfx : f x ≠ 0) :
    extDeriv (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (argDeriv f y)) x =
      0 := by
  obtain ⟨θ, hθ, h⟩ := exists_fderiv_eq_argDeriv hf hfx
  have h1 : (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (argDeriv f y))
      =ᶠ[𝓝 x] extDeriv fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (θ y) := by
    filter_upwards [h] with y hy
    rw [extDeriv_constOfIsEmpty, hy]
  rw [h1.extDeriv_eq]
  refine extDeriv_extDeriv_apply (r := ∞) ?_
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).contDiff.contDiffAt.comp x hθ

end Complex
