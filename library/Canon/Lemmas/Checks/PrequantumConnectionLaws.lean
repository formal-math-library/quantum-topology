/-
What a prequantum connection is not.
-/
import Canon.Geometry.Manifold.FlatConnection.SUnModuli
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The laws of a prequantum connection

A connection in a line bundle is a `Manifold.PrequantumConnection` only if it is smooth and
compatible with the metric of the fibres. On the trivial line bundle over the plane, with zero
curvature, the connections `d + dx` and `d + i x |x| dx` fail one of the two each. The rank is one
as soon as the bundle has the real model `ℂ`.

## Main results

* `finrank_fibre_eq_one`: the rank of a bundle with the real model `ℂ`.
* `not_exists_cov_add_re`: a flat connection that changes lengths is not prequantum.
* `not_exists_cov_add_mul_abs`: a flat metric connection that is not smooth is not prequantum.
-/

open Bundle Manifold
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace Checks.PrequantumConnectionLaws

/-- A complex vector space bundle whose real model is `ℂ` has complex rank one. -/
theorem finrank_fibre_eq_one {M : Type*} [TopologicalSpace M] (L : M → Type*)
    [TopologicalSpace (TotalSpace ℂ L)] [∀ x, NormedAddCommGroup (L x)]
    [∀ x, InnerProductSpace ℂ (L x)] [FiberBundle ℂ L] [VectorBundle ℝ ℂ L] (x : M) :
    Module.finrank ℂ (L x) = 1 := by
  have e := (trivializationAt ℂ L x).linearEquivAt ℝ x (mem_baseSet_trivializationAt ℂ L x)
  have h := e.finrank_eq
  rw [← Module.finrank_mul_finrank ℝ ℂ (L x), Complex.finrank_real_complex] at h
  omega

/-- The constant section one of the trivial line bundle is smooth. -/
theorem contMDiff_one : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
    fun x => TotalSpace.mk' ℂ x ((fun _ => (1 : ℂ)) x : Trivial ℂ ℂ x) := fun x =>
  (contMDiffAt_section x).mpr (by simpa using contMDiffAt_const)

/-- The connection `d + dx` on the trivial line bundle over the plane has curvature zero and is
smooth, but it is not prequantum: it is not compatible with the metric of the fibres. -/
theorem not_exists_cov_add_re : ¬ ∃ P : PrequantumConnection 𝓘(ℝ, ℂ) (Trivial ℂ ℂ) 0,
    ∀ (σ : Π z : ℂ, Trivial ℂ ℂ z) (x v : ℂ),
      P.cov σ x v = fderiv ℝ (σ : ℂ → ℂ) x v + v.re * σ x := by
  rintro ⟨P, hP⟩
  have h := P.cov_inner _ _ contMDiff_one contMDiff_one 0 (1 : ℂ)
  have h1 : P.cov (fun _ => (1 : ℂ)) 0 (1 : ℂ) = (1 : ℂ) := by simpa using hP (fun _ => (1 : ℂ)) 0 1
  have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun _ : ℂ => ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ) 0 (1 : ℂ) = 0 := by
    rw [mfderiv_const]
    rfl
  rw [h1] at h
  have h3 : (0 : ℂ) = ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ + ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ := h2.symm.trans h
  norm_num at h3

/-- The function `t |t|` is not smooth at zero. -/
theorem not_contDiffAt_mul_abs : ¬ ContDiffAt ℝ ∞ (fun t : ℝ => t * |t|) 0 := by
  intro h
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => t * |t|) (2 * |t|) t := by
    refine hasDerivAt_of_hasDerivAt_of_ne' (f := fun t : ℝ => t * |t|) (g := fun t => 2 * |t|)
      (x := 0) (fun t ht => ?_) (by fun_prop) (by fun_prop) t
    refine ((hasDerivAt_id' t).mul (hasDerivAt_abs ht)).congr_deriv ?_
    rw [one_mul, mul_comm t, sign_mul_self, two_mul]
  have h2 := ((h.fderiv_right (m := 1) (by norm_cast)).clm_apply
    (contDiffAt_const (c := (1 : ℝ)))).differentiableAt one_ne_zero
  simp only [fderiv_apply_one_eq_deriv, fun t => (hd t).deriv] at h2
  exact not_differentiableAt_abs_zero (by simpa using h2.const_mul (1 / 2))

/-- The connection `d + i x |x| dx` on the trivial line bundle over the plane has curvature zero
and is compatible with the metric of the fibres, but it is not prequantum: it is not smooth. -/
theorem not_exists_cov_add_mul_abs : ¬ ∃ P : PrequantumConnection 𝓘(ℝ, ℂ) (Trivial ℂ ℂ) 0,
    ∀ (σ : Π z : ℂ, Trivial ℂ ℂ z) (x v : ℂ),
      P.cov σ x v = fderiv ℝ (σ : ℂ → ℂ) x v + Complex.I * (x.re * |x.re|) * v.re * σ x := by
  rintro ⟨P, hP⟩
  have h := P.contMDiff_cov.contMDiff.contMDiff (σ := fun _ => (1 : ℂ)) contMDiff_one.contMDiffOn
  rw [contMDiffOn_univ] at h
  have h1 := ((contMDiffAt_hom_bundle _).1 (h 0)).2
  simp [ContinuousLinearMap.inCoordinates] at h1
  have h2 := h1.contDiffAt.clm_apply (contDiffAt_const (c := (1 : ℂ)))
  have h3 : ContDiffAt ℝ ∞ (fun x : ℂ => Complex.I * (x.re * |x.re|)) 0 :=
    h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x =>
      Eq.trans (by simp) (hP (fun _ => (1 : ℂ)) x 1).symm)
  have h4 := Complex.imCLM.contDiff.contDiffAt.comp 0
    (h3.comp (0 : ℝ) (f := fun t : ℝ => (t : ℂ)) Complex.ofRealCLM.contDiff.contDiffAt)
  exact not_contDiffAt_mul_abs (by simpa [Function.comp_def] using h4)

end Checks.PrequantumConnectionLaws
