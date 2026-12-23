/-
The area form of the complex plane.
-/
import Canon.Geometry.Manifold.Symplectic.Tame
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The area form of the plane

## Main definitions

* `BareCurves.planeForm`: the plane as a symplectic manifold.

This file contains definitions for lemmas only.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace BareCurves

private def areaForm : ℂ [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin (Complex.reCLM.smulRight
    (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) Complex.imCLM))

private theorem areaForm_apply (v w : ℂ) : areaForm ![v, w] = v.re * w.im - w.re * v.im := by
  simp [areaForm, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ,
    Fin.removeNth_apply]
  ring

private theorem eq_zero_of_areaForm (v : ℂ) (h : ∀ w, areaForm ![v, w] = 0) : v = 0 := by
  have h1 := (areaForm_apply v 1).symm.trans (h 1)
  have h2 := (areaForm_apply v Complex.I).symm.trans (h Complex.I)
  exact Complex.ext (by simpa using h2) (by simpa using h1)

private theorem localTwoForm_areaForm (x y : ℂ) :
    Manifold.localTwoForm 𝓘(ℝ, ℂ) ℂ (fun _ => areaForm) x y = areaForm := by
  ext v
  simp [Manifold.localTwoForm, chartAt_self_eq]
  rfl

/-- The symplectic form `dx ∧ dy` of the complex plane. -/
def planeForm : SymplecticForm 𝓘(ℝ, ℂ) ℂ where
  toFun _ := areaForm
  contDiffWithinAt _ := (contDiffWithinAt_const (c := areaForm)).congr_of_mem
    (fun _ _ => localTwoForm_areaForm _ _) (by simp)
  closed _ := by
    rw [funext (localTwoForm_areaForm _), modelWithCornersSelf_coe, range_id, extDerivWithin_univ]
    ext v
    simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  nondegenerate _ := eq_zero_of_areaForm

/-- The values of the area form. -/
theorem planeForm_apply (x v w : ℂ) :
    planeForm.toFun x ![v, w] = v.re * w.im - w.re * v.im :=
  areaForm_apply v w

end BareCurves
