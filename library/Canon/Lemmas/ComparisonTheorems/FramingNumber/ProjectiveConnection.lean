/-
The curvature of the complex projective plane in affine coordinates.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.CurvatureExamples
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The connection of the complex projective plane

The Levi-Civita connection of the Fubini-Study metric of the complex projective plane is `d + A` in
affine coordinates, with `A u w = -(h(u, z) w + h(w, z) u) / (1 + |z|²)` at the point `z`, for the
Hermitian form `h`.  This file computes its curvature `R` at the origin and the trace of `R ∧ R`
there.

## Main results

* `ComparisonTheorems.FramingNumber.clmTrace_wedgeAt_projectiveForm`: the trace of `R ∧ R`.
* `ComparisonTheorems.FramingNumber.clmTrace_projectiveForm`: the trace of `R`.
-/

open Manifold
open scoped Manifold ContDiff InnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace ComparisonTheorems.FramingNumber

section Hermitian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (E) in
/-- The trilinear map `(z, u, w) ↦ ⟪z, u⟫ w + ⟪z, w⟫ u`. -/
def symmetricMap : E →L[ℝ] E →L[ℝ] E →L[ℝ] E :=
  ((ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] E)).flip (ContinuousLinearMap.id ℝ E)).comp
    (innerMap E) + (ContinuousLinearMap.smulRightL ℝ E E).comp (innerMap E)

/-- The trilinear map `(z, u, w) ↦ -(h(u, z) w + h(w, z) u)` for a complex structure `J` and its
Hermitian form `h(u, z) = ⟪u, z⟫ + i ⟪u, J z⟫`. -/
def projectiveMap (J : E →L[ℝ] E) : E →L[ℝ] E →L[ℝ] E →L[ℝ] E :=
  -(symmetricMap E + (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) (E →L[ℝ] E)
    (ContinuousLinearMap.compL ℝ E E E J)).comp ((symmetricMap E).comp J))

/-- The value of `projectiveMap` on three vectors, through real inner products. -/
theorem projectiveMap_apply (J : E →L[ℝ] E) (z u w : E) :
    projectiveMap J z u w = -(⟪z, u⟫_ℝ • w + ⟪z, w⟫_ℝ • u +
      J (⟪J z, u⟫_ℝ • w + ⟪J z, w⟫_ℝ • u)) :=
  rfl

/-- The connection form `-(h(u, z) w + h(w, z) u) / (1 + |z|²)` of the Fubini-Study metric in affine
coordinates, for a complex structure `J`. -/
def projectiveForm (J : E →L[ℝ] E) (z : E) : E →L[ℝ] E →L[ℝ] E :=
  (1 / (1 + ‖z‖ ^ 2)) • projectiveMap J z

/-- The connection form is smooth. -/
theorem contDiff_projectiveForm (J : E →L[ℝ] E) : ContDiff ℝ ∞ (projectiveForm J) :=
  (contDiff_const.div (contDiff_const.add (contDiff_norm_sq ℝ)) fun x => by positivity).smul
    (projectiveMap J).contDiff

/-- The derivative of the connection form. -/
theorem hasFDerivAt_projectiveForm (J : E →L[ℝ] E) (z : E) :
    HasFDerivAt (projectiveForm J) ((1 / (1 + ‖z‖ ^ 2)) • projectiveMap J -
      (1 / 2 * (2 / (1 + ‖z‖ ^ 2)) ^ 2) • (innerMap E z).smulRight (projectiveMap J z)) z := by
  have h1 : HasFDerivAt (fun y : E => 1 / (1 + ‖y‖ ^ 2))
      (-((1 / 2 * (2 / (1 + ‖z‖ ^ 2)) ^ 2) • innerMap E z)) z := by
    refine (((hasFDerivAt_stereographicFactor z).const_mul (1 / 2)).congr_fderiv
      ?_).congr_of_eventuallyEq (.of_forall fun y => by ring)
    rw [smul_neg, smul_smul]
  refine (HasFDerivAt.smul (F := E →L[ℝ] E →L[ℝ] E) h1
    (ContinuousLinearMap.hasFDerivAt (projectiveMap J))).congr_fderiv ?_
  ext v
  simp [smul_smul]
  abel

/-- The curvature at the origin. -/
theorem spaceCurvature_projectiveForm (J : E →L[ℝ] E) (u v w : E) :
    (show E [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E) from spaceCurvature (projectiveForm J) 0) ![u, v] w =
      projectiveMap J u v w - projectiveMap J v u w := by
  rw [spaceCurvature_apply, (hasFDerivAt_projectiveForm J 0).fderiv]
  simp [projectiveForm]

end Hermitian

/-- Multiplication by the imaginary unit in the coordinates `(x₁, y₁, x₂, y₂)`. -/
def complexUnit : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun v := !₂[-v 1, v 0, -v 3, v 2]
      map_add' v w := by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' c v := by
        ext i
        fin_cases i <;> simp }

/-- The imaginary unit takes `(x₁, y₁, x₂, y₂)` to `(-y₁, x₁, -y₂, x₂)`. -/
theorem complexUnit_apply (v : EuclideanSpace ℝ (Fin 4)) :
    complexUnit v = !₂[-v 1, v 0, -v 3, v 2] :=
  rfl

/-- The trace of an endomorphism in coordinates. -/
theorem clmTrace_euclideanSpace (T : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) :
    clmTrace (EuclideanSpace ℝ (Fin 4)) T = ∑ i, T (EuclideanSpace.single i 1) i := by
  refine (LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 4) ℝ)).trans ?_
  simp [EuclideanSpace.inner_single_left]

/-- The inner product in coordinates. -/
theorem inner_euclideanSpace (u v : EuclideanSpace ℝ (Fin 4)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  simp [PiLp.inner_apply, Fin.sum_univ_four, mul_comm]

/-- The curvature at the origin of the connection of the complex projective plane. -/
def projectiveCurvature : EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ]
    (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) :=
  spaceCurvature (projectiveForm complexUnit) 0

/-- The curvature at the origin in terms of the trilinear map `projectiveMap`. -/
theorem projectiveCurvature_apply (u v w : EuclideanSpace ℝ (Fin 4)) :
    projectiveCurvature ![u, v] w =
      projectiveMap complexUnit u v w - projectiveMap complexUnit v u w :=
  spaceCurvature_projectiveForm complexUnit u v w

/-- **The trace of `R ∧ R`** at the origin of the complex projective plane. -/
theorem clmTrace_wedgeAt_projectiveForm :
    clmTrace (EuclideanSpace ℝ (Fin 4)) (wedgeAt projectiveCurvature projectiveCurvature
      (EuclideanSpace.basisFun (Fin 4) ℝ)) = -48 := by
  have h : ⇑(EuclideanSpace.basisFun (Fin 4) ℝ) =
      ![!₂[1, 0, 0, 0], !₂[0, 1, 0, 0], !₂[0, 0, 1, 0], !₂[0, 0, 0, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [h, clmTrace_wedgeAt_four, clmTrace_euclideanSpace, clmTrace_euclideanSpace,
    clmTrace_euclideanSpace]
  simp only [Fin.sum_univ_four, mul_apply_eq_comp, projectiveCurvature_apply,
    projectiveMap_apply, complexUnit_apply, inner_euclideanSpace]
  simp
  norm_num

/-- **The trace of `R`** at the origin of the complex projective plane is zero. -/
theorem clmTrace_projectiveForm (v : Fin 2 → EuclideanSpace ℝ (Fin 4)) :
    clmTrace (EuclideanSpace ℝ (Fin 4)) (projectiveCurvature v) = 0 := by
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv, clmTrace_euclideanSpace]
  simp only [Fin.sum_univ_four, projectiveCurvature_apply, projectiveMap_apply, complexUnit_apply,
    inner_euclideanSpace]
  simp
  ring

end ComparisonTheorems.FramingNumber
