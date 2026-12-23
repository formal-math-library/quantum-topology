/-
The form of type (1,1) in the curvature of a connection on the tangent bundle of a complex manifold.
-/
import Canon.Lemmas.RozanskyWitten.AlternatingForms
import Canon.Lemmas.RozanskyWitten.AntilinearCalculus
import Canon.Manifold.AtiyahClass

/-!
# The Atiyah form is the part of type `(1, 1)` of the curvature

A connection `∇` of type `(1, 0)` on the holomorphic tangent bundle of a complex manifold gives,
together with `∂̄`, a connection in the usual sense. Its curvature is a sum of forms of type
`(2, 0)` and `(1, 1)`. The second one is `Manifold.atiyahForm`.

## Main results

* `Checks.AtiyahCurvature.exists_curvature_eq`: the curvature is a complex bilinear form plus the
  alternated Atiyah form.
* `Checks.AtiyahCurvature.eq_atiyahForm`: no other conjugate linear form has this property.
-/

open scoped Manifold ContDiff Topology
open Complex (I)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Checks.AtiyahCurvature

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The covariant derivative of the vector field `Y` along the constant field `u`, for the
connection `∇ + ∂̄` with the symbols `N` in a chart. -/
def covariantDeriv (N : E → E →L[ℂ] E →L[ℂ] E) (u : E) (Y : E → E) (z : E) : E :=
  fderiv ℝ Y z u + N z u (Y z)

/-- The curvature `∇_u ∇_v w - ∇_v ∇_u w` on the constant fields `u`, `v`, `w` of a chart. -/
def curvature (N : E → E →L[ℂ] E →L[ℂ] E) (z u v w : E) : E :=
  covariantDeriv N u (covariantDeriv N v fun _ => w) z -
    covariantDeriv N v (covariantDeriv N u fun _ => w) z

/-- The curvature in terms of the derivatives of the symbols. -/
theorem curvature_apply {N : E → E →L[ℂ] E →L[ℂ] E} {z : E} (hN : DifferentiableAt ℝ N z)
    (u v w : E) : curvature N z u v w =
      fderiv ℝ N z u v w + N z u (N z v w) - (fderiv ℝ N z v u w + N z v (N z u w)) := by
  have h : ∀ a b : E, covariantDeriv N a (covariantDeriv N b fun _ => w) z =
      fderiv ℝ N z a b w + N z a (N z b w) := fun a b => by
    let A : (E →L[ℂ] E →L[ℂ] E) →L[ℂ] E :=
      (ContinuousLinearMap.apply ℂ E w).comp (ContinuousLinearMap.apply ℂ (E →L[ℂ] E) b)
    have e : covariantDeriv N b (fun _ => w) = fun y => A.restrictScalars ℝ (N y) :=
      funext fun y => by simp [covariantDeriv, A]
    have h' : HasFDerivAt (fun y => A.restrictScalars ℝ (N y))
        ((A.restrictScalars ℝ).comp (fderiv ℝ N z)) z :=
      (A.restrictScalars ℝ).hasFDerivAt.comp z hN.hasFDerivAt
    rw [covariantDeriv, e, h'.fderiv]
    rfl
  rw [curvature, h, h]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
  {Γ : X → E →L[ℂ] E →L[ℂ] E}

/-- The Atiyah form is `∂̄` of the symbols in the chart. -/
theorem atiyahForm_apply (Γ : X → E →L[ℂ] E →L[ℂ] E) (x : X) (u : E) :
    atiyahForm Γ x (fun _ => u) = dbarAt (christoffelInChart Γ x) (extChartAt 𝓘(ℂ, E) x x) u := by
  change antilinearPart (E := E) _ _ = _
  rw [antilinearPart_ofSubsingleton]
  rfl

/-- The curvature has no part of type `(0, 2)`: it is the sum of a complex bilinear form and of the
Atiyah form, made alternating. -/
theorem exists_curvature_eq (hΓ : IsConnectionOneZero Γ) (x : X) :
    ∃ F : E →L[ℂ] E →L[ℂ] E →L[ℂ] E, ∀ u v w : E,
      curvature (christoffelInChart Γ x) (extChartAt 𝓘(ℂ, E) x x) u v w =
        F u v w + (atiyahForm Γ x (fun _ => u) v w - atiyahForm Γ x (fun _ => v) u w) := by
  set N := christoffelInChart Γ x
  set z := extChartAt 𝓘(ℂ, E) x x
  have hd : DifferentiableAt ℝ N z := ((hΓ x).contDiffAt ((isOpen_extChartAt_target x).mem_nhds
    (mem_extChartAt_target x))).differentiableAt (by simp)
  let K : E →L[ℂ] E →L[ℂ] E →L[ℂ] E :=
    dholAt N z + (ContinuousLinearMap.compL ℂ E E E).bilinearComp (N z) (N z)
  refine ⟨K - K.flip, fun u v w => ?_⟩
  rw [curvature_apply hd, atiyahForm_apply, atiyahForm_apply]
  simp only [K, sub_apply, add_apply, ContinuousLinearMap.flip_apply, dholAt_apply, dbarAt_apply,
    smul_apply, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply]
  module

/-- The Atiyah form is the only form that is conjugate linear in the first vector, complex linear
in the second one and gives the curvature, up to a complex bilinear form. -/
theorem eq_atiyahForm (hΓ : IsConnectionOneZero Γ) (x : X) {B : E →L[ℝ] E →L[ℂ] E →L[ℂ] E}
    (hB : ∀ u, B (I • u) = -(I • B u)) {F : E →L[ℂ] E →L[ℂ] E →L[ℂ] E}
    (h : ∀ u v w, curvature (christoffelInChart Γ x) (extChartAt 𝓘(ℂ, E) x x) u v w =
      F u v w + (B u v w - B v u w)) (u : E) :
    B u = atiyahForm Γ x (fun _ => u) := by
  obtain ⟨F', hF'⟩ := exists_curvature_eq hΓ x
  ext v w
  have h₁ := (h u v w).symm.trans (hF' u v w)
  have h₂ := (h (I • u) v w).symm.trans (hF' (I • u) v w)
  have h₃ : atiyahForm Γ x (fun _ => I • u) = -(I • atiyahForm Γ x fun _ => u) := by
    rw [atiyahForm_apply, atiyahForm_apply]
    exact conjLinearPart_I_smul _ u
  rw [hB, h₃] at h₂
  simp only [map_smul, smul_apply, neg_apply] at h₂
  have h₄ : F u v w - B u v w - B v u w =
      F' u v w - atiyahForm Γ x (fun _ => u) v w - atiyahForm Γ x (fun _ => v) u w :=
    smul_right_injective E Complex.I_ne_zero (by linear_combination (norm := module) h₂)
  linear_combination (norm := module) (2⁻¹ : ℂ) • h₁ - (2⁻¹ : ℂ) • h₄

end Checks.AtiyahCurvature
