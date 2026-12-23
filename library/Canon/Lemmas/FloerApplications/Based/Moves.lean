/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerApplications.Based.Diagram

/-!
# Moves between based diagrams

The results of
`Canon.FloerAnalysis.Moves`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Set Topology

open scoped Manifold ContDiff

namespace FarFloer.Based

open FloerAnalysis

namespace BasedDiagram

variable (D : BasedDiagram) (z : Set D.Surface) (D' : BasedDiagram) (z' : Set D'.Surface)

/-- The diffeomorphism `e` of the surfaces is a *diffeomorphism of the based diagrams* `D` and
`D'`: it preserves orientation, carries the lower circles of `D` to those of `D'`, the upper
circles to the upper circles and the basepoints to the basepoints. -/
def IsPointedDiffeomorphism (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface) : Prop :=
  IsOrientationPreservingOn e univ ∧
    range (fun i => range (e ∘ D.lower i)) = range (range ∘ D'.lower) ∧
    range (fun i => range (e ∘ D.upper i)) = range (range ∘ D'.upper) ∧
    e '' range D.w = range D'.w

/-- The identity is a diffeomorphism of based diagrams. -/
theorem isPointedDiffeomorphism_refl (B : BasedDiagram) :
    B.IsPointedDiffeomorphism B (Diffeomorph.refl 𝓘(ℝ, ℂ) B.Surface ∞) := by
  refine ⟨fun x _ => ?_, by simp [Function.comp_def], by simp [Function.comp_def], by simp⟩
  have h : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⇑(Diffeomorph.refl 𝓘(ℝ, ℂ) B.Surface ∞)) x =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) x) := by
    rw [Diffeomorph.coe_refl]
    exact mfderiv_id
  rw [h]
  show 0 < LinearMap.det (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
  rw [LinearMap.det_id]
  exact one_pos

end BasedDiagram

end FarFloer.Based
