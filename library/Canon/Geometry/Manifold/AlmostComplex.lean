import Canon.Geometry.Manifold.VectorBundle.TangentStructure
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Tangent


open scoped Manifold ContDiff

structure IsAlmostComplexStructure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (J : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) : Prop where
  comp_self : ∀ x, (J x).comp (J x) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x)
  contMDiff : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞ fun x =>
    Bundle.TotalSpace.mk'
      (E := fun x : M => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) x (J x)

section Integrable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]







structure IsIntegrableAlmostComplexStructure
    (J : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) : Prop
    extends IsAlmostComplexStructure J where
  exists_chart : ∀ x : M, ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M, x ∈ e.source ∧
    ∀ y ∈ e.source, ∀ v : TangentSpace 𝓘(ℝ, E) y,
      (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y (J y v)) =
        Complex.I • (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y v)

end Integrable
