import Canon.Geometry.Manifold.Complex
import Canon.Geometry.Manifold.Complex.Sanity
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.InnerProductSpace.PiL2


open scoped Manifold ContDiff UpperHalfPlane

namespace HT.Witnesses.Geometry.Manifold.Complex

theorem halfPlane : ComplexManifold ℂ ℍ :=
  { toIsManifold := inferInstance, toT2Space := inferInstance }

theorem coordTwo :
    ComplexManifold (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) :=
  { toIsManifold := inferInstance, toT2Space := inferInstance }

noncomputable def atlasHalfPlane : ComplexManifold.HolomorphicAtlas ℂ ℍ where
  charts := atlas ℂ ℍ
  exists_mem_source x := ⟨chartAt ℂ x, chart_mem_atlas ℂ x, mem_chart_source ℂ x⟩
  differentiableOn_trans _ he _ he' :=
    (ComplexManifoldSanity.contDiffOn_of_mem_contDiffGroupoid
      ((contDiffGroupoid ω 𝓘(ℂ)).compatible he he')).differentiableOn (by simp)

end HT.Witnesses.Geometry.Manifold.Complex
