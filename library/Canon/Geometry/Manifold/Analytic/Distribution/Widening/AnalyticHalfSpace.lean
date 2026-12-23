import Canon.Geometry.Manifold.Analytic.Distribution
import Mathlib.Geometry.Manifold.Instances.Real

open scoped Manifold ContDiff
open TopologicalSpace Set

namespace AnalyticHalfSpaceWidening

/-- The closed half line with the model `𝓡∂ 1` is a real analytic manifold (with boundary): the
instance is Mathlib's for a model space; paracompactness and `T2Space` are not shown here.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §3.1, unnumbered
(p. 332, pdf p. 14).
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
theorem isManifold_halfSpace : IsManifold (𝓡∂ 1) ω (EuclideanHalfSpace 1) :=
  inferInstance

/-- The coordinate `y ↦ y₀` of the closed half line is a section of `𝒜` over the whole space,
for the model with boundary `𝓡∂ 1`.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §3.1, unnumbered
(p. 332, pdf p. 14).
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
theorem coord_mem_realAnalyticSubalgebra :
    (fun y : (⊤ : Opens (EuclideanHalfSpace 1)) => ((y.1.1 0 : ℝ) : ℂ)) ∈
      realAnalyticSubalgebra (𝓡∂ 1) (EuclideanHalfSpace 1) ⊤ := by
  have hg : ContDiff ℝ ω (fun v : EuclideanSpace ℝ (Fin 1) => ((v 0 : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 1))).contDiff
  exact (hg.contMDiff.comp (𝓡∂ 1).contMDiff).comp contMDiff_subtype_val

/-- The model `𝓡∂ 1` is not boundaryless: the point `-1` of `ℝ¹` lies outside its range. This
is the source's standing assumption (a manifold has no boundary), negated at the instance above.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §3.1, unnumbered
(p. 332, pdf p. 14).
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
theorem not_boundaryless_halfSpace : ¬ (𝓡∂ 1).Boundaryless := by
  intro h
  have hr := h.range_eq_univ
  rw [range_modelWithCornersEuclideanHalfSpace] at hr
  have hm : EuclideanSpace.single (0 : Fin 1) (-1 : ℝ) ∈
      {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0} := hr ▸ mem_univ _
  norm_num at hm

/-- The widening: on the closed half line, a manifold with boundary, the coordinate is
a section of `𝒜`, and the model is not boundaryless.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §3.1, unnumbered
(p. 332, pdf p. 14).
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
theorem realAnalytic_widening :
    (fun y : (⊤ : Opens (EuclideanHalfSpace 1)) => ((y.1.1 0 : ℝ) : ℂ)) ∈
      realAnalyticSubalgebra (𝓡∂ 1) (EuclideanHalfSpace 1) ⊤ ∧ ¬ (𝓡∂ 1).Boundaryless :=
  ⟨coord_mem_realAnalyticSubalgebra, not_boundaryless_halfSpace⟩

end AnalyticHalfSpaceWidening
