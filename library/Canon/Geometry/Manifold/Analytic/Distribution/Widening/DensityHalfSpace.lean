import Canon.Geometry.Manifold.Analytic.Distribution
import Mathlib.Geometry.Manifold.Instances.Real

open scoped Manifold ContDiff
open TopologicalSpace Set

namespace DensityHalfSpaceWidening

/-- The closed half line with the model `𝓡∂ 1` is a real analytic manifold (with boundary).
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §4.1, unnumbered
(p. 342, pdf p. 24).
Catalogue: rt-def-sheaf-densities. -/
theorem isManifold_halfSpace : IsManifold (𝓡∂ 1) ω (EuclideanHalfSpace 1) :=
  inferInstance

/-- The density `|dx|` of the closed half line (coefficient `1` in every chart, all charts being
the identity, so every chart change has Jacobian `1`) is a density over the whole space, for the
model with boundary `𝓡∂ 1`.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §4.1, unnumbered
(p. 342, pdf p. 24).
Catalogue: rt-def-sheaf-densities. -/
theorem one_mem_densitySections_halfSpace :
    (fun _ => (1 : ℂ)) ∈ densitySections (𝓡∂ 1) (EuclideanHalfSpace 1) ⊤ := by
  intro x
  refine ⟨fun _ => 1, analyticAt_const, Filter.Eventually.of_forall fun y _ => ?_⟩
  have e : tangentCoordChange (𝓡∂ 1) x.1 y y = ContinuousLinearMap.id ℝ _ := by
    ext1 v
    exact tangentCoordChange_self (I := 𝓡∂ 1) (x := x.1) (z := y)
      (by simp only [extChartAt_source, chartAt_self_eq, OpenPartialHomeomorph.refl_source,
        mem_univ])
  rw [e, ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id]
  simp

/-- The model `𝓡∂ 1` is not boundaryless: the point `-1` of `ℝ¹` lies outside its range. This
is the library's form `I.Boundaryless` of the source's standing assumption (a manifold has no
boundary), negated for the model of the instance above; that the
half line has a boundary point is not proved here.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems.
Catalogue: rt-def-sheaf-densities. -/
theorem not_boundaryless_halfSpace : ¬ (𝓡∂ 1).Boundaryless := by
  intro h
  have hr := h.range_eq_univ
  rw [range_modelWithCornersEuclideanHalfSpace] at hr
  have hm : EuclideanSpace.single (0 : Fin 1) (-1 : ℝ) ∈
      {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0} := hr ▸ mem_univ _
  norm_num at hm

/-- The widening: on the closed half line, a manifold with boundary, `|dx|` is a
density with real analytic coefficients, and the model is not boundaryless.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §4.1, unnumbered
(p. 342, pdf p. 24).
Catalogue: rt-def-sheaf-densities. -/
theorem density_widening :
    (fun _ => (1 : ℂ)) ∈ densitySections (𝓡∂ 1) (EuclideanHalfSpace 1) ⊤ ∧
      ¬ (𝓡∂ 1).Boundaryless :=
  ⟨one_mem_densitySections_halfSpace, not_boundaryless_halfSpace⟩

end DensityHalfSpaceWidening
