import Canon.Geometry.Manifold.Analytic.Subanalytic
import Mathlib.Geometry.Manifold.Instances.Real

open scoped Manifold ContDiff
open Set TopologicalSpace

namespace SubanalyticWidening

/-- A point of a Hausdorff charted space over a real model with corners is subanalytic: near every
point it is the image of the proper constant map from the `0`-dimensional space `ℝ⁰`, with nothing
subtracted (the empty open subset of `ℝ` maps onto `∅`). No analytic structure or absence of
boundary is asked of the target.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, Definition 2.1 (p. 329).
Catalogue: rt-def-subanalytic-set.
-/
theorem isSubanalytic_singleton {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M] (p : M) : IsSubanalytic I ({p} : Set M) := by
  intro q
  have : IsEmpty (⊥ : Opens ℝ) := ⟨fun n => n.2⟩
  refine ⟨univ, isOpen_univ, trivial, 1, fun _ => {p}, fun _ => ∅, fun _ => ?_, fun _ => ?_,
    by ext; simp⟩
  · refine ⟨EuclideanSpace ℝ (Fin 0), EuclideanSpace ℝ (Fin 0), EuclideanSpace ℝ (Fin 0),
      inferInstance, inferInstance, inferInstance, inferInstance, 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)),
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, fun _ => p,
      fun _ => trivial, contMDiff_const, (continuous_const.codRestrict _).isProperMap, ?_⟩
    exact range_const
  · exact ⟨ℝ, ℝ, (⊥ : Opens ℝ), inferInstance, inferInstance, inferInstance, inferInstance,
      𝓘(ℝ, ℝ), inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      fun _ => p, fun _ => trivial, contMDiff_const, (continuous_const.codRestrict _).isProperMap,
      range_eq_empty _⟩

/-- The witness: on the closed half-line `EuclideanHalfSpace 1`, modelled on `𝓡∂ 1` (a real
analytic manifold with boundary, outside the source's standing assumption), every point, the
boundary point `0` included, is a subanalytic subset.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, Definition 2.1 (p. 329).
Catalogue: rt-def-subanalytic-set.
-/
theorem isSubanalytic_singleton_halfSpace (p : EuclideanHalfSpace 1) :
    IsSubanalytic (𝓡∂ 1) ({p} : Set (EuclideanHalfSpace 1)) :=
  haveI : T2Space (EuclideanHalfSpace 1) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})
  isSubanalytic_singleton (𝓡∂ 1) p

/-- The dropped assumption fails at the witness: the model `𝓡∂ 1` is not boundaryless (the point
`-1` of `ℝ¹` is not in the range of the model), so `EuclideanHalfSpace 1` is not a manifold without
boundary, as the source's real analytic manifolds are.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §2.1 (p. 329).
Catalogue: rt-def-subanalytic-set.
-/
theorem not_boundaryless_halfSpace : ¬ (𝓡∂ 1).Boundaryless := by
  intro h
  have hr := h.range_eq_univ
  rw [range_modelWithCornersEuclideanHalfSpace] at hr
  have hm : (WithLp.toLp 2 (fun _ => (-1 : ℝ)) : EuclideanSpace ℝ (Fin 1)) ∈
      {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y.ofLp 0} := hr ▸ mem_univ _
  norm_num at hm

/-- The printed case back: on `ℝ` (boundaryless, real analytic) a point is subanalytic.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, Definition 2.1 (p. 329).
Catalogue: rt-def-subanalytic-set.
-/
theorem isSubanalytic_singleton_real (p : ℝ) : IsSubanalytic 𝓘(ℝ, ℝ) ({p} : Set ℝ) :=
  isSubanalytic_singleton 𝓘(ℝ, ℝ) p

end SubanalyticWidening
