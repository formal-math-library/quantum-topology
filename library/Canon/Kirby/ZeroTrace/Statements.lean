/-
The trace embedding lemma: statement.
-/
import Canon.Kirby.ZeroTrace
import Canon.Knot.SliceKnot
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The trace embedding lemma

Smooth sliceness of a knot depends only on its 0-trace: the knot is slice exactly when the trace
embeds smoothly in the 4-sphere, equivalently in `ℝ⁴`.
-/

open scoped Manifold ContDiff

namespace Knot

/-- **Trace embedding lemma.**  Every knot `K` in the 3-sphere has a 0-trace `X₀(K)`.  (1) For
every 0-trace, `K` is smoothly slice if and only if the trace embeds smoothly in the 4-sphere,
and if and only if it embeds smoothly in `ℝ⁴`.  (2) So two knots with diffeomorphic 0-traces,
orientations aside, are both slice or both not slice.

Catalogue: qt-thm-w-trace-embedding-lemma-smooth-sliceness-depends-o
First proved or stated (we believe): Fox, Milnor (1966), Singularities of 2-spheres in 4-space and cobordism of knots; Kirby, Melvin (1978), Slice knots and property R. -/
theorem trace_embedding_lemma :
    (∀ K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
        (_ : IsManifold (𝓡∂ 4) ∞ W) (o : Manifold.Orientation (𝓡∂ 4) W),
        Kirby.IsZeroTrace K W o) ∧
    (∀ (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (W : Type)
      [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
      (o : Manifold.Orientation (𝓡∂ 4) W), Kirby.IsZeroTrace K W o →
        (IsSlice K ↔ ∃ f : W → Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1,
          Manifold.IsSmoothEmbedding (𝓡∂ 4) (𝓡 4) ∞ f) ∧
        (IsSlice K ↔ ∃ f : W → EuclideanSpace ℝ (Fin 4),
          Manifold.IsSmoothEmbedding (𝓡∂ 4) (𝓡 4) ∞ f)) ∧
    ∀ (K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (W : Type)
      [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
      (o : Manifold.Orientation (𝓡∂ 4) W) (W' : Type) [TopologicalSpace W']
      [ChartedSpace (EuclideanHalfSpace 4) W'] [IsManifold (𝓡∂ 4) ∞ W']
      (o' : Manifold.Orientation (𝓡∂ 4) W'), Kirby.IsZeroTrace K W o →
        Kirby.IsZeroTrace K' W' o' → Nonempty (W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W') →
          (IsSlice K ↔ IsSlice K') :=
  sorry

end Knot
