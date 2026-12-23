/-
Simple closed curves of the two parts of the library.
-/
import Canon.Lemmas.Links3.Proofs.Surface.SmoothCurve
import Canon.Surface.SmoothLoop

/-!
# Simple closed curves and smooth loops

A simple closed curve has a regular parametrisation of period one, a smooth loop is the image of a
smooth embedding of the circle.

## Main result

* `Skein.isSmoothLoop_range_curve`: the image of a simple closed curve is a smooth loop.
-/

open scoped Manifold ContDiff

/-- The image of a simple closed curve is a smooth loop. -/
theorem Skein.isSmoothLoop_range_curve {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (c : Canon.SimpleClosedCurve (𝓡 2) S) : Surface.IsSmoothLoop (𝓡 2) c.range :=
  let ⟨δ, hδ, hs, hi, hd⟩ := Published3.Links.SmoothDiagram.exists_circle c
  ⟨δ, hs, hi, hd, Published3.Links.SmoothDiagram.range_eq hδ⟩
