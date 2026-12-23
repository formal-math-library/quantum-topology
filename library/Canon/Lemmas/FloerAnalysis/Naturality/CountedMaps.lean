import Canon.FloerAnalysis.Naturality.Continuation

/-!
# The coefficients of a continuation map

The map of complexes of a family over the strip is the map on levels whose coefficients are the
counts of the strips of the family.

## Main results

* `FloerAnalysis.continuationChainMap_eq_levelMap`
-/

open scoped Manifold ContDiff
open HeegaardFloer Set

namespace FloerAnalysis

/-- The coefficients of the map of complexes of a family are its counts. -/
theorem continuationChainMap_eq_levelMap {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o) (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) Y)
    (K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace D.Surface (D.genus + 1 - 1))) :
    continuationChainMap D f s K = levelMap (fun (x y : D.spinGenerators s) =>
      continuationCount (range ∘ D.lower) (range ∘ D.upper) D.basepoint K x.1.1 y.1.1) f.levels :=
  rfl

end FloerAnalysis
