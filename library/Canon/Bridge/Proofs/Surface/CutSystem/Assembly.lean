/-
Closed paths of maximal cut systems of smooth curves.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.SimplyConnected

/-!
# Closed paths of smooth cut systems

In the graph of maximal cut systems of smooth curves a closed path is homotopic to the constant one.

## Main results

* `Canon.CutVertex.isHomotopic_singleton`
-/

open scoped Manifold ContDiff

namespace Canon.CutVertex

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {n : ℕ}

/-- A closed path of vertices is homotopic to the constant one. -/
theorem isHomotopic_singleton (o : ManifoldOrientation (𝓡 2) F) {x : CutVertex n F}
    {l : List (CutVertex n F)} (hl : IsPath (x :: l)) (hlast : (x :: l).getLast? = some x) :
    IsHomotopic (x :: l) [x] :=
  isHomotopic o hl (List.isChain_singleton x) rfl hlast

end Canon.CutVertex
