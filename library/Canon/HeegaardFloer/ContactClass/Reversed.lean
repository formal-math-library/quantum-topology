/-
The based manifold with the opposite orientation.
-/
import Canon.FloerAnalysis.Naturality.Based

/-!
# The based manifold `(-Y, w)`

The groups in which the contact classes live are those of the manifold with the opposite
orientation, at a chosen point.

## Main definition

* `HeegaardFloer.reversedBased o w`: the based manifold `(-Y, w)`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace HeegaardFloer

open FloerAnalysis

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]

/-- The based manifold `(-Y, w)`: the manifold with the opposite orientation and the chosen
point `w`.

See more: standard textbooks
Convention: the same underlying manifold, so vector fields and their classes are those of `Y`. -/
abbrev reversedBased (o : Manifold.Orientation (𝓡 3) Y) (w : Y) : BasedThreeManifold :=
  ⟨Y, -o, w⟩

end HeegaardFloer

end
