/-
A smooth pointed diagram which models the circles of a layout.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.KeepSquareData
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripCircles

/-!
# A smooth model of the diagram of a layout

The surface over the equator with the circles of a layout and the pole on the first sheet is the
image of a smooth diagram with one base point.

## Main definitions

* `FloerAnalysis.BDC.StripLayout.IsModel`: the image is that surface with these circles.
-/

open Set Manifold BranchedCover.BridgeModel

noncomputable section

namespace FloerAnalysis.BDC.StripLayout

open Canon.Floer.Heegaard

attribute [local instance] PointedHeegaardDiagram.topologicalSpace

variable {g : ℕ} {X : Type} (L : StripLayout g X) {Y : Type*} [TopologicalSpace Y]
  (π : Y → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (s : Fin 2 → C(L.data.upperOff, Y))
  (α β : Fin g → Circle → Y) (H : PointedHeegaardDiagram)

/-- The map carries the diagram to the surface over the equator, its circles to the named ones and
its base point to the pole on the first sheet. -/
structure IsModel (ι : H.surface → Y) : Prop where
  isEmbedding : Topology.IsEmbedding ι
  range_eq : range ι = π ⁻¹' equator
  genus_eq : H.genus = g
  numBasepoints_eq : H.numBasepoints = 1
  alpha_eq : ∀ (i : Fin (H.genus + H.numBasepoints - 1)) (i' : Fin g), i.val = i'.val →
    ι '' H.curves.alpha i = range (α i')
  beta_eq : ∀ (i : Fin (H.genus + H.numBasepoints - 1)) (i' : Fin g),
    i.val = i'.val → ι '' H.curves.beta i = range (β i')
  base_eq : ∀ l, ι (H.curves.base l) = s 0 ⟨pole, L.pole_mem_upperOff⟩

end FloerAnalysis.BDC.StripLayout

end
