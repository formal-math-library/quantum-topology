/-
The colour that the regions of a tangle diagram without ends put on its points.
-/
import Canon.BarNatan.LinkCode
import Canon.ClarkMorrisonWalker.StepSurface

/-!
# Colours from regions

The regions of a link diagram are coloured like a checkerboard with the outer region `false`, and
each point of the diagram has the colour of the region on its left.

## Main definition

* `Export.IsRegionColour`: the colour of the regions on the left.
-/

open BarNatan ClarkMorrisonWalker Sum

namespace Export

/-- A colour of the points of the link diagram `X`, its darts and closed curves without
crossings, is **read from the regions** if there is a checkerboard colouring of the regions,
`false` at the base point of the disk and different on the two sides of every arc and closed
curve, such that each point has the colour of the region on the left of the oriented strand.

See more: clark-morrison-walker-functoriality p.61 ; rasmussen-slice-genus p.5
Convention: the region of a marked point lies before it counterclockwise around its crossing, so on the right of the strand looking out along it; it is hence on the left exactly where the strand arrives. The colour is the parity of the nesting depth on the left, the outer region being the one at the base point. -/
def IsRegionColour (X : OrientedTangleDiagram []) (k : CodePoint X.toCode → Bool) : Prop :=
  ∃ χ : Fin X.regions → Bool, χ (X.base none) = false ∧
    (∀ x, χ (X.region (X.arcs.pair x)) = !χ (X.region x)) ∧
    (∀ l, ¬((X.sides l).map χ).IsDiag) ∧
    (∀ x, k (inl (OrientedTangleDiagram.dartOf x)) = (χ (X.region x) ^^ X.start x)) ∧
    ∀ l, k (inr l) = χ (X.left l)

end Export
