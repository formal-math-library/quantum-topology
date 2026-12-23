/-
The closure of the exterior of a knot by an annulus as a product attached to the exterior.
-/
import Canon.Lemmas.ComplementaryLemmas.PreferredClosure.ProductAttached
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.AttachedProduct

/-!
# The standard closure as an attached product

The closure of the exterior of a knot in a 3-manifold by an annulus consists of the exterior of a
slightly thicker tube and of the product of a punctured torus and a circle.

## Main result

* `ComplementaryLemmas.PreferredClosure.isProductAttached_closed`
-/

open Set Topology
open scoped ContDiff Manifold

namespace ComplementaryLemmas.PreferredClosure

open GaugeAnalysis GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior FurtherProofs.InstantonKnot

/-- The boundary circle of the punctured torus is embedded. -/
theorem isEmbedding_puncturedTorusCircle : IsEmbedding puncturedTorusCircle :=
  (isOpenEmbedding_squareChart.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _ _

/-- The exterior and the product in the standard closure of the knot. -/
theorem isProductAttached_closed {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] [T2Space Z]
    {K : Knot.Link (𝓡 3) Z 1} (T : Knot.Tube K) :
    IsProductAttached (thickTube T) puncturedTorusCircle (thinExterior T) (attachedProduct T) where
  isOfType := isOfType_puncturedTorus
  isEmbedding_boundary := isEmbedding_puncturedTorusCircle
  range_boundary := range_puncturedTorusCircle
  isEmbedding_exterior := isEmbedding_thinExterior T
  isEmbedding_product := (isClosedEmbedding_attachedProduct T).isEmbedding
  range_union := range_thinExterior_union T
  range_inter := range_thinExterior_inter T
  attached := thinExterior_apply T

end ComplementaryLemmas.PreferredClosure
