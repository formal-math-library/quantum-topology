/-
The identity cobordisms.
-/
import Canon.FiniteTypeFoundations.Cobordism.Basic
import Canon.Lemmas.FiniteTypeFoundations.ProductModel
import Canon.Lemmas.FiniteTypeFoundations.Topology.BoundaryOrientation

/-!
# The identity of an object of the category of cobordisms

The identity of `g` is the product `F_g × [-1, 1]`, parametrised by the identity on both ends and
by the height on the side.

## Main definitions

* `FiniteTypeFoundations.Cobordism.identity g`.
-/

open Set Topology

noncomputable section

namespace FiniteTypeFoundations

/-- The product has an orientation preserved by its parametrisation. -/
theorem exists_product_orientation (g : ℕ) :
    ∃ o : TopManifold.Orientation 3 (standardSurface g × Icc (-1 : ℝ) 1),
      PreservesBoundaryOrientation o (productParam g) :=
  exists_preservesBoundaryOrientation (isTopologicalManifold_product g)
    (isEmbedding_productParam g) (range_productParam g) (nonempty_orientation_product g)

/-- The **identity cobordism** of `g`: the manifold `F_g × [-1, 1]`, whose boundary is parametrised
by `x ↦ (x, 1)` on the top, `x ↦ (x, -1)` on the bottom and by rim point and height on the side.

See more: chm-functorial-lmo-invariant p.9
Convention: the parametrisation is the one of the figure, read on the model; the orientation is chosen so that it is preserved, which determines it, the product being connected. -/
def Cobordism.identity (g : ℕ) : Cobordism g g where
  carrier := standardSurface g × Icc (-1 : ℝ) 1
  isTopologicalManifold := isTopologicalManifold_product g
  compactSpace := inferInstance
  connectedSpace := inferInstance
  orientation := (exists_product_orientation g).choose
  param := productParam g
  isEmbedding_param := isEmbedding_productParam g
  range_param := range_productParam g
  preservesBoundaryOrientation := (exists_product_orientation g).choose_spec

end FiniteTypeFoundations

end
