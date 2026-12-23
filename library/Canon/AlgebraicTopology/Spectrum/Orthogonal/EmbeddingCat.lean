import Canon.AlgebraicTopology.Spectrum.Orthogonal.CoordinateFree

/-!
# The category `O`

The based topological category whose objects are Euclidean spaces of any finite dimension and
whose morphism spaces are the Thom spaces `O(V, W)`.

## Main definitions

* `OrthogonalEmbeddingCat`: the objects.
* `OrthogonalEmbeddingCat.category`: composition and identities.
* `OrthogonalEmbeddingCat.homTopologicalSpace`: the topology of the morphism spaces.
-/

open CategoryTheory
open scoped OnePoint

universe u

noncomputable section

/-- An object of the based topological category `O` (Mandell–May's `J`): a finite-dimensional
real inner product space. The morphisms, composition and identities are
`OrthogonalEmbeddingCat.category`; the topology of the morphism spaces is
`OrthogonalEmbeddingCat.homTopologicalSpace`.

See more: schwede-global-homotopy-theory p.247 -/
structure OrthogonalEmbeddingCat : Type (u + 1) where
  /-- The inner product space underlying the object. -/
  as : LinearIsometryEquivCat.{u}

namespace OrthogonalEmbeddingCat

/-- The category `O`: a morphism `V → W` is a point of the Thom space `O(V, W)`, composed by
`(φ, v) ≫ (ψ, w) = (ψφ, ψv + w)` with `∞` absorbing; the identity is `(Id, 0)`.

See more: schwede-global-homotopy-theory p.247 -/
instance category : Category OrthogonalEmbeddingCat.{u} where
  Hom V W := OrthogonalEmbeddingSpace V.as.carrier W.as.carrier
  id V := OrthogonalEmbeddingSpace.id V.as.carrier
  comp := OrthogonalEmbeddingSpace.comp
  id_comp f := by
    induction f using OnePoint.rec
    · rfl
    · refine congrArg OnePoint.some (Subtype.ext (Prod.ext ?_ ?_))
      exacts [ContinuousLinearMap.comp_id _, (congrArg (· + _) (map_zero _)).trans (zero_add _)]
  comp_id f := by
    induction f using OnePoint.rec
    · rfl
    · refine congrArg OnePoint.some (Subtype.ext (Prod.ext ?_ ?_))
      exacts [ContinuousLinearMap.id_comp _, add_zero _]
  assoc f g h := by
    induction f using OnePoint.rec <;> induction g using OnePoint.rec <;>
      induction h using OnePoint.rec
    case coe.coe.coe p q r =>
      refine congrArg OnePoint.some (Subtype.ext (Prod.ext rfl ?_))
      exact (congrArg (· + _) (map_add _ _ _)).trans (add_assoc _ _ _)
    all_goals rfl

/-- The morphism spaces of `O`: the topology of the Thom space `O(V, W)`, based at `∞`.

See more: schwede-global-homotopy-theory p.247 -/
instance homTopologicalSpace (V W : OrthogonalEmbeddingCat.{u}) : TopologicalSpace (V ⟶ W) :=
  inferInstanceAs (TopologicalSpace (OrthogonalEmbeddingSpace V.as.carrier W.as.carrier))

end OrthogonalEmbeddingCat

end
