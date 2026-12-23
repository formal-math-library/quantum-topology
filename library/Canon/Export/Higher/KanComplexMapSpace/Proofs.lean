import Canon.Export.Higher.KanComplexMapSpace.Statements
import Canon.Bridge.Proofs.Export.Higher.MappingSpace
import Canon.Bridge.Proofs.Export.Higher.ReedyFibrant
import Canon.Lemmas.HigherCat.DiscreteWeightedLimit

/-!
# Maps from discrete simplicial spaces: proof
-/

universe u

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace Export

/-- The mapping space from a discrete simplicial space into a Reedy fibrant one is a Kan complex.

Route: the older `Canon.SimplicialSpace.IsDiscretelyFibrant.kanComplex_mapSpace`, by which
restriction to the empty simplicial set is a fibration onto a point. Reedy fibrancy is carried
over by `Export.ReedyFibrant.isDiscretelyFibrant`, after
`SSet.DiscreteBisimplicial.weightedLimFlipObjMap_stdSimplex_iff` reads the maps of weighted
limits as matching maps; the enriched hom is the older mapping space by
`Export.MappingSpace.mapSpaceIso`. -/
theorem kanComplex_mapSpace_proved (X : SimplicialObject SSet.{u}) (hX : IsReedyFibrant X)
    (K : SSet.{u}) :
    SSet.KanComplex
      (Enriched.FunctorCategory.enrichedHom SSet.{u} (K ⋙ SimplicialObject.const (Type u)) X) := by
  have hd := ReedyFibrant.isDiscretelyFibrant X fun a ↦ by
    obtain ⟨h, _, hc⟩ := hX _ (SSet.modelCategoryQuillen.boundary_ι_mem_I.{0} a)
    refine ⟨h, SSet.DiscreteBisimplicial.stdSimplexRestriction X (SSet.boundary.{0} a).ι,
      fun j σ ↦ Functor.isLimitWeightedLimCone_fac _ _ _ _ σ, ?_⟩
    exact (SSet.modelCategoryQuillen.fibration_iff _).2
      ((SSet.DiscreteBisimplicial.weightedLimFlipObjMap_stdSimplex_iff X _ _).1 hc)
  have := hd.kanComplex_mapSpace K
  let e := MappingSpace.mapSpaceIso
    (K ⋙ SimplicialObject.const (Type u) : SimplicialObject SSet.{u}) X
  exact isFibrant_of_fibration e.hom

end Export
