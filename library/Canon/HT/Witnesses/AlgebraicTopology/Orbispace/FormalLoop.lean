import Canon.AlgebraicTopology.Orbispace.FormalLoop

open CategoryTheory Simplicial

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Orbispace.FormalLoop

/-- The simplicial category of Kan complexes, whose coherent nerve is `S`. -/
abbrev Kan : Type 1 := ObjectProperty.FullSubcategory fun Y : SSet.{0} => SSet.KanComplex Y

/-- The map `N(C) ⟶ N(D)` of coherent nerves induced by a simplicial functor `F`:
postcomposition of the `n`-simplices `C[Δⁿ] ⟶ C` with `F`. -/
def nerveMap {C D : Type 1} [Category.{0} C] [SimplicialCategory C] [Category.{0} D]
    [SimplicialCategory D] (F : EnrichedFunctor SSet.{0} C D) :
    SimplicialNerve C ⟶ SimplicialNerve D where
  app _ := ↾fun σ => σ.comp SSet F
  naturality _ _ _ := rfl

/-- The identity simplicial functor of `Kan` induces the identity of `S = N(Kan)`. -/
theorem nerveMap_id : nerveMap (EnrichedFunctor.id SSet.{0} Kan) = 𝟙 SSet.kanComplexNerve.{0} :=
  rfl

end HT.Witnesses.AlgebraicTopology.Orbispace.FormalLoop
