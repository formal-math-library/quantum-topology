/-
Composition maps between mapping spaces of diagrams of simplicial sets.
-/
import Canon.AlgebraicTopology.SimplicialSet.Smooth

/-!
# Postcomposition of mapping spaces

A natural transformation `g : Y ⟶ Y'` of diagrams of simplicial sets acts on the simplicial
mapping spaces out of any diagram by composition, covariantly; the contravariant counterpart is
`CategoryTheory.SimplicialPresheaf.mappingSpacePrecomp`.

## Main definitions

* `Export.mappingSpacePostcomp W g`: the map `Map(W, Y) ⟶ Map(W, Y')` of composition with `g`.
-/

universe u

open CategoryTheory MonoidalCategory

noncomputable section

namespace Export

/-- The **postcomposition map** `Map(W, Y) ⟶ Map(W, Y')` of simplicial mapping spaces along a
natural transformation `g : Y ⟶ Y'`: Mathlib's whiskering `eHomWhiskerLeft` in the category of
diagrams enriched over simplicial sets, which composes a simplex `W × Δ[n] ⟶ Y` with `g`.

See more: standard textbooks -/
def mappingSpacePostcomp {J : Type u} [SmallCategory J] (W : J ⥤ SSet.{u})
    {Y Y' : J ⥤ SSet.{u}} (g : Y ⟶ Y') :
    SimplicialPresheaf.mappingSpace W Y ⟶ SimplicialPresheaf.mappingSpace W Y' :=
  let _ := Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{u} SSet.{u} J
  eHomWhiskerLeft SSet.{u} W g

end Export

end
