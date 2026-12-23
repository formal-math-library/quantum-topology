import Canon.Export.Higher.ReedyFibrant
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.CategoryTheory.Enriched.FunctorCategory

/-!
# Maps from discrete simplicial spaces
-/

universe u

open CategoryTheory

namespace Export

/-- The simplicial mapping space into a Reedy fibrant simplicial space from a simplicial set,
seen as a simplicial space with discrete levels, is a Kan complex.

Catalogue: qt-thm-w-export-kancomplex-mapspace -/
theorem kanComplex_mapSpace (X : SimplicialObject SSet.{u}) (hX : IsReedyFibrant X)
    (K : SSet.{u}) :
    SSet.KanComplex
      (Enriched.FunctorCategory.enrichedHom SSet.{u} (K ⋙ SimplicialObject.const (Type u)) X) :=
  sorry

end Export
