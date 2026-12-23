import Canon.AlgebraicGeometry.Spectral.AbelianVariety.Biextension
import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject

namespace HT.Witnesses.AlgebraicGeometry.Spectral.AbelianVariety.Biextension

open CategoryTheory

/-- The simplicial category of Kan complexes (a full subcategory of `SSet`), whose homotopy
coherent nerve is the ∞-category `S` of spaces. -/
abbrev kanSimplicialCategory :
    SimplicialCategory (ObjectProperty.FullSubcategory fun X : SSet.{0} => X.KanComplex) :=
  inferInstance

end HT.Witnesses.AlgebraicGeometry.Spectral.AbelianVariety.Biextension
