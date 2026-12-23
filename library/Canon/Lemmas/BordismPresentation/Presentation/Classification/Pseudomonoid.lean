/-
The pseudomonoid of a model of a refinement of the modular presentation.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularModel
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# The pseudomonoid of a model

* `Classification.pseudomonoidOfRefined`: the circle with the multiplication, the unit, the
  associator and the unitors of a model of a refinement of the modular presentation.
* `Classification.pseudomonoidOfModel`: that of a model of the anomaly-free modular
  presentation.
-/

universe w v u₁ u

open CategoryTheory Bicategory

namespace BordismPresentation.Classification

variable {N : SymMonBicat.{w, v, u₁}}

/-- The pseudomonoid of a model of a refinement of the modular presentation. -/
@[reducible]
def pseudomonoidOfRefined {S : ParagraphRelation.{u}} (hS : RefinesModular S)
    (φ : (refinedPresentation S).Model N) : Pseudomonoid N.monoidal where
  carrier := (refinedData hS φ).obj
  mul := (refinedData hS φ).mul
  one := (refinedData hS φ).unit
  assoc := (refinedData hS φ).assoc
  leftUnit := (refinedData hS φ).leftUnit
  rightUnit := (refinedData hS φ).rightUnit
  pentagon := pentagonLaw_of_isRibbon (isModular_braidedData _).1
  triangle := triangleLaw_of_isRibbon (isModular_braidedData _).1

/-- The pseudomonoid of a model of the anomaly-free modular presentation. -/
abbrev pseudomonoidOfModel (φ : anomalyFreeModularPresentation.{u}.Model N) :
    Pseudomonoid N.monoidal :=
  pseudomonoidOfRefined refinesModular_anomalyFree φ

end BordismPresentation.Classification
