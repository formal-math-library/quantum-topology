/-
The second hexagon law for models of the anomaly-free modular presentation.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModelOfData
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# The second hexagon of models

The balanced relations of the anomaly-free modular presentation `O` hold both hexagons on the
braiding.  The comparison with bordisms uses the second alone.

* `BordismPresentation.hexagonLaw'_dataOfModel`: the data of a model satisfy the second hexagon
  law.
-/

universe w v u₁ u

open CategoryTheory Bicategory

namespace BordismPresentation

variable {N : SymMonBicat.{w, v, u₁}}

/-- The data of every model of the anomaly-free modular presentation satisfy the second hexagon
law. -/
theorem hexagonLaw'_dataOfModel (φ : anomalyFreeModularPresentation.{u}.Model N) :
    BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators (dataOfModel φ).mul
      (dataOfModel φ).assoc (dataOfModel φ).braid :=
  hexagonLaw'_of_isRibbon (isAnomalyFree_dataOfModel φ).1.1

end BordismPresentation
