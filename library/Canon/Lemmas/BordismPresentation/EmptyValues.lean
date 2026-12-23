/-
The empty values of the unit.
-/
import Canon.Bordism.BordismBicat
import Canon.CategoryTheory.Bicategory.Monoidal.ModularPresentation

/-!
# Values without points

The unit object of the bordism bicategory is the empty manifold, and so is the value of the empty
word under a model of the anomaly-free modular presentation.
-/

open CategoryTheory Bicategory BordismB

noncomputable section

namespace BordismPresentation

/-- The unit object of the bordism bicategory has no points. -/
instance : IsEmpty (BordismBicat 1).monoidal.tensorUnit.unit.as.carrier :=
  inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 1).carrier)

/-- The value of the empty word under a model has no points. -/
instance (φ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1)) :
    IsEmpty ((BordismBicat 1).evalWord φ.obj
      (FreeMonoidalCategory.unit : FreeMonoidalCategory PUnit.{1})).as.carrier :=
  inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 1).carrier)

end BordismPresentation
