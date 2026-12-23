import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.ModelDual
import Canon.CobordismLow.Powers.Proofs.Completeness

/-!
# Completeness of the cobar construction

The cobar construction on a symmetric monoidal complete Segal space is one.

## Main results

* `CobordismLow.DimensionOne.isSymmetricMonoidalComplete_model`
-/

open CategoryTheory HigherCat

namespace CobordismLow.DimensionOne

open Local

/-- The cobar construction on a symmetric monoidal complete Segal space is one. -/
theorem isSymmetricMonoidalComplete_model {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    (hC : IsSymmetricMonoidalComplete C) : IsSymmetricMonoidalComplete (levelsOf (model C)) :=
  isSymmetricMonoidalComplete_curry_model hC

end CobordismLow.DimensionOne
