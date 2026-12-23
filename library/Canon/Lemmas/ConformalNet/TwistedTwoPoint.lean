/-
The two-point net with exchanged maps.
-/
import Canon.Lemmas.ConformalNet.TensorUnit
import Canon.Lemmas.ConformalNet.TwoPoint

/-!
# Twists of the two-point net

The exchange of two points gives a second identification of the two-point net with its tensor
product with the trivial net, on either side.

## Main definitions

* `ConformalNet.TwistedTwoPoint.twistedUnit`, `ConformalNet.TwistedTwoPoint.twistedUnitLeft`: these
  identifications.
-/

open VonNeumannAlgebra ConformalNet.TensorUnit

noncomputable section

namespace ConformalNet.TwistedTwoPoint

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar nontrivial_scalarAlgebra

/-- The exchange followed by `x ↦ x ⊗ 1`. -/
def twistedHom :
    NormalStarAlgHom Plane.diag (spatialTensor Plane.diag scalarAlgebra.alg) :=
  (leftFactorHom Plane.diag scalarAlgebra.alg).comp exchange

/-- Its values. -/
theorem twistedHom_apply (x : Plane.diag.toStarSubalgebra) :
    twistedHom.toStarAlgHom x = leftFactor scalarAlgebra.alg (Plane.diagPower true x) := rfl

/-- It is bijective. -/
theorem bijective_twistedHom : Function.Bijective twistedHom.toStarAlgHom :=
  Function.Bijective.comp (f := exchange.toStarAlgHom)
    (g := (leftFactorHom Plane.diag scalarAlgebra.alg).toStarAlgHom)
    ⟨injective_leftFactorHom, surjective_leftFactorHom isScalar_scalarAlgebra⟩
    (Function.Involutive.bijective exchange_exchange)

/-- The two-point net tensored with the trivial net through the exchange. -/
def twistedUnit :
    Net.TensorProduct twoPointNet Net.trivial twoPointNet where
  iso _ := twistedHom
  bijective _ := bijective_twistedHom
  map_left _ _ _ h := h
  map_right _ _ _ h := h

/-- The trivial net tensored with the two-point net through the exchange. -/
def twistedUnitLeft :
    Net.TensorProduct Net.trivial twoPointNet twoPointNet where
  iso _ := (rightFactorHom scalarAlgebra.alg Plane.diag).comp exchange
  bijective _ := Function.Bijective.comp (f := exchange.toStarAlgHom)
    (g := (rightFactorHom scalarAlgebra.alg Plane.diag).toStarAlgHom)
    ⟨injective_rightFactorHom, surjective_rightFactorHom isScalar_scalarAlgebra⟩
    (Function.Involutive.bijective exchange_exchange)
  map_left _ _ _ h := h
  map_right _ _ _ h := h

end ConformalNet.TwistedTwoPoint

end
