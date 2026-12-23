/-
The exchange of the two lines of the constant defect `ℂ²`.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TwoPointFusion
import Canon.FieldTheoryResults.ConformalNets.Basic

/-!
# The exchange of the two lines of the constant defect `ℂ²`

## Main definitions

* `FieldTheoryResults.ConformalNets.LineFusion.exchangeOver`: the exchange as an automorphism of the defect.
-/

noncomputable section

namespace FieldTheoryResults.ConformalNets.LineFusion

open VonNeumannAlgebra ConformalNet

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

theorem diagPower_unitHom (x : scalarAlgebra.Elements) :
    Plane.diagPower true (unitHom x) = unitHom x := by
  show Plane.diagPower true (Exchange.value x • 1) = Exchange.value x • 1
  rw [map_smul, Plane.diagPower_one]

/-- The exchange of the two entries as an automorphism of the constant defect `ℂ²`. -/
def exchangeOver :
    DefectIsoOver (NetIso.id Net.trivial) (NetIso.id Net.trivial) LineTensor.twoPoint
      LineTensor.twoPoint where
  hom _ :=
    { toStarAlgHom :=
        { toFun := Plane.diagPower true
          map_one' := Plane.diagPower_one _
          map_mul' := Plane.diagPower_mul _
          map_zero' := map_zero _
          map_add' := map_add _
          commutes' := fun c => Subtype.ext (AlgHomClass.commutes (Plane.power true) c)
          map_star' := Plane.diagPower_star _ }
      isNormal := Plane.isNormalMap_diagPower _ }
  bijective _ := ⟨Plane.diagPower_injective _, fun y =>
    ⟨Plane.diagPower true y, Plane.diagPower_diagPower _ _ y⟩⟩
  natural _ _ := rfl
  natural_white _ := diagPower_unitHom
  natural_black _ := diagPower_unitHom

end FieldTheoryResults.ConformalNets.LineFusion

end
