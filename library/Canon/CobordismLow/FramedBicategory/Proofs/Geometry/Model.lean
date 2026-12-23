import Canon.Bridge.Proofs.SymmetricMonoidal.Structure
import Canon.CobordismLow.Framed.SymmetricMonoidal
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.RigidData
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ModelCusps
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Objects

/-!
# The model of the presentation in framed bordisms

The two points, the elbows, their cusps and the two adjunctions of the evaluation are fully dual
data in the framed bordism bicategory, so they are a model of the presentation of a fully dual
pair.

## Main definitions

* `CobordismLow.FramedModel.data`: the fully dual data.
* `CobordismLow.FramedModel.model`: the model.

## Main results

* `CobordismLow.FramedModel.evalObj_model`: the object named by a word is its points.
-/

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
open Canon.Bord2.Oriented (Point)

noncomputable section

namespace CobordismLow

/-- The framed bordism bicategory in the unbundled form. -/
instance : SymmetricMonoidalBicategory FramedPoints :=
  Canon.Bridge.symMon framedBord

namespace FramedModel

/-- The fully dual data of the two points and the elbows. -/
abbrev data : FullyDualData FramedPoints :=
  FullyDualData.ofRigid (plus := FramedPoints.positive) (minus := FramedPoints.negative) evArrow
    coevArrow (coevFoldArrow (-1)) (coevFoldArrow 1) (fun x h ↦ @eq_id_coev x h) zigzagPlusIso
    zigzagMinusIso adjRight adjLeft

/-- The model of the presentation of a fully dual pair in framed bordisms. -/
abbrev model : FreeFramed.presentation.Model FramedPoints :=
  data.toModel

/-- The model sends the generating points to the standard points. -/
theorem obj_model : ∀ p : Point, model.toInterpretation.obj p = FramedPoints.standardPoint p
  | .plus => rfl
  | .minus => rfl

/-- The object named by a word is the union of its standard points. -/
theorem evalObj_model : ∀ w : SymmetricMonoidalComputad.Word Point,
    model.evalObj w = FramedPoints.wordPoints w
  | .unit => rfl
  | .of .plus => rfl
  | .of .minus => rfl
  | .tensor a b => congrArg₂ FramedPoints.disjUnion (evalObj_model a) (evalObj_model b)

end FramedModel

end CobordismLow
