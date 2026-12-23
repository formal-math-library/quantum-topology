import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.CurveAction
import Canon.Lemmas.FusionFieldTheory.FixedPoints.FixedVertexFibre
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Group

/-!
# The fibre over a theory of constant colour

Over a theory of coloured curves that forgets the colours the theories of the plane form a
homotopy fibre with an action of the rotations.

* `FusionFieldTheory.TwoDim.constantFibre`: the fibre.
* `FusionFieldTheory.TwoDim.constantFibreModObj`: the action.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Canon.Bordism
open CobordismGeneral.Assembly (framesPoint)

noncomputable section

namespace FusionFieldTheory.TwoDim

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The homotopy fibre of restriction to coloured curves over the theory `z` of constant
colour. -/
abbrev constantFibre (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)
    (z : (coherentNat (CobordismLow.Slices.forgetLast ⋙ Functor.uncurry.obj (PBordFrGamma 1 1))
      (Functor.uncurry.obj C)) _⦋0⦌) : SSet.{0} :=
  hoPullback (restrictCurves C)
    (SSet.const ((constantColour C).app (op ⦋0⦌) z) :
      Δ[0] ⟶ coherentNat curveSource (Functor.uncurry.obj C))

/-- The rotations act on the fibre over a theory of constant colour. -/
@[reducible]
def constantFibreModObj (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)
    (z : (coherentNat (CobordismLow.Slices.forgetLast ⋙ Functor.uncurry.obj (PBordFrGamma 1 1))
      (Functor.uncurry.obj C)) _⦋0⦌) : ModObj planeRotations (constantFibre C z) :=
  letI := planeTheoryModObj C
  letI := curveTheoryModObj C
  haveI := isModHom_restrictCurves C
  fixedVertexFibreModObj (restrictCurves C) _ (smulApp_constantColour_vertex C z)

end FusionFieldTheory.TwoDim
