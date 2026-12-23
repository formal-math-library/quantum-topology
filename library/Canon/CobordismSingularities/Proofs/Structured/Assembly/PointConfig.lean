import Canon.CobordismSingularities.Proofs.Assembly.FromSmoothing
import Canon.CobordismSingularities.Proofs.Excision.Comparison.ConfigSmoothing
import Canon.CobordismSingularities.Structured.Proofs.Collar.EncodeRotation
import Canon.CobordismSingularities.Structured.Proofs.Collar.PointRotation
import Canon.CobordismSingularities.Structured.Proofs.Collar.RotationStable

/-!
# The bordisms of the point datum as configurations, equivariantly

The bordisms of the datum of the point and those of the datum below it are encoded as
configurations and as configurations without top stratum, by maps that every target sees as
equivalences, that commute with the inclusions, and that commute with the rotations.

## Main definitions

* `CobordismSingularities.Structured.pointConfig hc`, `pointBelowConfig hc`: the encodings.

## Main results

* `CobordismSingularities.Structured.isEquivFor_pointConfig`, `isEquivFor_pointBelowConfig`
* `CobordismSingularities.Structured.isModHom_pointConfig`, `isModHom_pointBelowConfig`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismLow CobordismLow.Local
open CobordismProgram.Retract (IsEquivFor)
open CobordismSingularities.Collar (pointDatum pointShape shapeModObj configModObj lowerModObj
  isRotationStable_pointShape)
open CobordismSingularities.Excision (configSub lowerSub encodeConfig belowToConfig)

noncomputable section

namespace CobordismSingularities.Structured

variable {n c : ℕ} (hc : c + 1 ≤ n)

/-- The bordisms of the point datum as configurations. -/
def pointConfig : Functor.uncurry.obj (pointDatum n c hc).bord ⟶
    (configSub (pointShape n c)).toDiagram :=
  encodeConfig (pointShape n c) hc (pointDatum n c hc).isLink

/-- The bordisms of the datum below the point as configurations without top stratum. -/
def pointBelowConfig : Functor.uncurry.obj (pointDatum n c hc).below.bord ⟶
    (lowerSub (pointShape n c)).toDiagram :=
  belowToConfig (Excision.encodePresentation hc (pointDatum n c hc).isLink)
    fun z => forall_hasLabelsIn_iff_topEmpty
      (Excision.keepsLabels_encodePresentation (X := pointDatum n c hc) hc
        (pointDatum n c hc).isLink) z

/-- The encodings commute with the inclusions. -/
theorem inclusion_pointConfig :
    Functor.uncurry.map (pointDatum n c hc).inclusion ≫ pointConfig hc =
      pointBelowConfig hc ≫ Sub.homOfLE (Excision.lowerSub_le_configSub (pointShape n c)) :=
  rfl

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- Every target sees the bordisms of the point datum as configurations. -/
theorem isEquivFor_pointConfig (hC : IsTarget C) : IsEquivFor C (pointConfig hc) :=
  (Excision.encodePresentation hc (pointDatum n c hc).isLink).isEquivFor hC
    (fun m K => Excision.hasConfigSmoothing hc (pointDatum n c hc).isLink m K)
    Excision.isConfigPartOf_configSub

/-- Every target sees the datum below the point as configurations without top stratum. -/
theorem isEquivFor_pointBelowConfig (hC : IsTarget C) : IsEquivFor C (pointBelowConfig hc) :=
  Excision.isEquivFor_belowToConfig _ (fun z => forall_hasLabelsIn_iff_topEmpty
      (Excision.keepsLabels_encodePresentation (X := pointDatum n c hc) hc
        (pointDatum n c hc).isLink) z) hC
    (fun m K => Excision.hasConfigSmoothing hc (pointDatum n c hc).isLink m K)

/-- **Encoding the point datum commutes with rotations.** -/
theorem isModHom_pointConfig (U : Local.Index n) :
    letI : ModObj (extComplex (Matrix.orthogonalGroup (Fin (n - (c + 1))) ℝ))
        ((Functor.uncurry.obj (pointDatum n c hc).bord).obj U) :=
      shapeModObj (Collar.isRotationStableGraphs_pointShape hc) U
    letI := configModObj (isRotationStable_pointShape hc) U
    IsModHom (extComplex (Matrix.orthogonalGroup (Fin (n - (c + 1))) ℝ))
      ((pointConfig hc).app U) :=
  Collar.encodeConfigIsModHom (Collar.isRotationStableGraphs_pointShape hc) hc
    (isRotationStable_pointShape hc) (pointDatum n c hc).isLink U

/-- **Encoding the datum below the point commutes with rotations.** -/
theorem isModHom_pointBelowConfig (U : Local.Index n) :
    letI : ModObj (extComplex (Matrix.orthogonalGroup (Fin (n - (c + 1))) ℝ))
        ((Functor.uncurry.obj (pointDatum n c hc).below.bord).obj U) :=
      shapeModObj (Collar.isRotationStableGraphs_pointBelow hc) U
    letI := lowerModObj (isRotationStable_pointShape hc) U
    IsModHom (extComplex (Matrix.orthogonalGroup (Fin (n - (c + 1))) ℝ))
      ((pointBelowConfig hc).app U) := by
  let _ : ModObj (extComplex (Matrix.orthogonalGroup (Fin (n - (c + 1))) ℝ))
      ((Functor.uncurry.obj (pointDatum n c hc).below.bord).obj U) :=
    shapeModObj (Collar.isRotationStableGraphs_pointBelow hc) U
  let _ : ModObj (extComplex (Matrix.orthogonalGroup (Fin (n - (c + 1))) ℝ))
      ((Functor.uncurry.obj (pointDatum n c hc).bord).obj U) :=
    shapeModObj (Collar.isRotationStableGraphs_pointShape hc) U
  let _ := lowerModObj (isRotationStable_pointShape hc) U
  let _ := configModObj (isRotationStable_pointShape hc) U
  refine (isModHom_iff_smulApp _ _ _ _).2 fun L g p => Subtype.ext ?_
  refine (congrArg (fun q => (((pointConfig hc).app U).app L q).1)
    (Collar.toLonger_rotateShapeTuple hc g p)).trans ?_
  exact congrArg Subtype.val ((isModHom_iff_smulApp _ _ _ _).1 (isModHom_pointConfig hc U) L g
    (((Functor.uncurry.map (pointDatum n c hc).inclusion).app U).app L p))

end CobordismSingularities.Structured
