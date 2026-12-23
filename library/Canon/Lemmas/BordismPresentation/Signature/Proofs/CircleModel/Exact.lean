/-
Exact shifts in the model of the data of the circle.
-/
import Canon.Lemmas.BordismPresentation.Model.Proofs.Assembly
import Canon.Lemmas.BordismPresentation.Presentation.ModularModel
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.AnomalyCylinder
import Canon.Lemmas.BordismPresentation.Signature.Proofs.CircleModel.Classes
import Canon.Lemmas.BordismPresentation.Signature.Proofs.ShiftExact.Anomaly
import Canon.Lemmas.BordismPresentation.Signature.Proofs.WeightsDetermine
import Canon.Lemmas.BordismPresentation.Signature.Shift.Common
import Canon.Lemmas.BordismPresentation.Signature.ShiftExact.CylinderShift

/-!
# Exact shifts in the model of the data of the circle

The anomaly on the cylinder keeps the class of the cylinder in data forwarded to an input of the
circle.  If its signature is a unit, the shifts by the anomaly are exact, whatever the model
compared with.

## Main results

* `BordismPresentation.Signature.ForwardsData.bordismClass_anomalyCylinder`: the class.
* `BordismPresentation.Signature.ForwardsData.isShiftExact`: exactness.
* `BordismPresentation.Signature.ForwardsData.tameClass_muLoop`: `μ†` followed by `μ` is tame.
-/

open CategoryTheory Bicategory Bordism BordismB BordismB.CSig BordismPresentation.Model
open RibbonGen₁ RibbonGen₂ ParagraphCalculus
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

universe w v u₁

namespace BordismPresentation.Signature.ForwardsData

variable {B : ComponentwiseSignatureBordismBicategory} {D : ModularObjectData B.toSymMonBicat}
  {I : BuildInput} {hx : (B.obj D.obj).manifold = circleObj}
  {em : B.cells.bord (B.cells.obj_tensor_eq hx hx) hx D.mul ≅ I.data.mul}
  {ec : B.cells.bord hx (B.cells.obj_tensor_eq hx hx) D.comul ≅ I.data.comul}
  {eu : B.cells.bord B.cells.obj_unit_eq hx D.unit ≅ I.data.unit}
  {ee : B.cells.bord hx B.cells.obj_unit_eq D.counit ≅ I.data.counit}
  (h : ForwardsData B.cells D I hx em ec eu ee) (hI : I.IsCircleInput) (hD : D.IsModular)

include h hI

/-- The anomaly on the cylinder has the class of the cylinder. -/
theorem bordismClass_anomalyCylinder :
    (B.hom₂ (dataValue D anomalyCylinder.{0})).bordismClass =
      (B.hom₂ (dataValue D (Paragraph.idCell (one A)))).bordismClass := by
  refine h.bordismClass_eq ((dataValue_bubble I.data _ _).trans ?_)
  have he : dataValue I.data (Paragraph.idCell (one A.{0})) = 𝟙 (𝟙 I.data.obj) :=
    evalParagraph_idCell _ _ _ _ _ _ _
  exact he.symm ▸ (congrArg (I.data.bubble I.data.twist.hom) he).trans
    (bubble_twist_eq_id I.data hI.isAnomalyFree_data)

/-- `μ†` followed by `μ` has a tame class. -/
theorem tameClass_muLoop :
    TameClass (modularModelOfData D hD) ((modularModelOfData D hD).paragraph muLoop.{0}) := by
  have hc : IsConnectedClass (dataValue I.data muLoop.{0}) := by
    obtain ⟨hd, -⟩ := isConnectedClass_dataHom₂ hI RibbonGen₂.muDagger.{0}
    obtain ⟨hm, -⟩ := isConnectedClass_dataHom₂ hI RibbonGen₂.mu.{0}
    have := connectedSpace_dataHom hI RibbonGen₁.cap.{0}
    obtain ⟨z⟩ := this.toNonempty
    refine IsConnectedClass.vcomp_right
      (U := MonoidalCells.surface ((BordismBicat 1).evalSentence
        (fun _ => circleObj) (fun e => dataHom I.data e) (one A)))
      (T := MonoidalCells.surface (I.data.counit ≫ I.data.unit)) hd fun W hW w => ?_
    have : ConnectedSpace W.carrier := hm.connectedSpace hW
    exact ⟨glueL _ _ z, PreconnectedSpace.connectedComponent_eq_univ w ▸ Set.mem_univ _⟩
  obtain ⟨X, hX, hc⟩ := h.isConnectedClass hc
  exact ⟨X, hX, IsTame.of_preconnectedSpace X⟩

/-- **The shifts by the anomaly are exact** in the model of the data of the circle, if the
signature of the anomaly on the cylinder is a unit. -/
theorem isShiftExact {N : SymMonBicat.{w, v, u₁}} (φ : braidedPresentation.{0}.Model N)
    {x : TwoHom (B.hom (𝟙 D.obj)) (B.hom (𝟙 D.obj))}
    (hx₀ : TwoClass.mk x = B.hom₂ (dataValue D anomalyCylinder.{0})) {n : ℤ} (hn : IsUnit n)
    (hsig : Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens ⊤) n) :
    IsShiftExact (comparison (modularModelOfData D hD) φ)
      (anomalyLoops (commonModel (modularModelOfData D hD) φ))
      (SameClass (modularModelOfData D hD)) (TameClass (modularModelOfData D hD)) := by
  set ψ := modularModelOfData D hD
  let ho : ∀ y, (B.obj (ψ.obj y)).manifold = I.data.obj := fun _ => hx
  have hconn : ConnectedSpace (B.obj (ψ.obj ⟨⟩)).manifold.carrier := connectedSpace_manifold ho ⟨⟩
  obtain ⟨p⟩ := hconn.toNonempty
  have hcl : (B.hom₂ (ψ.paragraph anomalyCylinder)).bordismClass =
      (B.hom₂ (𝟙 (𝟙 (ψ.obj ⟨⟩)))).bordismClass :=
    (h.bordismClass_anomalyCylinder hI).trans
      (congrArg (fun γ => (B.hom₂ γ).bordismClass) (evalParagraph_idCell _ _ _ _ _ _ _))
  have : PreconnectedSpace (B.obj (ψ.word A)).manifold.carrier := hconn.toPreconnectedSpace
  exact isShiftExact_anomalyLoops weightsDetermine (isParagraphFull_commonModel ψ φ)
    (comparison ψ φ) hI ho (fun e => genCmp hx em ec eu ee e) h.forwards_dataHom₂ hn
    (isSeamShift_inPoint_of_isSignature hcl hx₀ hsig p)

end BordismPresentation.Signature.ForwardsData

end
