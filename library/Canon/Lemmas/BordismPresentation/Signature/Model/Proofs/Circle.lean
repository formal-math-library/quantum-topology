/-
The circle pseudomonoid of a componentwise-signature bordism bicategory.
-/
import Canon.Lemmas.BordismPresentation.Model.Pentagon
import Canon.Lemmas.BordismPresentation.Model.SecondHexagonInput
import Canon.Lemmas.BordismPresentation.Model.Triangle
import Canon.Lemmas.BordismPresentation.Signature.Forget.Paragraph
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.CellClosed
import Canon.Lemmas.FurtherNotions.CirclePseudomonoid.BordismCells

/-!
# The circle pseudomonoid exists

The paragraphs of the laws of a balanced pseudomonoid, valued in the data of the circle, have
weight zero and are forwarded to those of an input of the circle, where the laws hold.  Weight
zero and the class of bordisms determine a 2-cell, so the laws hold in the componentwise-signature
bordism bicategory.

## Main results

* `BordismPresentation.Signature.ForwardsData.bordismClass_eq`: paragraphs with equal oriented
  values have equal classes.
* `BordismPresentation.Signature.exists_isCirclePseudomonoid_of_isCellClosed`: where weights
  determine and the cells of weight zero are closed, the circle pseudomonoid exists.
* `BordismPresentation.Signature.exists_isCirclePseudomonoid`: the same where the structure cells
  are good.
-/

open CategoryTheory Bicategory Bordism BordismB BordismB.CSig
open Bordism.ComponentwiseSignatureBordismBicategory.IsCirclePseudomonoid
open BordismPresentation.Model RibbonGen₁ RibbonGen₂

noncomputable section

namespace BordismPresentation.Signature

variable {B : ComponentwiseSignatureBordismBicategory}

namespace ForwardsData

variable {D : ModularObjectData B.toSymMonBicat} {I : BuildInput}
  {hx : (B.obj D.obj).manifold = circleObj}
  {em : B.cells.bord (B.cells.obj_tensor_eq hx hx) hx D.mul ≅ I.data.mul}
  {ec : B.cells.bord hx (B.cells.obj_tensor_eq hx hx) D.comul ≅ I.data.comul}
  {eu : B.cells.bord B.cells.obj_unit_eq hx D.unit ≅ I.data.unit}
  {ee : B.cells.bord hx B.cells.obj_unit_eq D.counit ≅ I.data.counit}

variable (hx em ec eu ee) in
/-- The comparisons of the generating 1-morphisms. -/
def genCmp : ∀ {a b : FreeMonoidalCategory PUnit.{1}} (x : RibbonGen₁.{0} a b),
    B.cells.bord (B.cells.obj_evalWord (o := fun _ => D.obj) (o' := fun _ => I.data.obj)
        (fun _ => hx) a) (B.cells.obj_evalWord (fun _ => hx) b) (dataHom D x) ≅
      dataHom I.data x
  | _, _, .pants => em
  | _, _, .copants => ec
  | _, _, .cup => eu
  | _, _, .cap => ee

/-- The generating 2-morphisms are forwarded. -/
theorem forwards_dataHom₂ (h : ForwardsData B.cells D I hx em ec eu ee) :
    ∀ {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence RibbonGen₁.{0} a b}
      (x : RibbonGen₂ f g),
      B.cells.Forwards (B.cells.obj_evalWord (fun _ => hx) a)
        (B.cells.obj_evalWord (fun _ => hx) b)
        (B.cells.sentenceCmp (fun _ => hx) (fun e => genCmp hx em ec eu ee e) f)
        (B.cells.sentenceCmp (fun _ => hx) (fun e => genCmp hx em ec eu ee e) g)
        (dataHom₂ D x) (dataHom₂ I.data x)
  | _, _, _, _, .alpha => h.assoc
  | _, _, _, _, .alphaInv => h.assoc.inv
  | _, _, _, _, .lam => h.leftUnit
  | _, _, _, _, .lamInv => h.leftUnit.inv
  | _, _, _, _, .rho => h.rightUnit
  | _, _, _, _, .rhoInv => h.rightUnit.inv
  | _, _, _, _, .beta => h.braid
  | _, _, _, _, .betaInv => h.braid.inv
  | _, _, _, _, .theta => h.twist
  | _, _, _, _, .thetaInv => h.twist.inv
  | _, _, _, _, .eta => h.eta
  | _, _, _, _, .epsilon => h.epsilon
  | _, _, _, _, .etaDagger => h.etaDagger
  | _, _, _, _, .epsilonDagger => h.epsilonDagger
  | _, _, _, _, .nu => h.nu
  | _, _, _, _, .mu => h.mu
  | _, _, _, _, .nuDagger => h.nuDagger
  | _, _, _, _, .muDagger => h.muDagger

/-- Paragraphs with equal oriented values have equal classes of bordisms. -/
theorem bordismClass_eq (h : ForwardsData B.cells D I hx em ec eu ee)
    {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence RibbonGen₁.{0} a b}
    {p q : Paragraph RibbonGen₂.{0} f g} (hpq : dataValue I.data p = dataValue I.data q) :
    (B.hom₂ (dataValue D p)).bordismClass = (B.hom₂ (dataValue D q)).bordismClass :=
  (B.cells.hom₂_evalParagraph_eq_iff (fun _ => hx) (fun e => genCmp hx em ec eu ee e)
    h.forwards_dataHom₂ p q).2 hpq

/-- The twist of the data fixes the disc after forgetting. -/
theorem bordismClass_twistUnit (h : ForwardsData B.cells D I hx em ec eu ee)
    (hI : I.IsCircleInput) :
    (B.hom₂ (dataValue D (Paragraph.whiskerRight (.ofGen RibbonGen₂.theta.{0})
      RibbonGen₁.u))).bordismClass = (B.hom₂ (𝟙 (D.unit ≫ 𝟙 D.obj))).bordismClass := by
  rw [dataValue_twistUnit]
  have h₁ : B.cells.Forwards B.cells.obj_unit_eq hx (B.cells.compCmp eu (B.cells.idIso hx))
      (B.cells.compCmp eu (B.cells.idIso hx)) (D.unit ◁ D.twist.hom) (𝟙 _) :=
    (MonoidalCells.Forwards.whiskerLeft eu h.twist).trans (congrArg _ hI.twistUnit)
  exact (B.cells.forget_eq_iff).1 (MonoidalCells.Forwards.forget_eq h₁
    (MonoidalCells.Forwards.id _))

end ForwardsData

variable (B)

/-- **The circle pseudomonoid exists**, where weights determine and the 2-cells of weight zero
which are good at their targets are closed. -/
theorem exists_isCirclePseudomonoid_of_isCellClosed
    (hdet : ∀ a b : B.toSymMonBicat.carrier, WeightsDetermine (B.obj a) (B.obj b))
    (hclosed : IsCellClosed B.toSymMonBicat
      (fun a => HasContractibleParts (B.obj a).bounding.carrier) (IsGoodZero (B := B))) :
    ∃ P : BalancedPseudomonoid B.toSymMonBicat, B.IsCirclePseudomonoid P := by
  obtain ⟨D, ⟨ι, κ, hc⟩, hAd, hmb, hub, ⟨gα, gl, gr, gβ, gθ⟩, I, hI, hx, em, ec, eu, ee, hF⟩ :=
    exists_circle_forwarded_data B hdet
  refine ⟨hclosed.balancedPseudomonoid (D := D) (HasContractibleParts.of_isDiscBounded hAd)
    (κ := fun f g => TwoBordism.Class (B.hom f).bordism (B.hom g).bordism)
    (fun η => (B.hom₂ η).bordismClass)
    (fun hη hη' h => B.hom₂.injective
      (WeightsDetermine.eq_of_hasZeroSignature (hdet _ _) hη.1 hη'.1 h))
    gα gl gr gβ gθ (hF.bordismClass_eq ((dataValue_pentagon_iff I.data).2 hI.pentagon))
    (hF.bordismClass_eq ((dataValue_triangle_iff I.data).2 hI.triangle))
    (hF.bordismClass_eq ((dataValue_hexagon_iff I.data).2 hI.hexagon))
    (hF.bordismClass_eq ((dataValue_hexagon'_iff I.data).2 hI.hexagon'))
    (hF.bordismClass_eq ((dataValue_balance_iff I.data).2 hI.balanceLaw))
    (hF.bordismClass_twistUnit hI), ?_⟩
  exact ⟨B.cells.isCirclePseudomonoid_iff_isCircleCells.2 ⟨hx, ι, κ, hc⟩, hAd, hmb, hub, gα.1.1, gl.1.1, gr.1.1,
    gβ.1.1, gθ.1.1⟩

/-- The circle pseudomonoid exists, where weights determine and the structure cells are good. -/
theorem exists_isCirclePseudomonoid
    (hdet : ∀ a b : B.toSymMonBicat.carrier, WeightsDetermine (B.obj a) (B.obj b))
    (hgood : HasGoodStructureCells B) :
    ∃ P : BalancedPseudomonoid B.toSymMonBicat, B.IsCirclePseudomonoid P :=
  exists_isCirclePseudomonoid_of_isCellClosed B hdet (isCellClosed_isGoodZero hdet hgood)

end BordismPresentation.Signature
