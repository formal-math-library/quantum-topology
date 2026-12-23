/-
The model of the modular presentation over a circle pseudomonoid.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularModel
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.CircleExtend
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.GoodStructure
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.ModularityLaw
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.PivotalityLaw
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.RigidityLaw
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.ZigzagLaws

/-!
# The relations hold over every circle pseudomonoid

The extension of a circle pseudomonoid by good generators of weight zero satisfies the laws of
a balanced pseudomonoid, which are those of the pseudomonoid, and the Rigidity, Ribbon,
Biadjoint, Pivotality and Modularity laws, whose sides have weight zero and one class of
bordisms.  So every circle pseudomonoid is part of a model of the modular presentation.

## Main definitions

* `BordismPresentation.Signature.ExtendsPseudomonoid D P`: the data have the cells of `P`.

## Main results

* `BordismPresentation.Signature.exists_isModular_data`: the data are a modular object.
-/

open CategoryTheory Bicategory Bordism BordismB BordismB.CSig
open BordismPresentation.Model

noncomputable section

namespace BordismPresentation.Signature

variable {B : ComponentwiseSignatureBordismBicategory}

/-- The data have the object and the cells of the balanced pseudomonoid `P`. -/
def ExtendsPseudomonoid (D : ModularObjectData B.toSymMonBicat)
    (P : BalancedPseudomonoid B.toSymMonBicat) : Prop :=
  ∃ co ce e₁ e₂ e₁' e₂' ν μ ν' μ',
    D = ⟨P.carrier, P.mul, co, P.one, ce, P.assoc, P.leftUnit, P.rightUnit, P.braid, P.twist,
      e₁, e₂, e₁', e₂', ν, μ, ν', μ'⟩

/-- Data over a balanced pseudomonoid are a modular object as soon as the other laws hold. -/
theorem ExtendsPseudomonoid.isModular {D : ModularObjectData B.toSymMonBicat}
    {P : BalancedPseudomonoid B.toSymMonBicat} (h : ExtendsPseudomonoid D P)
    (hR : D.RigidityLaw) (hr : D.RibbonLaw) (hB : D.BiadjointLaw) (hV : D.PivotalityLaw)
    (hM : D.ModularityLaw) : D.IsModular := by
  obtain ⟨co, ce, e₁, e₂, e₁', e₂', ν, μ, ν', μ', rfl⟩ := h
  exact ⟨⟨P.pentagon, P.triangle, P.hexagon, P.hexagon', P.balance, P.twist_one, hR, hr, hB, hV⟩,
    hM⟩

/-- **Every circle pseudomonoid is part of a modular object**, with good generators of weight zero
forwarded to an input of the circle.  Its model of the modular presentation is
`modularModelOfData`. -/
theorem exists_isModular_data
    {P : BalancedPseudomonoid B.toSymMonBicat} (hP : B.IsCirclePseudomonoid P) :
    ∃ D : ModularObjectData B.toSymMonBicat, ExtendsPseudomonoid D P ∧ D.IsModular ∧
      IsGoodData D ∧ ∃ I : BuildInput, I.IsCircleInput ∧
        ∃ hx em ec eu ee, ForwardsData B.cells D I hx em ec eu ee ∧
          AreDiffeoComparisons D I hx em ec eu ee := by
  have hdet : ∀ a b : B.toSymMonBicat.carrier, WeightsDetermine (B.obj a) (B.obj b) :=
    fun a b => weightsDetermine (B.obj a) (B.obj b)
  have hgood := hasGoodStructureCells B
  obtain ⟨co, ce, e₁, e₂, e₁', e₂', ν, μ, ν', μ', hG, I, hI, hx, em, ec, eu, ee, hF, hC⟩ :=
    exists_isGoodData hdet hP
  have hext : ExtendsPseudomonoid (B := B) _ P :=
    ⟨co, ce, e₁, e₂, e₁', e₂', ν, μ, ν', μ', rfl⟩
  have hc := hF.ribbonClasses hI
  exact ⟨_, hext, hext.isModular (rigidityLaw_of_ribbonClasses hdet hgood hG hc)
    (hG.ribbonLaw hc hdet) (hG.biadjointLaw hc hdet hgood)
    (pivotalityLaw_of_isGoodData hdet hgood hG hc)
    (hG.modularityLaw hI hF hC hdet hgood), hG, I, hI, hx, em, ec, eu, ee, hF, hC⟩

end BordismPresentation.Signature
