/-
The left Frobeniusator opens the junctions of a built input.
-/
import Canon.Lemmas.BordismPresentation.Generation.Proofs.FrobeniusatorCurve
import Canon.Lemmas.BordismPresentation.Generation.Proofs.SeamTwistsRealised
import Canon.Lemmas.BordismPresentation.Generation.Standard.BuildModel
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# The left Frobeniusator as a realised isomorphism

An isomorphism in the class of the left Frobeniusator of an anomaly-free built input is realised.
It opens the junction of two handles at the seam after `1 ⊗ Δ`.

## Main results

* `BordismPresentation.Generation.isRealised_frobeniusatorLeft`: the Frobeniusator is realised.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory Set
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open Manifold (halfLineMk)
open CategoryTheory.Bicategory.RibbonGen₁ (A one)
open scoped CategoryTheory.Prod
open BordismPresentation.Model BordismPresentation.Rigidity

noncomputable section

namespace BordismPresentation.Generation

variable {I : BuildInput}

/-- The sentence `1 ⊗ Δ`, in front of the middle circle. -/
abbrev splitSentence : BinarySentence RibbonGen₁.{0} (A.tensor A) (A.tensor (A.tensor A)) :=
  (one A).tensor RibbonGen₁.Δ

/-- The sentence `(m ⊗ 1) ∘ a⁻¹`, behind the middle circle. -/
abbrev mergeSentence : BinarySentence RibbonGen₁.{0} (A.tensor (A.tensor A)) (A.tensor A) :=
  (RibbonGen₁.m.tensor (one A)).comp RibbonGen₁.aInv

/-- **An isomorphism in the class of the left Frobeniusator is realised**, when the data are
anomaly-free. -/
theorem isRealised_frobeniusatorLeft (hA : I.data.IsAnomalyFree)
    {ψ : CollarDiffeo (dataBordism I (mergeSentence.comp splitSentence))
      (dataBordism I (RibbonGen₁.Δ.comp RibbonGen₁.m))}
    (hψ : I.data.frobeniusatorLeft = Class.ofDiffeo ψ) :
    IsRealised (fun _ => I.data.obj) (dataHom I.data) (dataHom₂ I.data)
      (mergeSentence.comp splitSentence) (RibbonGen₁.Δ.comp RibbonGen₁.m) ψ := by
  obtain ⟨h₁, h₂⟩ := dataValue_frobeniusatorLeft (D := I.data)
  have hr := rigidityLaw_of_isRibbon hA.1.1
  have e : Class.vcomp (Class.ofDiffeo ψ) I.data.frobeniusatorLeftInv = Class.id _ :=
    (congrArg (Class.vcomp · I.data.frobeniusatorLeftInv) hψ).symm.trans hr.1.1
  have h : I.data.frobeniusatorLeftInv = Class.ofDiffeo ψ.symm := by
    refine (Class.id_vcomp _).symm.trans ((congrArg (Class.vcomp · _)
      (Class.vcomp_ofDiffeo_symm' ψ).symm).trans ?_)
    exact (Class.vcomp_assoc _ _ _).trans
      ((congrArg (Class.vcomp _) e).trans (Class.vcomp_id _))
  exact ⟨⟨RibbonGen₂.frobeniusatorLeftPara, h₁.trans hψ⟩,
    ⟨RibbonGen₂.frobeniusatorLeftInvPara, h₂.trans h⟩⟩

end BordismPresentation.Generation
