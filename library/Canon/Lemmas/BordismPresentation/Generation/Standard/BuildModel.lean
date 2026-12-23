/-
The model of a built input: time reversal, classes and connectedness of its standard values.
-/
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.Realised
import Canon.Lemmas.BordismPresentation.Generation.Surface.StandardValues
import Canon.Lemmas.BordismPresentation.Generation.TimeReversal
import Canon.Lemmas.BordismPresentation.Model.Build
import Canon.Lemmas.BordismPresentation.Presentation.ModelOfData

/-!
# The model of a built input

For an input of the circle (`BordismPresentation.Model.BuildInput.IsCircleInput`) time reversal
exchanges the generating 2-morphisms of the built data with their daggers or inverses, so values
of paragraphs are closed under it; the four generating 1-morphisms have the classes of the pair of
pants, its reverse, the disc and the cap; and the values of the standard closed components are
connected.

## Main results

* `BordismPresentation.Generation.isParagraphValue_classTimeReverse`: time reversal of values of
  paragraphs of the built data.
* `BordismPresentation.Generation.classOf_mul`, `classOf_comul`, `classOf_unit`,
  `classOf_counit`: the classes of the four surfaces.
* `BordismPresentation.Generation.connectedSpace_closedComponentSentence`: connectedness.
-/

open CategoryTheory Bicategory BordismB
open BordismPresentation.Model BordismPresentation.Surfaces

noncomputable section

namespace BordismPresentation.Generation

variable {I : BuildInput} (hI : I.IsCircleInput)
include hI

/-- Time reversal inverts the left unitor of an input of the circle. -/
theorem cellReverse_leftUnit : cellReverse I.leftUnit.hom = I.leftUnit.inv := by
  obtain ⟨ι, κ, -, -, σ, δ, -, -, -, ⟨τ, τ', ⟨ψ, hψ, -⟩, -⟩, -, -, -⟩ := hI.circleCells
  exact cellReverse_of_isMappingCylinder _ hψ

/-- Time reversal inverts the right unitor of an input of the circle. -/
theorem cellReverse_rightUnit : cellReverse I.rightUnit.hom = I.rightUnit.inv := by
  obtain ⟨ι, κ, -, -, σ, δ, -, -, -, -, ⟨τ, τ', ⟨ψ, hψ, -⟩, -⟩, -, -⟩ := hI.circleCells
  exact cellReverse_of_isMappingCylinder _ hψ

/-- Time reversal inverts the braiding of an input of the circle. -/
theorem cellReverse_braid : cellReverse I.braid.hom = I.braid.inv := by
  obtain ⟨ι, κ, -, -, σ, δ, -, -, -, -, -, ⟨f, c, ψ, -, hψ, -⟩, -⟩ := hI.circleCells
  exact cellReverse_of_isMappingCylinder _ hψ

/-- The time reversals of the values of the generating 2-morphisms are values of paragraphs. -/
theorem isParagraphValue_cellReverse_dataHom₂ {a b : FreeMonoidalCategory PUnit.{1}}
    {f g : BinarySentence RibbonGen₁.{0} a b} (e : RibbonGen₂ f g) :
    IsParagraphValue (BordismBicat 1) (fun _ => I.data.obj) (dataHom I.data) (dataHom₂ I.data)
      g f (cellReverse (dataHom₂ I.data e)) := by
  have key : ∀ {f g : BinarySentence RibbonGen₁.{0} a b} (e : RibbonGen₂ f g)
      (e' : RibbonGen₂ g f), cellReverse (dataHom₂ I.data e) = dataHom₂ I.data e' →
      IsParagraphValue (BordismBicat 1) (fun _ => I.data.obj) (dataHom I.data) (dataHom₂ I.data)
        g f (cellReverse (dataHom₂ I.data e)) :=
    fun _ e' h => h ▸ IsParagraphValue.gen e'
  cases e with
  | alpha => exact key _ .alphaInv hI.rev_assoc
  | alphaInv => exact key _ .alpha (cellReverse_inv hI.rev_assoc)
  | lam => exact key _ .lamInv (cellReverse_leftUnit hI)
  | lamInv => exact key _ .lam (cellReverse_inv (cellReverse_leftUnit hI))
  | rho => exact key _ .rhoInv (cellReverse_rightUnit hI)
  | rhoInv => exact key _ .rho (cellReverse_inv (cellReverse_rightUnit hI))
  | beta => exact key _ .betaInv (cellReverse_braid hI)
  | betaInv => exact key _ .beta (cellReverse_inv (cellReverse_braid hI))
  | theta => exact key _ .thetaInv hI.rev_twist
  | thetaInv => exact key _ .theta (cellReverse_inv hI.rev_twist)
  | eta => exact key _ .etaDagger rfl
  | epsilon => exact key _ .epsilonDagger rfl
  | etaDagger => exact key _ .eta (cellReverse_cellReverse I.eta)
  | epsilonDagger => exact key _ .epsilon (cellReverse_cellReverse I.epsilon)
  | nu => exact key _ .nuDagger rfl
  | mu => exact key _ .muDagger rfl
  | nuDagger => exact key _ .nu (cellReverse_cellReverse I.nu)
  | muDagger => exact key _ .mu (cellReverse_cellReverse I.mu)

/-- **The values of paragraphs of the built data are closed under time reversal.** -/
theorem isParagraphValue_classTimeReverse {a b : FreeMonoidalCategory PUnit.{1}}
    {f g : BinarySentence RibbonGen₁.{0} a b}
    {c : (BordismBicat 1).evalSentence (fun _ => I.data.obj) (dataHom I.data) f ⟶
      (BordismBicat 1).evalSentence (fun _ => I.data.obj) (dataHom I.data) g}
    (hc : IsParagraphValue (BordismBicat 1) (fun _ => I.data.obj) (dataHom I.data)
      (dataHom₂ I.data) f g c) :
    IsParagraphValue (BordismBicat 1) (fun _ => I.data.obj) (dataHom I.data) (dataHom₂ I.data)
      g f (classTimeReverse c) :=
  hc.cellReverse (isParagraphValue_cellReverse_dataHom₂ hI)

/-- The multiplication has the class of the pair of pants. -/
theorem classOf_mul : classOf I.mul = BordismB.Hom.mk BordismB.pants := by
  obtain ⟨ι, κ, ⟨-, -, W, ι₀, hW, hWW, -⟩, -⟩ := hI.circleCells
  obtain rfl := eq_of_heq hWW
  exact Quotient.sound hW.equiv_pants

/-- The comultiplication has the class of the reversed pair of pants. -/
theorem classOf_comul : classOf I.data.comul = BordismB.Hom.mk BordismB.copants := by
  obtain ⟨ι, κ, ⟨-, -, W, ι₀, hW, hWW, -⟩, -⟩ := hI.circleCells
  obtain rfl := eq_of_heq hWW
  exact Quotient.sound (BordismB.reverse_equiv_reverse_iff.2 hW.equiv_pants)

/-- The unit has the class of the disc. -/
theorem classOf_unit : classOf I.unit = BordismB.Hom.mk BordismB.disc := by
  obtain ⟨ι, κ, -, ⟨-, -, D, κ₀, hD, hDD, -⟩, -⟩ := hI.circleCells
  obtain rfl := eq_of_heq hDD
  exact Quotient.sound hD.equiv_disc

/-- The counit has the class of the cap. -/
theorem classOf_counit : classOf I.data.counit = BordismB.Hom.mk BordismB.cap := by
  obtain ⟨ι, κ, -, ⟨-, -, D, κ₀, hD, hDD, -⟩, -⟩ := hI.circleCells
  obtain rfl := eq_of_heq hDD
  exact Quotient.sound (BordismB.reverse_equiv_reverse_iff.2 hD.equiv_disc)

/-- The values of the standard closed components are connected. -/
theorem connectedSpace_closedComponentSentence (h : ℕ) :
    ConnectedSpace (valueBordism (fun _ => I.data.obj) (dataHom I.data)
      (closedComponentSentence.{0} h)).carrier := by
  set W := valueBordism (fun _ => I.data.obj) (dataHom I.data) (closedComponentSentence.{0} h)
  have e : BordismB.Hom.mk W = closedSurface h :=
    classOf_closedComponentSentence (dataHom I.data) (classOf_mul hI) (classOf_comul hI)
      (classOf_unit hI) (classOf_counit hI) h
  refine W.connectedSpace_of_card_connectedComponents_eq_one ?_
  rw [← Hom.compCount_mk]
  exact e ▸ compCount_closedSurface h

end BordismPresentation.Generation
