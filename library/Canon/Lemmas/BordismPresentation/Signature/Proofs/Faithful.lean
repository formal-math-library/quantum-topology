/-
Paragraphs with one value in a model with exact shifts have one value in every model.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Faithful
import Canon.Lemmas.BordismPresentation.Signature.Proofs.RelationShifts
import Canon.Lemmas.BordismPresentation.Signature.Shift.Admissible
import Canon.Lemmas.BordismPresentation.Signature.Shift.Common
import Canon.Lemmas.BordismPresentation.Signature.Shift.Split

/-!
# Faithfulness and fullness over a class

Let `ψ` be a model of the braided presentation with exact shifts by the anomaly, over an oriented
model of the circle which is faithful among models of the anomaly-free presentation.  Then
paragraphs with one value in `ψ` have one value in every model: their classes agree, so they are
related by the relations of the
anomaly-free presentation, which keep the shifts, and after adding the unit they are related to a
split paragraph, where the shifts are determined by their images.

* `BordismPresentation.Signature.freeRel_of_paragraph_eq`: faithfulness of the oriented model.
* `BordismPresentation.Signature.paragraph_eq_of_isShiftExact`: faithfulness of `ψ`.
* `BordismPresentation.Signature.exists_paragraph_eq_of_over`: fullness over a class.
-/

universe w v u₁ w' v' u₁'

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Signature

open Model

variable {I : BuildInput}

/-- Paragraphs with one value in the oriented model of an input of the circle are related by the
relations of the anomaly-free presentation. -/
theorem freeRel_of_paragraph_eq (hI : I.IsCircleInput) {a b : FreeMonoidalCategory PUnit.{1}}
    {f g : BinarySentence RibbonGen₁.{0} a b} {p q : Paragraph RibbonGen₂.{0} f g}
    (h : (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).paragraph p =
      (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).paragraph q) :
    anomalyFreeModularPresentation.{0}.freeRel p q :=
  let O := anomalyFreeModularPresentation.{0}
  (O.tautModel_paragraph_eq_iff O.isAdmissible_freeRel
    (fun _ _ _ _ _ _ => O.freeRel_of_rel) p q).1
      (paragraph_eq_of_isCircleInput hI O.freeModel p q h)

variable {B : SymMonBicat.{w', v', u₁'}} {N : SymMonBicat.{w, v, u₁}}
  {ψ : braidedPresentation.{0}.Model B} {φ : braidedPresentation.{0}.Model N}
  {Over : CellRel ψ} {Tame : CellPred ψ}
  (hX : IsShiftExact (comparison ψ φ) (anomalyLoops (commonModel ψ φ)) Over Tame)
include hX

/-- Every cell over the class of a paragraph is the value of a paragraph. -/
theorem exists_paragraph_eq_of_over {a b : FreeMonoidalCategory PUnit.{1}}
    {f g : BinarySentence RibbonGen₁.{0} a b} (p : Paragraph RibbonGen₂.{0} f g)
    {γ : ψ.sentence f ⟶ ψ.sentence g} (hγ : Over (ψ.paragraph p) γ) :
    ∃ q : Paragraph RibbonGen₂.{0} f g, ψ.paragraph q = γ := by
  obtain ⟨v, -, hv⟩ := hX.exists_map_eq (isParagraphFull_commonModel ψ φ) p γ hγ
  obtain ⟨q, rfl⟩ := isParagraphFull_commonModel ψ φ f g v
  exact ⟨q, ((comparison ψ φ).map_paragraph q).symm.trans hv⟩

/-- **Faithfulness.**  Paragraphs with one value in `ψ` have one value in `φ`. -/
theorem paragraph_eq_of_isShiftExact (hI : I.IsCircleInput)
    (hμ : Tame (ψ.paragraph RibbonGen₂.muLoop))
    (hforget : ∀ {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence RibbonGen₁.{0} a b}
      (p q : Paragraph RibbonGen₂.{0} f g), ψ.paragraph p = ψ.paragraph q →
        (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).paragraph p =
          (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).paragraph q)
    (hsplit : ∀ {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence RibbonGen₁.{0} a b}
      (p : Paragraph RibbonGen₂.{0} f g), ∃ (q₀ : Paragraph RibbonGen₂.{0} f g) (k : ℕ)
        (r : Fin k → Paragraph RibbonGen₂.{0} (unitSentence braidedPresentation)
          (unitSentence braidedPresentation)),
        (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).paragraph
            (p.tensor (.idCell (unitSentence braidedPresentation))) =
          (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).paragraph
            (q₀.tensor (closedProduct (P := braidedPresentation) (List.ofFn r))) ∧
        Tame (ψ.paragraph q₀) ∧ (∀ i, Tame (ψ.paragraph (r i))) ∧ IsClosedSplit Over q₀ r)
    {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence RibbonGen₁.{0} a b}
    {p q : Paragraph RibbonGen₂.{0} f g} (h : ψ.paragraph p = ψ.paragraph q) :
    φ.paragraph p = φ.paragraph q := by
  set κ := commonModel ψ φ
  have hL := isLoopFamily_anomalyLoops κ
  have hφ' : IsParagraphFull κ := isParagraphFull_commonModel ψ φ
  obtain ⟨q₀, k, r, hs, h₀, hr, hsp⟩ := hsplit p
  have hpq := hforget p q h
  have sh : ∀ {s t : Paragraph RibbonGen₂.{0} (f.tensor (unitSentence braidedPresentation))
      (g.tensor (unitSentence braidedPresentation))},
      (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).paragraph s =
        (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).paragraph t →
      paragraphShifts κ (anomalyLoops κ) s = paragraphShifts κ (anomalyLoops κ) t := fun e =>
    paragraphShifts_eq_of_freeRel (isAdmissible_sameShifts hL)
      (fun _ _ _ _ s t hst => paragraphShifts_eq_of_rel hX hφ' hμ s t hst)
      (freeRel_of_paragraph_eq hI e)
  refine tensorUnit_injective ?_
  exact paragraph_eq_of_sameShifts (ψ := ψ) (φ := φ) hL (sh hs)
    (p' := q.tensor (.idCell (unitSentence braidedPresentation)))
    (sh ((congrArg (fun v => tensorMap₂ _ v _) hpq.symm).trans hs))
    (hX.map_injOn_tensor_closedProduct hL hφ' h₀ hr hsp)
    (congrArg (fun v => tensorMap₂ _ v _) h)

end BordismPresentation.Signature
