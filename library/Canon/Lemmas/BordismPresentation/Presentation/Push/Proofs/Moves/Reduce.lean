/-
All generating 2-morphisms are matched when the basic ones are.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.Paragraphs
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.CutPairParagraphs

/-!
# Reduction to the basic moves

The basic generating 2-morphisms are the invertible ones and `μ`, `μ†`, `ν`, `ν†`.  By pivotality
`η` and `η†` are values of paragraphs in these, `ε`, `ε†` and the left Frobeniusator.  So a class
with the structural moves has all ribbon moves as soon as it matches the basic generators, `ε`,
`ε†` and the left Frobeniusator with its inverse.

## Main definitions

* `Push.HasBasicMoves`: the structural moves with the basic generators.

## Main results

* `Push.HasBasicMoves.hasRibbonMoves`: all ribbon moves.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (SymmetricMonoidalBicategoryData)

noncomputable section

namespace BordismPresentation.Push

open ParagraphCalculus RibbonGen₁ RibbonGen₂

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

/-- The generators other than the units and counits `η`, `η†`, `ε`, `ε†` of the pairs. -/
def IsBasicGen : {a b : FreeMonoidalCategory PUnit.{u + 1}} →
    {f g : BinarySentence RibbonGen₁.{u} a b} → RibbonGen₂ f g → Prop
  | _, _, _, _, .eta => False
  | _, _, _, _, .etaDagger => False
  | _, _, _, _, .epsilon => False
  | _, _, _, _, .epsilonDagger => False
  | _, _, _, _, _ => True

variable (Q : CellClass.{w, v, u₁, u} D) (h : D.RigidityLaw)

/-- A class with the structural moves which matches the basic generators. -/
structure HasBasicMoves : Prop extends HasStructuralMoves Q h where
  /-- The basic generators. -/
  basic {a b : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b}
    (e : RibbonGen₂ f g) : IsBasicGen e → IsMatchedParagraph Q h (.ofGen e)

variable {Q h}

/-- The generators of the paragraph before the left Frobeniusator in `η` are matched. -/
theorem gensMatched_etaPara
    (hlam : IsMatchedParagraph Q h (.ofGen RibbonGen₂.lam.{u}))
    (hrho' : IsMatchedParagraph Q h (.ofGen RibbonGen₂.rhoInv.{u}))
    (hmu : IsMatchedParagraph Q h (.ofGen RibbonGen₂.mu.{u}))
    (hmu' : IsMatchedParagraph Q h (.ofGen RibbonGen₂.muDagger.{u}))
    (hε' : IsMatchedParagraph Q h (.ofGen RibbonGen₂.epsilonDagger.{u})) :
    GensMatched Q h etaPara.{u} := by
  repeat' first
    | refine ⟨?_, ?_⟩
    | exact trivial
    | assumption

/-- The generators of the paragraph after the left Frobeniusator in `η†` are matched. -/
theorem gensMatched_etaDaggerPara
    (hlam' : IsMatchedParagraph Q h (.ofGen RibbonGen₂.lamInv.{u}))
    (hrho : IsMatchedParagraph Q h (.ofGen RibbonGen₂.rho.{u}))
    (hmu : IsMatchedParagraph Q h (.ofGen RibbonGen₂.mu.{u}))
    (hmu' : IsMatchedParagraph Q h (.ofGen RibbonGen₂.muDagger.{u}))
    (hε : IsMatchedParagraph Q h (.ofGen RibbonGen₂.epsilon.{u})) :
    GensMatched Q h etaDaggerPara.{u} := by
  repeat' first
    | refine ⟨?_, ?_⟩
    | exact trivial
    | assumption

/-- **Reduction to the basic moves.**  With `ε`, `ε†` and the left Frobeniusator the basic moves
give all ribbon moves. -/
theorem HasBasicMoves.hasRibbonMoves (hQ : HasBasicMoves Q h) (hD : D.IsRibbon)
    (hε : IsMatchedParagraph Q h (.ofGen RibbonGen₂.epsilon.{u}))
    (hε' : IsMatchedParagraph Q h (.ofGen RibbonGen₂.epsilonDagger.{u}))
    (hφ : IsMatchedParagraph Q h frobeniusatorLeftPara.{u})
    (hφ' : IsMatchedParagraph Q h frobeniusatorLeftInvPara.{u}) :
    HasRibbonMoves Q h := by
  have hb := @hQ.basic
  have hlam := hb .lam trivial
  have hlam' := hb .lamInv trivial
  have hrho := hb .rho trivial
  have hrho' := hb .rhoInv trivial
  have hmu := hb .mu trivial
  have hmu' := hb .muDagger trivial
  have hη : IsMatchedParagraph Q h (.ofGen RibbonGen₂.eta.{u}) :=
    (hQ.toHasStructuralMoves.isMatchedParagraph_seq
      (hQ.toHasStructuralMoves.isMatchedParagraph etaPara
        (gensMatched_etaPara hlam hrho' hmu hmu' hε')) hφ).congr
          (dataValue_seq_etaPara D hD)
  have hη' : IsMatchedParagraph Q h (.ofGen RibbonGen₂.etaDagger.{u}) :=
    (hQ.toHasStructuralMoves.isMatchedParagraph_seq hφ'
      (hQ.toHasStructuralMoves.isMatchedParagraph etaDaggerPara
        (gensMatched_etaDaggerPara hlam' hrho hmu hmu' hε))).congr
          (dataValue_seq_etaDaggerPara D hD)
  exact
    { toHasStructuralMoves := hQ.toHasStructuralMoves
      cell := fun {_ _ _ _} e => show IsMatchedParagraph Q h (.ofGen e) by
        cases e
        case eta => exact hη
        case etaDagger => exact hη'
        case epsilon => exact hε
        case epsilonDagger => exact hε'
        all_goals exact hQ.basic _ trivial }

end BordismPresentation.Push
