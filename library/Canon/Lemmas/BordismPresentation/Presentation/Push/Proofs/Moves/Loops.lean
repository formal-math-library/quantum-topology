/-
`ε` and `ε†` are matched once the loop at the cup is.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.LoopLiftParagraphs
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.Paragraphs

/-!
# The moves of the loop cells

For a class with the structural moves which matches the associator, the right unitor and the
left Frobeniusators, `ε` is matched once `u ◁ ε` is, and `ε†` once `u ◁ ε†` is.

* `Push.HasStructuralMoves.isMatchedParagraph_epsilon`, `isMatchedParagraph_epsilonDagger`.
-/

universe w v u₁ u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Push

open RibbonGen₁ RibbonGen₂ ParagraphCalculus

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}
  {Q : CellClass.{w, v, u₁, u} D} {h : D.RigidityLaw}

variable (hQ : HasStructuralMoves Q h) (hD : D.IsRibbon)
  (hα : IsMatchedParagraph Q h (.ofGen RibbonGen₂.alpha))
  (hαi : IsMatchedParagraph Q h (.ofGen RibbonGen₂.alphaInv))
  (hρ : IsMatchedParagraph Q h (.ofGen RibbonGen₂.rho))
  (hρi : IsMatchedParagraph Q h (.ofGen RibbonGen₂.rhoInv))

include hQ hρ in
/-- A unit closed on the second input is matched. -/
theorem HasStructuralMoves.isMatchedParagraph_unitClosePara :
    IsMatchedParagraph Q h unitClosePara :=
  hQ.isMatchedParagraph_seq (hQ.isMatchedParagraph _ trivial) <|
    hQ.isMatchedParagraph_seq (hQ.isMatchedParagraph_whiskerRight _ hρ)
      (hQ.isMatchedParagraph _ trivial)

include hQ hρi in
/-- A unit opened on the second input is matched. -/
theorem HasStructuralMoves.isMatchedParagraph_unitOpenPara :
    IsMatchedParagraph Q h unitOpenPara :=
  hQ.isMatchedParagraph_seq (hQ.isMatchedParagraph _ trivial) <|
    hQ.isMatchedParagraph_seq (hQ.isMatchedParagraph_whiskerRight _ hρi)
      (hQ.isMatchedParagraph _ trivial)

include hQ hD hα hρ hρi in
/-- **`ε` is matched** once `u ◁ ε` is. -/
theorem HasStructuralMoves.isMatchedParagraph_epsilon
    (hφ : IsMatchedParagraph Q h frobeniusatorLeftInvPara)
    (hloop : IsMatchedParagraph Q h
      (Paragraph.whiskerRight (.ofGen RibbonGen₂.epsilon) RibbonGen₁.u)) :
    IsMatchedParagraph Q h (.ofGen RibbonGen₂.epsilon) := by
  refine IsMatchedParagraph.congr ?_ (dataValue_loopClosePara.{w, v, u₁, u} D hD)
  have str := fun {a b} {f g : BinarySentence RibbonGen₁.{u} a b}
      {p : Paragraph RibbonGen₂.{u} f g} => hQ.isMatchedParagraph p
  have s := fun {a b} {f g k : BinarySentence RibbonGen₁.{u} a b}
      {p : Paragraph RibbonGen₂.{u} f g} {q : Paragraph RibbonGen₂.{u} g k} =>
    hQ.isMatchedParagraph_seq (p := p) (q := q)
  refine s (str (by repeat' constructor)) <| s (hQ.isMatchedParagraph_whiskerLeft _
    (hQ.isMatchedParagraph_unitOpenPara hρi)) <| s (str (by repeat' constructor)) <|
    s (hQ.isMatchedParagraph_whiskerRight _ ?_) <| s (str (by repeat' constructor)) <|
    s (hQ.isMatchedParagraph_whiskerRight _ (hQ.isMatchedParagraph_whiskerLeft _ (s
      (str (by repeat' constructor)) (hQ.isMatchedParagraph_tensor
        (str (by repeat' constructor)) (s hloop (str (by repeat' constructor))))))) <|
    s (str (by repeat' constructor)) (hQ.isMatchedParagraph_unitClosePara hρ)
  refine s (str (by repeat' constructor)) <| s (hQ.isMatchedParagraph_whiskerLeft _ hφ) <|
    s (str (by repeat' constructor)) <| s (hQ.isMatchedParagraph_whiskerRight _
      (s (hQ.isMatchedParagraph_whiskerRight _ hα) (str (by repeat' constructor)))) <|
    s (str (by repeat' constructor)) (hQ.isMatchedParagraph_whiskerLeft _
      (str (by repeat' constructor)))

include hQ hD hαi hρ hρi in
/-- **`ε†` is matched** once `u ◁ ε†` is. -/
theorem HasStructuralMoves.isMatchedParagraph_epsilonDagger
    (hφ : IsMatchedParagraph Q h frobeniusatorLeftPara)
    (hloop : IsMatchedParagraph Q h
      (Paragraph.whiskerRight (.ofGen RibbonGen₂.epsilonDagger) RibbonGen₁.u)) :
    IsMatchedParagraph Q h (.ofGen RibbonGen₂.epsilonDagger) := by
  refine IsMatchedParagraph.congr ?_ (dataValue_loopOpenPara.{w, v, u₁, u} D hD)
  have str := fun {a b} {f g : BinarySentence RibbonGen₁.{u} a b}
      {p : Paragraph RibbonGen₂.{u} f g} => hQ.isMatchedParagraph p
  have s := fun {a b} {f g k : BinarySentence RibbonGen₁.{u} a b}
      {p : Paragraph RibbonGen₂.{u} f g} {q : Paragraph RibbonGen₂.{u} g k} =>
    hQ.isMatchedParagraph_seq (p := p) (q := q)
  refine s (hQ.isMatchedParagraph_unitOpenPara hρi) <| s (str (by repeat' constructor)) <|
    s (hQ.isMatchedParagraph_whiskerRight _ (hQ.isMatchedParagraph_whiskerLeft _ (s
      (hQ.isMatchedParagraph_tensor (str (by repeat' constructor))
        (s (str (by repeat' constructor)) hloop)) (str (by repeat' constructor))))) <|
    s (str (by repeat' constructor)) <| s (hQ.isMatchedParagraph_whiskerRight _ ?_) <|
    s (str (by repeat' constructor)) <| s (hQ.isMatchedParagraph_whiskerLeft _
      (hQ.isMatchedParagraph_unitClosePara hρ)) <|
    s (str (by repeat' constructor)) (str (by repeat' constructor))
  refine s (hQ.isMatchedParagraph_whiskerLeft _ (str (by repeat' constructor))) <|
    s (str (by repeat' constructor)) <| s (hQ.isMatchedParagraph_whiskerRight _
      (s (str (by repeat' constructor)) <| s (str (by repeat' constructor)) <|
        s (str (by repeat' constructor)) (hQ.isMatchedParagraph_whiskerRight _ hαi))) <|
    s (str (by repeat' constructor)) <| s (hQ.isMatchedParagraph_whiskerLeft _ hφ) <|
    s (str (by repeat' constructor)) (str (by repeat' constructor))

end BordismPresentation.Push
