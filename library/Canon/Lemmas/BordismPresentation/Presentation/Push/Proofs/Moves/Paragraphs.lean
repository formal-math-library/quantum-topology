/-
Paragraphs of the presentation matched by moves of paths of layers.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.RibbonMoves

/-!
# Matched paragraphs

For a class of cells with the structural moves, a paragraph is matched as soon as each of its
generating 2-morphisms is; a concatenation of matched paragraphs is matched, and being matched
depends only on the value of the paragraph in the data.

## Main definitions

* `Push.IsMatchedParagraph`: matched paragraphs.
* `Push.GensMatched`: the generating 2-morphisms of a paragraph are matched.

## Main results

* `Push.HasStructuralMoves.isMatchedParagraph`, `Push.HasStructuralMoves.isMatchedParagraph_seq`.
* `Push.IsMatchedParagraph.congr`: it depends only on the value.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (SymmetricMonoidalBicategoryData)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

variable (Q : CellClass.{w, v, u₁, u} D) (h : D.RigidityLaw)

/-- The value of a paragraph is matched in the class. -/
def IsMatchedParagraph {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} a b} (p : Paragraph RibbonGen₂.{u} f g) : Prop :=
  IsMatchedCell Q h ((interpretation D).eval₂ (translate p))

mutual
/-- The generating 2-morphisms of a paragraph are matched. -/
def GensMatched : {a b : FreeMonoidalCategory PUnit.{u + 1}} →
    {f g : BinarySentence RibbonGen₁.{u} a b} → Paragraph RibbonGen₂.{u} f g → Prop
  | _, _, _, _, .single x => AtomGensMatched x
  | _, _, _, _, .cons x p => AtomGensMatched x ∧ GensMatched p

/-- The generating 2-morphisms of an atom are matched. -/
def AtomGensMatched : {a b : FreeMonoidalCategory PUnit.{u + 1}} →
    {f g : BinarySentence RibbonGen₁.{u} a b} → Paragraph.Atom RibbonGen₂.{u} f g → Prop
  | _, _, _, _, .word (.gen e) => IsMatchedParagraph Q h (.ofGen e)
  | _, _, _, _, .word (.sym _) => True
  | _, _, _, _, .word (.symInv _) => True
  | _, _, _, _, .hcomp p p' => GensMatched p ∧ GensMatched p'
  | _, _, _, _, .tensor p p' => GensMatched p ∧ GensMatched p'
end

variable {Q h}

mutual
/-- A paragraph with matched generators is matched. -/
theorem HasStructuralMoves.isMatchedParagraph (hQ : HasStructuralMoves Q h) :
    ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b}
      (p : Paragraph RibbonGen₂.{u} f g), GensMatched Q h p → IsMatchedParagraph Q h p
  | _, _, _, _, .single x, hp => hQ.isMatchedAtom x hp
  | _, _, _, _, .cons x p, hp =>
    hQ.isMatchedCell_comp (hQ.isMatchedParagraph p hp.2) (hQ.isMatchedAtom x hp.1)

/-- An atom with matched generators is matched. -/
theorem HasStructuralMoves.isMatchedAtom (hQ : HasStructuralMoves Q h) :
    ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b}
      (x : Paragraph.Atom RibbonGen₂.{u} f g), AtomGensMatched Q h x →
      IsMatchedParagraph Q h (.single x)
  | _, _, _, _, .word (.gen _), hp => hp
  | _, _, _, _, .word (.sym _), _ => (hQ.isMatchedCell_coh _).1
  | _, _, _, _, .word (.symInv _), _ => (hQ.isMatchedCell_coh _).2
  | _, _, _, _, .hcomp p p', hp =>
    hQ.isMatchedCell_comp (hQ.isMatchedCell_whiskerRight _ (hQ.isMatchedParagraph p' hp.2))
      (hQ.isMatchedCell_whiskerLeft _ (hQ.isMatchedParagraph p hp.1))
  | _, _, _, _, .tensor p p', hp =>
    hQ.isMatchedCell_tensor (hQ.isMatchedParagraph p hp.1) (hQ.isMatchedParagraph p' hp.2)
end

/-- Being matched depends only on the value of the paragraph. -/
theorem IsMatchedParagraph.congr {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} a b} {p q : Paragraph RibbonGen₂.{u} f g}
    (hp : IsMatchedParagraph Q h p) (e : dataValue D p = dataValue D q) :
    IsMatchedParagraph Q h q := by
  have hpq : (interpretation D).eval₂ (translate p) = (interpretation D).eval₂ (translate q) :=
    eq_of_heq ((eval₂_translate D p).symm.trans
      ((heq_of_eq (congrArg _ e)).trans (eval₂_translate D q)))
  unfold IsMatchedParagraph
  rw [← hpq]
  exact hp

/-- The translated value of a concatenation is the composite of the values. -/
theorem eval₂_translate_append : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f g k : BinarySentence RibbonGen₁.{u} a b} (q : Paragraph RibbonGen₂.{u} g k)
    (p : Paragraph RibbonGen₂.{u} f g),
    (interpretation D).eval₂ (translate (q.append p)) =
      (interpretation D).eval₂ (translate p) ≫ (interpretation D).eval₂ (translate q)
  | _, _, _, _, _, .single _, _ => rfl
  | _, _, _, _, _, .cons x q, p => by
    change (interpretation D).eval₂ (translate (q.append p)) ≫ _ = _
    rw [eval₂_translate_append q p, Category.assoc]
    rfl

/-- A paragraph followed by a paragraph: matched when both are. -/
theorem HasStructuralMoves.isMatchedParagraph_seq (hQ : HasStructuralMoves Q h)
    {a b : FreeMonoidalCategory PUnit.{u + 1}} {f g k : BinarySentence RibbonGen₁.{u} a b}
    {p : Paragraph RibbonGen₂.{u} f g} {q : Paragraph RibbonGen₂.{u} g k}
    (hp : IsMatchedParagraph Q h p) (hq : IsMatchedParagraph Q h q) :
    IsMatchedParagraph Q h (ParagraphCalculus.seq p q) := by
  unfold IsMatchedParagraph
  rw [eval₂_translate_append]
  exact hQ.isMatchedCell_comp hp hq

/-- A paragraph before a sentence: matched when it is. -/
theorem HasStructuralMoves.isMatchedParagraph_whiskerLeft (hQ : HasStructuralMoves Q h)
    {a b c : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b}
    (x : BinarySentence RibbonGen₁.{u} b c) {p : Paragraph RibbonGen₂.{u} f g}
    (hp : IsMatchedParagraph Q h p) :
    IsMatchedParagraph Q h (Paragraph.whiskerLeft x p) :=
  hQ.isMatchedCell_comp (hQ.isMatchedCell_whiskerRight _ hp)
    (hQ.isMatchedCell_whiskerLeft _ (hQ.isMatchedParagraph (.idCell x) trivial))

/-- A paragraph after a sentence: matched when it is. -/
theorem HasStructuralMoves.isMatchedParagraph_whiskerRight (hQ : HasStructuralMoves Q h)
    {a b c : FreeMonoidalCategory PUnit.{u + 1}} (x : BinarySentence RibbonGen₁.{u} a b)
    {f g : BinarySentence RibbonGen₁.{u} b c} {p : Paragraph RibbonGen₂.{u} f g}
    (hp : IsMatchedParagraph Q h p) :
    IsMatchedParagraph Q h (Paragraph.whiskerRight p x) :=
  hQ.isMatchedCell_comp
    (hQ.isMatchedCell_whiskerRight _ (hQ.isMatchedParagraph (.idCell x) trivial))
    (hQ.isMatchedCell_whiskerLeft _ hp)

/-- A tensor product of paragraphs: matched when both are. -/
theorem HasStructuralMoves.isMatchedParagraph_tensor (hQ : HasStructuralMoves Q h)
    {a b a' b' : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b}
    {f' g' : BinarySentence RibbonGen₁.{u} a' b'} {p : Paragraph RibbonGen₂.{u} f g}
    {p' : Paragraph RibbonGen₂.{u} f' g'} (hp : IsMatchedParagraph Q h p)
    (hp' : IsMatchedParagraph Q h p') : IsMatchedParagraph Q h (p.tensor p') :=
  hQ.isMatchedCell_tensor hp hp'

end BordismPresentation.Push
