/-
Interpretations of the generators of the unoriented bordism presentation alone.
-/
import Canon.Bridge.Proofs.Bord2.Presentation.Unoriented.Dictionary
import Canon.Bridge.Proofs.SymmetricMonoidal.Presentation.Coherence

/-!
# The own generators of the bordism presentation

An interpretation of the ten generators of `FurtherNotions.UnorientedBordism.presentation` gives one
of `Canon.Bord2.Unoriented.computad`. Coherence paragraphs between binary sentences exist with any
prescribed pasting of coherence cells as value.

## Main definitions

* `Canon.Bridge.UnorientedDictionary.PlainRelationsHold`: the translated relations hold.
* `Canon.Bridge.UnorientedDictionary.ofPlain`: the interpretation of cusps and twists.

## Main results

* `Canon.Bridge.UnorientedDictionary.exists_coherence_value`.
-/

noncomputable section

open CategoryTheory Bicategory

namespace Canon.Bridge.UnorientedDictionary

open Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation
  Canon.SymmetricMonoidalBicategoryData Canon.SymmetricMonoidalPresentation.Free
open Canon.Bord2 Canon.Bord2.Unoriented
open Bordism (BordTwoGen₁)
open FurtherNotions.UnorientedBordism (Generator)

universe w v t

/-- A paragraph read on the ten generators. -/
abbrev plainParagraph {a b : FreeMonoidalCategory PUnit.{2}} {f g : BinarySentence BordTwoGen₁ a b}
    (p : Paragraph @Generator f g) :
    plainComputad.Paragraph (toSentence point elbow f) (toSentence point elbow g) :=
  toParagraph (G' := plainComputad) point elbow plainCell p

variable {M : Type t} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  (P : plainComputad.Interpretation M)

/-- The translated relations hold for an interpretation of the ten generators. -/
def PlainRelationsHold : Prop :=
  ∀ {a b : FreeMonoidalCategory PUnit.{2}} {f g : BinarySentence BordTwoGen₁ a b}
    (r s : Paragraph @Generator f g), FurtherNotions.UnorientedBordism.presentation.rel r s →
      P.eval₂ (plainParagraph r) = P.eval₂ (plainParagraph s)

/-- An interpretation of the ten generators as a model of the free presentation. -/
abbrev plainModel : plainComputad.freePresentation.Model M := ⟨P, fun h => h.elim⟩

/-- The sentences and coherence cells alone. -/
abbrev CohFree : Type := (restrict (noGenerators plainComputad.freePresentation)).Free

/-- A binary sentence as a 1-morphism with coherence cells alone. -/
abbrev cohSentence {a b : FreeMonoidalCategory PUnit.{2}} (f : BinarySentence BordTwoGen₁ a b) :
    (⟨toWord point a⟩ : CohFree) ⟶ ⟨toWord point b⟩ :=
  toSentence point elbow f

/-- A coherence paragraph with a prescribed pasting of coherence cells as value. -/
theorem exists_coherence_value {a b : FreeMonoidalCategory PUnit.{2}}
    {f g : BinarySentence BordTwoGen₁ a b} (i : cohSentence f ⟶ cohSentence g) :
    ∃ p : Paragraph @Generator f g, p.IsCoherence ∧
      P.eval₂ (plainParagraph p) = Free.evalCell (Free.restrictModel (plainModel P)) i := by
  obtain ⟨p, hp, hi⟩ := exists_isCoherence (P' := plainComputad.freePresentation) (o₀ := point)
    (h₁ := elbow) (h₂ := plainCell) bijective_word bijective_sentence
    (isPastingOf_includeCell (P := plainComputad.freePresentation)
      (p := noGenerators plainComputad.freePresentation) (a := ⟨toWord point a⟩)
      (b := ⟨toWord point b⟩) i)
  refine ⟨p, hp, (congrArg (Free.evalCell (plainModel P)) hi).symm.trans ?_⟩
  exact Quotient.inductionOn i fun θ => eval₂_includeParagraph (plainModel P) θ

/-- The evaluation. -/
abbrev plainEv : tensorObj (P.obj ()) (P.obj ()) ⟶ unit := P.hom Elbow.ev

/-- The coevaluation. -/
abbrev plainCoev : unit ⟶ tensorObj (P.obj ()) (P.obj ()) := P.hom Elbow.coev

/-- The interpretation of cusps and twists with the values of an interpretation of the ten
generators. -/
def ofPlain : computad.Interpretation M where
  obj := P.obj
  hom := P.hom
  hom₂ := fun {_ _ _ _} η => match η with
    | .cup => P.hom₂ PlainCell.birth
    | .cap => P.hom₂ PlainCell.death
    | .saddle => P.hom₂ PlainCell.saddle
    | .saddle' => P.hom₂ PlainCell.cosaddle
    | .cuspDeath => (rebracket _ _ _ _ _).inv ≫ P.hom₂ PlainCell.cusp
    | .cuspBirth => P.hom₂ PlainCell.cuspInv ≫ (rebracket _ _ _ _ _).hom
    | .evUntwist => P.hom₂ PlainCell.symmetryL
    | .evTwist => P.hom₂ PlainCell.symmetryLInv
    | .coevUntwist => P.hom₂ PlainCell.symmetryR
    | .coevTwist => P.hom₂ PlainCell.symmetryRInv

end Canon.Bridge.UnorientedDictionary
