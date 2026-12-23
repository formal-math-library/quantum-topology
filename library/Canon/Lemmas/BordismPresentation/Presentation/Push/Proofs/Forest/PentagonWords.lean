/-
The sentences of the two ways to multiply three circles.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.LayerSlides

/-!
# The sentences in the pentagon of the pants

Short names for the sentences from which both sides of the pentagon of the pants are composed.

## Main definitions

* `Push.mulSentence`, `Push.circleSentence`: the pants and the identity of the circle.
* `Push.mulLeft`, `Push.mulRight`: the two ways to multiply three circles.
-/

universe u

open Canon.SymmetricMonoidalComputad (Word Sentence)

namespace BordismPresentation.Push

/-- The pants as a sentence. -/
abbrev mulSentence : Sentence GeneratorHom.{u} (Word.tensor circle circle) circle :=
  Sentence.of GeneratorHom.pants

/-- The identity of the circle as a sentence. -/
abbrev circleSentence : Sentence GeneratorHom.{u} circle circle :=
  Sentence.id circle

/-- Three circles multiplied from the left. -/
abbrev mulLeft :
    Sentence GeneratorHom.{u} (Word.tensor (Word.tensor circle circle) circle) circle :=
  Sentence.comp (Sentence.tensor mulSentence circleSentence) mulSentence

/-- Three circles multiplied from the right, after the associator. -/
abbrev mulRight :
    Sentence GeneratorHom.{u} (Word.tensor (Word.tensor circle circle) circle) circle :=
  Sentence.comp (Sentence.assoc circle circle circle)
    (Sentence.comp (Sentence.tensor circleSentence mulSentence) mulSentence)

end BordismPresentation.Push
