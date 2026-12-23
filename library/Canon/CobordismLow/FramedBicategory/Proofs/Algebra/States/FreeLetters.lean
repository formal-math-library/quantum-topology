import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.LetterCells

/-!
# The free symmetric monoidal bicategory on letters

Without generating 1- and 2-morphisms, parallel 2-cells are equal. An equation between cells at
closed letters then holds at all objects, by evaluation.

## Main results

* `CobordismLow.freeLetters_hom₂_eq`: parallel cells of the free bicategory on letters are equal.
-/

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation

universe t

/-- Parallel 2-cells of the free symmetric monoidal bicategory on letters are equal. -/
theorem freeLetters_hom₂_eq {O : Type t} {x y : (letters O).Free} {f g : x ⟶ y}
    (η θ : f ⟶ g) : η = θ := by
  induction η using Quotient.inductionOn with
  | h p =>
  induction θ using Quotient.inductionOn with
  | h q =>
  refine Free.cell_eq fun N _ _ I => ?_
  have hI : I = letterModel I.obj := by
    obtain ⟨⟨o, i, j⟩, r⟩ := I
    obtain rfl : @i = fun {a b} h => nomatch h := funext₂ fun a b => funext fun h => nomatch h
    obtain rfl : @j = fun {a b f g} h => nomatch h := by funext a b f g h; exact h.elim
    rfl
  rw [hI]
  exact congrArg ModelWords.value (LetterWords.hom₂_eq (obj := I.obj) (x := ClassWords.mk x.word)
    (y := ClassWords.mk y.word) (f := f) (g := g) (ClassWords.cellMk p) (ClassWords.cellMk q))

end CobordismLow
