/-
Adjoints of all 3-morphisms of a presented space.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reduction.LabelLevels
import Canon.BraidedDualizability.BrFusDuals.Proofs.ThreeCells.RegularCells
import Canon.BraidedDualizability.BrFusDuals.Proofs.ThreeCells.RegularObject

/-!
# Adjoints of 3-morphisms

The endomorphisms of a regular bimodule category are braided, so the labelled 3-morphisms out
of and into it have adjoints, and with them all 3-morphisms, which are transposes of those.

## Main results

* `BraidedDualizability.ThreeCells.hasAdjointCells_threeCell`
-/

noncomputable section

universe v u

open CategoryTheory HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open PrTensor BraidedDualizability.Reading

namespace BraidedDualizability.ThreeCells

variable {k : Type u} [Field k] [CharZero k] {S : SubBrTens k}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S B) {X Y : S.Obj}

/-- **Adjoints of 3-morphisms.** Every labelled 3-morphism of a space presented by `BrFus` has
adjoints up to paths. -/
theorem hasAdjointCells_threeCell (hS : S.IsBrFus) {C D : S.One X Y} {M N : S.Two C D}
    (f : S.Three M N) : HasAdjointCells _ (threeCell P f) :=
  hasAdjointCells_threeCell_of_units P hS
    (fun C Q g =>
      have h := (exists_adjunctions_regular (threeComparison P C C) hS
        (nonempty_braidedCategory_regular P C) Q).1 g
      hasAdjointCells_cellOfArrowTwo (isComplete_twoHom P C C) (P.three g) h.1 h.2)
    (fun D U ε =>
      have h := (exists_adjunctions_regular (threeComparison P D D) hS
        (nonempty_braidedCategory_regular P D) U).2 ε
      hasAdjointCells_cellOfArrowTwo (isComplete_twoHom P D D) (P.three ε) h.1 h.2)
    f

end BraidedDualizability.ThreeCells

end
