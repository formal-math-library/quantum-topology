/-
Adjoints of the 2- and 3-morphisms of a presented `BrFus`.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reduction.LabelLevels
import Canon.BraidedDualizability.BrFusDuals.Proofs.ThreeCells.Main
import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.Adjoints

/-!
# Adjoints of the 2- and 3-morphisms of a presented BrFus

The labelled 2-morphisms have both adjoints among the labels, and so have the labelled 3-morphisms
out of and into regular bimodule categories, of which all others are transposes.

## Main results

* `BraidedDualizability.admitsAdjointCells_two`, `admitsAdjointCells_three`
-/

universe v u

namespace BraidedDualizability

open CategoryTheory HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace PrTensor Reading

variable {k : Type u} [Field k] [CharZero k] {S : SubBrTens k} (hS : S.IsBrFus)
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S B)

omit [CharZero k] in
include hS P in
/-- The 2-morphisms of a presented `BrFus` have adjoints. -/
theorem admitsAdjointCells_two : AdmitsAdjointCells ((B.obj (1 : ℕ)).cells 2) :=
  admitsAdjointCells_two_of_twoBicat P fun F =>
    exists_adjunctions_twoBicat P (fun f => by
      obtain ⟨hl, hr⟩ := TwoCells.isLeftAdjoint_and_isRightAdjoint_label hS f
      exact ⟨⟨_, ⟨Bicategory.Adjunction.ofIsLeftAdjoint f⟩⟩,
        _, ⟨Bicategory.Adjunction.ofIsRightAdjoint f⟩⟩) F

include hS P in
/-- The 3-morphisms of a presented `BrFus` have adjoints. -/
theorem admitsAdjointCells_three : AdmitsAdjointCells ((B.obj (1 : ℕ)).cells 3) :=
  admitsAdjointCells_three_of_labels P fun f => ThreeCells.hasAdjointCells_threeCell P hS f

end BraidedDualizability
