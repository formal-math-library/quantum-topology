/-
Adjoints of all 3-morphisms from those of the 3-morphisms out of and into identity 2-morphisms.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.SpanAdjoints
import Canon.BraidedDualizability.BrFusDuals.Proofs.ThreeCells.CellsTransposition

/-!
# Reduction to the identity 2-morphisms

In a space presented by `BrFus`, if every labelled 3-morphism out of or into an identity
2-morphism has adjoints, so has every labelled 3-morphism, since it is a transpose.

* `BraidedDualizability.ThreeCells.hasAdjointCells_threeCell_of_units`.
-/

universe v u

namespace BraidedDualizability.ThreeCells

open CategoryTheory HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace PrTensor Reading

variable {k : Type u} [Field k] [CharZero k] {S : SubBrTens k}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S B) {X Y : S.Obj}

/-- Adjoints of the 3-morphisms out of and into identity 2-morphisms give all adjoints. -/
theorem hasAdjointCells_threeCell_of_units (hS : S.IsBrFus)
    (hout : ∀ (C : S.One X Y) (Q : S.Two C C)
      (g : S.Three ⟨CenteredBimod.regular C.1, S.two_regular C.2⟩ Q),
      HasAdjointCells _ (threeCell P g))
    (hin : ∀ (D : S.One X Y) (U : S.Two D D)
      (ε : S.Three U ⟨CenteredBimod.regular D.1, S.two_regular D.2⟩),
      HasAdjointCells _ (threeCell P ε))
    {C D : S.One X Y} {M N : S.Two C D} (f : S.Three M N) :
    HasAdjointCells _ (threeCell P f) := by
  have hid : ∀ {C D : S.One X Y} (M : S.Two C D),
      HasAdjointCells _ (threeCell P (⟨𝟙 M.1, S.three_id M.2⟩ : S.Three M M)) :=
    fun M => hasAdjointCells_threeCell_of_isIso P _ ⟨𝟙 M.1, S.three_id M.2⟩
      (Bicategory.leftUnitor _) (Bicategory.leftUnitor _)
  obtain ⟨Q, g, U, ε, A, R, cA, cR, h₁, a, h₂, hh₁, hac, hai, hh₂, ⟨i⟩⟩ :=
    exists_transposition hS f
  have ha : HasAdjointCells _ (threeCell P (⟨a.hom, hac⟩ : S.Three A R)) :=
    hasAdjointCells_threeCell_of_isIso P _ ⟨a.inv, hai⟩ a.unit.symm a.counit
  refine hasAdjointCells_threeCell_iso P (f := ⟨h₁.1 ≫ a.hom ≫ h₂.1,
    S.three_comp h₁.2 (S.three_comp hac h₂.2)⟩) i (hasAdjointCells_threeCell_comp P h₁
      ⟨a.hom ≫ h₂.1, S.three_comp hac h₂.2⟩ ?_
      (hasAdjointCells_threeCell_comp P ⟨a.hom, hac⟩ h₂ ha ?_))
  · exact hasAdjointCells_threeCell_induced P
      ⟨(⟨CenteredBimod.regular C.1, S.two_regular C.2⟩, M, M),
        CenteredBimod.Composite.ofLeftAction M.1⟩
      ⟨(Q, M, A), cA⟩ g ⟨𝟙 M.1, S.three_id M.2⟩ h₁ hh₁ (hout C Q g) (hid M)
  · exact hasAdjointCells_threeCell_induced P ⟨(N, U, R), cR⟩
      ⟨(N, ⟨CenteredBimod.regular D.1, S.two_regular D.2⟩, N),
        CenteredBimod.Composite.ofRightAction N.1⟩
      ⟨𝟙 N.1, S.three_id N.2⟩ ε h₂ hh₂ (hid N) (hin D U ε)

end BraidedDualizability.ThreeCells
