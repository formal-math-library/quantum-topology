/-
The braided endomorphisms of a labelled regular bimodule category.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reduction.MarkedLevels
import Canon.BraidedDualizability.BrFusDuals.Proofs.ThreeCells.UnitSections

/-!
# The regular bimodule category of a presented space

The label of the regular bimodule category of a 1-morphism is equivalent to the identity cell,
so its endomorphisms in the homotopy bicategory of 3- and 4-morphisms are braided.
-/

noncomputable section

universe v u

open CategoryTheory HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart BraidedDualizability.Reading
open scoped Bicategory

namespace BraidedDualizability.ThreeCells

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 3)}

/-- In a complete space, braided endomorphisms pass along a path of objects. -/
theorem nonempty_braidedCategory_of_π₀_eq {V : NUpleSimplicialSpace.{v} (n + 2)}
    (hV : IsCompleteNFoldSegal V) {x r : V.Obj} (h : SSet.π₀.mk x = SSet.π₀.mk r)
    (hx : Nonempty (BraidedCategory
      ((⟨levelObject x⟩ : levelHomotopyBicat hV.1.1) ⟶ ⟨levelObject x⟩))) :
    Nonempty (BraidedCategory
      ((⟨levelObject r⟩ : levelHomotopyBicat hV.1.1) ⟶ ⟨levelObject r⟩)) := by
  obtain ⟨f, hf⟩ := exists_invertible_of_π₀_mark_eq
    (hrows := isSegalSpace_oneCells_row hV.1.1) (hcols := isSegalSpace_oneCells_column hV.1.1)
    (a := ⟨levelObject x⟩) (b := ⟨levelObject r⟩) (π₀_mk_degeneracy_congr h _)
  obtain ⟨e, -⟩ := isInvertible_iff_exists_equivalence.1 hf
  exact nonempty_braidedCategory_of_equivalence e hx

/-- Objects equivalent to an identity cell have braided endomorphisms. -/
theorem nonempty_braidedCategory_of_isEquivalentObj_idHom (hX : IsCompleteNFoldSegal X)
    {y : X.Obj} {r : (X.homSpace y y).Obj}
    (h : IsEquivalentObj (X.homSpace y y) r (X.idHom y)) :
    Nonempty (BraidedCategory
      ((⟨levelObject r⟩ : levelHomotopyBicat (isCompleteNFoldSegal_homSpace hX y y).1.1) ⟶
        ⟨levelObject r⟩)) :=
  have hA := isCompleteNFoldSegal_homSpace hX y y
  nonempty_braidedCategory_of_π₀_eq hA
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal hA r _).1 h).symm
    (nonempty_braidedCategory_end hX y)

variable {k : Type u} [Field k] {S : SubBrTens k}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S B)

/-- The 2-fold case, at a named length of indices. -/
theorem nonempty_braidedCategory_of_isEquivalentObj_idHom_three {X : NUpleSimplicialSpace.{v} 3}
    (hX : IsCompleteNFoldSegal X) {y : X.Obj} {r : (X.homSpace y y).Obj}
    (h : IsEquivalentObj (X.homSpace y y) r (X.idHom y)) :
    Nonempty (BraidedCategory
      ((⟨levelObjectTwo r⟩ : levelHomotopyBicatTwo (isCompleteNFoldSegal_homSpace hX y y).1.1) ⟶
        ⟨levelObjectTwo r⟩)) :=
  (nonempty_braidedCategory_of_isEquivalentObj_idHom (n := 0) hX h :)

/-- **The endomorphisms of a labelled regular bimodule category are braided.** -/
theorem nonempty_braidedCategory_regular {Y Z : S.Obj} (C : S.One Y Z) :
    Nonempty (BraidedCategory
      (threeBicatObj P (⟨CenteredBimod.regular C.1, S.two_regular C.2⟩ : S.Two C C) ⟶
        threeBicatObj P (⟨CenteredBimod.regular C.1, S.two_regular C.2⟩ : S.Two C C))) :=
  nonempty_braidedCategory_of_isEquivalentObj_idHom_three
    (Reading.isComplete_oneHom P Y Z) (P.two_regular C)

end BraidedDualizability.ThreeCells

end
