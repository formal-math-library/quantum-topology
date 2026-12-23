/-
Adjoints of the 3-morphisms out of and into identity 2-morphisms.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.ThreeCells.CellsComparison
import Canon.Lemmas.BraidedDualizability.ThreeCells.Assembly
import Canon.Lemmas.BraidedDualizability.ThreeCells.TransportedEnd

/-!
# Adjoints at the regular bimodule category

Let the endomorphisms of the regular bimodule category in the target of a comparison be braided.
Then in the bicategory of labels every 1-morphism out of or into the regular label has both
adjoints: the endomorphisms have bounded growth and every 1-morphism has binary adjunction data.
-/

noncomputable section

namespace BraidedDualizability.ThreeCells

open CategoryTheory Bicategory PrTensor HigherCat HigherCat.NUpleSimplicialSpace Reading

universe v w w' u u'

variable {k : Type u} [Field k] {S : SubBrTens k}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S B}
  {X Y : S.Obj} {C : S.One X Y} {T : Type u'} [Bicategory.{w, w'} T]
  (L : Comparison (n := 0) (isComplete_twoHom P C C) T)

/-- **Adjoints out of and into the regular label.** -/
theorem exists_adjoints_regularLabel (hS : S.IsBrFus)
    (hb : Nonempty (BraidedCategory
      (L.obj (P.two (Cells.regular C).val) ⟶ L.obj (P.two (Cells.regular C).val))))
    (j : (threeLabels P C C).Bicat L) :
    (∀ f : regularLabel L ⟶ j, IsLeftAdjoint f ∧ IsRightAdjoint f) ∧
      ∀ f : j ⟶ regularLabel L, IsLeftAdjoint f ∧ IsRightAdjoint f := by
  obtain ⟨_⟩ :=
    nonempty_braidedCategory_index ((threeLabels P C C).transportData L) (regularLabel L) hb
  obtain ⟨F, _, _, _, hF⟩ := exists_measure_cell hS L
  exact exists_adjoints_of_braided (k := k) (cell_whiskerLeft_add L) (cell_add_whiskerRight L)
    (fun f => finite_cell L hS f f) (fun f => (exists_isBinaryAdjunction L hS f).1)
    (fun g => (exists_isBinaryAdjunction L hS g).2) (exists_regular_cell hS L) F hF j

end BraidedDualizability.ThreeCells

end
