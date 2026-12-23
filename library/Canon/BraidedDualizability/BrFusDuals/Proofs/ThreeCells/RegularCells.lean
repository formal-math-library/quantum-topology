/-
Adjoints up to paths of labelled 3-morphisms from adjoints at the regular bimodule categories.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.PinnedIdentity
import Canon.BraidedDualizability.BrFusDuals.Proofs.ThreeCells.CellsReduction
import Canon.BraidedDualizability.BrFusDuals.Proofs.ThreeCells.RegularAdjoints

/-!
# From adjoints of labels to adjoints of 3-morphisms

In the target of a comparison with braided endomorphisms of the regular bimodule category, the
labelled 3-morphisms out of and into it have both adjoints. Adjoints of an arrow in the homotopy
bicategory of pinned cells give adjoints up to paths of its 1-cell.

* `BraidedDualizability.ThreeCells.exists_adjunctions_regular`
* `BraidedDualizability.ThreeCells.hasAdjointCells_cellOfArrowTwo`
-/

noncomputable section

universe v w w' u u'

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open PrTensor BraidedDualizability.Reading
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

namespace BraidedDualizability.ThreeCells

/-- Adjoints of an arrow in the homotopy bicategory give adjoints up to paths of its 1-cell. -/
theorem hasAdjointCells_cellOfArrow {n : ℕ} {V : NUpleSimplicialSpace.{v} (n + 2)}
    (hV : IsCompleteNFoldSegal V) {x y : V.Obj} (g : (V.homSpace x y).Obj)
    (hr : ∃ G, Nonempty ((markedHom hV x y).obj (hoCat.mk g) ⊣ G))
    (hl : ∃ F, Nonempty (F ⊣ (markedHom hV x y).obj (hoCat.mk g))) :
    HasAdjointCells (V.cells 1) (cellOfArrow g) :=
  hasAdjointCells_pinnedι_of_adjunctions
    (hrows := fun a => hV.1.1.isSegalSpace_cells_row (by omega) a)
    (hcols := fun b => hV.1.1.isSegalSpace_cells_column one_pos (by omega) b)
    (f := (markedHom hV x y).obj (hoCat.mk g))
    (congrArg SSet.π₀.mk (mapPoint_pinnedι_markedHom hV g)) hr hl

/-- The same at a named length of indices. -/
theorem hasAdjointCells_cellOfArrowTwo {V : NUpleSimplicialSpace.{v} 2}
    (hV : IsCompleteNFoldSegal V) {x y : V.Obj} (g : (V.homSpace x y).Obj)
    (hr : ∃ G, Nonempty ((markedHom (n := 0) hV x y).obj (hoCat.mk g) ⊣ G))
    (hl : ∃ F, Nonempty (F ⊣ (markedHom (n := 0) hV x y).obj (hoCat.mk g))) :
    HasAdjointCells (V.cells 1) (cellOfArrowTwo g) :=
  hasAdjointCells_cellOfArrow hV g hr hl

variable {k : Type u} [Field k] {S : SubBrTens k}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S B}
  {X Y : S.Obj} {C : S.One X Y} {T : Type u'} [Bicategory.{w, w'} T]
  (L : Comparison (n := 0) (isComplete_twoHom P C C) T)

/-- The image of a labelled 3-morphism in the target of a comparison. -/
abbrev threeImage {M N : S.Two C C} (g : S.Three M N) : L.obj (P.two M) ⟶ L.obj (P.two N) :=
  (L.hom (P.two M) (P.two N)).obj (hoCat.mk (arrowTwo (P.three g)))

/-- The images of labelled 3-morphisms out of and into the regular bimodule category have both
adjoints. -/
theorem exists_adjunctions_regular (hS : S.IsBrFus)
    (hb : Nonempty (BraidedCategory
      (L.obj (P.two (Cells.regular C).val) ⟶ L.obj (P.two (Cells.regular C).val))))
    (Q : S.Two C C) :
    (∀ g : S.Three (Cells.regular C).val Q,
      (∃ G, Nonempty (threeImage L g ⊣ G)) ∧ ∃ F, Nonempty (F ⊣ threeImage L g)) ∧
    ∀ g : S.Three Q (Cells.regular C).val,
      (∃ G, Nonempty (threeImage L g ⊣ G)) ∧ ∃ F, Nonempty (F ⊣ threeImage L g) := by
  refine ⟨fun g => ?_, fun g => ?_⟩
  · let f : regularLabel L ⟶ (⟨Q⟩ : (threeLabels P C C).Bicat L) := g
    obtain ⟨h, h'⟩ := (exists_adjoints_regularLabel L hS hb ⟨Q⟩).1 f
    exact ⟨⟨_, ⟨((threeLabels P C C).transportData L).mapAdjunction
        (Bicategory.Adjunction.ofIsLeftAdjoint f)⟩⟩,
      _, ⟨((threeLabels P C C).transportData L).mapAdjunction
        (Bicategory.Adjunction.ofIsRightAdjoint f)⟩⟩
  · let f : (⟨Q⟩ : (threeLabels P C C).Bicat L) ⟶ regularLabel L := g
    obtain ⟨h, h'⟩ := (exists_adjoints_regularLabel L hS hb ⟨Q⟩).2 f
    exact ⟨⟨_, ⟨((threeLabels P C C).transportData L).mapAdjunction
        (Bicategory.Adjunction.ofIsLeftAdjoint f)⟩⟩,
      _, ⟨((threeLabels P C C).transportData L).mapAdjunction
        (Bicategory.Adjunction.ofIsRightAdjoint f)⟩⟩

end BraidedDualizability.ThreeCells

end
