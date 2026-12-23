import Canon.CobordismLow.Framed.Bicategory
import Canon.Lemmas.CobordismLow.ShapeWhisker
import Canon.Lemmas.CobordismLow.Transfer.Cell
import Canon.Lemmas.CobordismLow.Transfer.Whisker

/-!
# Transfers and shape isomorphisms under whiskering

Transfer commutes with both whiskerings, along glued relabellings. Whiskering the isomorphism of
two bordisms with one surface gives an isomorphism of this kind.

## Main results

* `CobordismLow.FramedTwoCell.transfer_whiskerLeft`, `transfer_whiskerRight`.
* `CobordismLow.FramedTwoCell.whiskerLeft_shapeIso`, `shapeIso_whiskerRight`.
-/

open CategoryTheory Bicategory Set

noncomputable section

namespace CobordismLow

open FramedBordism (Relabelling)

namespace FramedTwoCell

variable {W W' X X' Y Y' Z Z' : FramedPoints} {e : X.Bijection X'} {e' : Y.Bijection Y'}
  {M N : X ⟶ Y} {M' N' : X' ⟶ Y'}

/-- Transfer commutes with whiskering on the left. -/
theorem transfer_whiskerLeft {e₀ : W.Bijection W'} {A : W ⟶ X} {A' : W' ⟶ X'}
    (s : Relabelling e₀ e A A') (r : Relabelling e e' M M') (r' : Relabelling e e' N N')
    (x : M ⟶ N) : transfer (s.glue r) (s.glue r') (A ◁ x) = A' ◁ transfer r r' x := by
  obtain ⟨S, rfl⟩ := exists_rep x
  obtain ⟨T, hT⟩ := FramedTwoBordism.exists_isTransfer r r' S
  obtain ⟨U, U', hU, hU', hUT⟩ := hT.exists_whiskerLeft s
  rw [transfer_mk hT]
  exact (congrArg _ (whiskerLeft_mk hU)).trans
    ((transfer_mk hUT).trans (whiskerLeft_mk hU').symm)

/-- Transfer commutes with whiskering on the right. -/
theorem transfer_whiskerRight {e'' : Z.Bijection Z'} {A : Y ⟶ Z} {A' : Y' ⟶ Z'}
    (r : Relabelling e e' M M') (r' : Relabelling e e' N N') (s : Relabelling e' e'' A A')
    (x : M ⟶ N) : transfer (r.glue s) (r'.glue s) (x ▷ A) = transfer r r' x ▷ A' := by
  obtain ⟨S, rfl⟩ := exists_rep x
  obtain ⟨T, hT⟩ := FramedTwoBordism.exists_isTransfer r r' S
  obtain ⟨U, U', hU, hU', hUT⟩ := hT.exists_whiskerRight s
  rw [transfer_mk hT]
  exact (congrArg _ (whiskerRight_mk hU)).trans
    ((transfer_mk hUT).trans (whiskerRight_mk hU').symm)

/-- A shape isomorphism whiskered on the left is the shape isomorphism of the composites. -/
theorem whiskerLeft_shapeIso (A : W ⟶ X)
    (h : FramedBordism.toSurface M = FramedBordism.toSurface N) :
    whiskerLeftIso A (shapeIso M N h) =
      shapeIso (A ≫ M) (A ≫ N) (FramedBordism.toSurface_comp_congr A h) :=
  Iso.ext (whiskerLeft_mk (FramedTwoBordism.isWhiskerLeft_shape A h))

/-- A shape isomorphism whiskered on the right by a sheet is the shape isomorphism of the
composites. -/
theorem shapeIso_whiskerRight {C : Y ⟶ Y} (hC : FramedBordism.toSurface C = Y.sheet)
    (h : FramedBordism.toSurface M = FramedBordism.toSurface N) :
    whiskerRightIso (shapeIso M N h) C = shapeIso (M ≫ C) (N ≫ C)
      ((FramedBordism.toSurface_comp_sheet M hC).trans
        (h.trans (FramedBordism.toSurface_comp_sheet N hC).symm)) :=
  Iso.ext (whiskerRight_mk (FramedTwoBordism.isWhiskerRight_shape hC h))

end FramedTwoCell

end CobordismLow
