import Canon.HigherFusion.Ribbon.OrientedTangle
import Canon.HigherFusion.Ribbon.Proofs.BoxDetection
import Canon.Lemmas.Supplements.CobordismAction.StandardBoxes

/-!
# The intervals of the cell of one point

The values of a diagram on pictures at the cell of one point do not depend on the choice of its
intervals: any two choices are joined by framed pictures that act by weak equivalences.

## Main results

* `HigherFusion.RotatedPictureExtension.exists_isWeakEquivalence_pointCell`
-/

open Opposite HigherCat

namespace HigherFusion

/-- **The intervals of the cell of one point do not matter**: every cell with its numbers of
intervals, over any simplex of parameters, is joined to it by framed pictures that act on the values
of every extension to rotated pictures by weak equivalences. -/
theorem RotatedPictureExtension.exists_isWeakEquivalence_pointCell (C : RotatedPictureExtension)
    {J : Cell} (hJ : J.len = pointCell.len) :
    ∃ (N : Cell) (e : PictureCell.mk J ⟶ PictureCell.mk N)
      (v : PictureCell.mk pointCell ⟶ PictureCell.mk N), e.rot = 1 ∧ v.rot = 1 ∧
        IsWeakEquivalence (C.G.map e.op) ∧ IsWeakEquivalence (C.G.map v.op) := by
  obtain ⟨N, θ, v, hθ, hv⟩ := Supplements.exists_restrictParam_standard J
  have h {K : Cell} {m : ℕ} (α : Fin (m + 1) →o Fin (N.dim + 1)) (hα : N.restrictParam α = K) :
      ∃ e : PictureCell.mk K ⟶ PictureCell.mk N, e.rot = 1 ∧ IsWeakEquivalence (C.G.map e.op) :=
    hα ▸ ⟨restrictPicture N α, rfl, C.isWeakEquivalence_map_restrictPicture N α⟩
  obtain ⟨e, he, he'⟩ := h θ hθ
  obtain ⟨f, hf, hf'⟩ := h v (hv.trans (congrArg Cell.standard hJ))
  exact ⟨N, e, f, he, hf, he', hf'⟩

end HigherFusion
