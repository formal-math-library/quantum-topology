/-
The S-moves of a marking of the torus with one hole by a straight triangle.
-/
import Canon.Lemmas.FurtherTheory.GraphMarking.Image
import Canon.Lemmas.FurtherNotions.SeamMovesTests.StandardMarking
import Canon.Surface.LegoGraph.Witnesses.SMove
import Canon.Surface.LegoGraph.Witnesses.SMoveClasses

/-!
# S-moves on the torus with one hole

The torus with one hole has a marking with the cut `u = -1`, whose seam between the two sides of the
cut closes up to the circle `w = i`.  Every S-move from it turns the class `(a, b)` of a loop in the
torus to `(b, -a)`.

## Main results

* `FurtherNotions.SeamMoves.exists_isSMove_torus`, `FurtherNotions.SeamMoves.torusClass_of_isSMove`.
-/

open Set Surface FurtherTheory BordismPresentation BordismPresentation.OneHoledTorus
open FurtherTheory.Marking (IsOfSeams)

noncomputable section

namespace FurtherNotions.SeamMoves

/-- An image of the marking is given by the image of its curve and seams. -/
theorem isOfSeams_image {g : homeoGroup OneHoledTorus.eSurface.orientation (∅ : Set Body)}
    {M : FurtherTheory.Marking OneHoledTorus.eSurface IsStraightTriangle}
    (hg : Marking.IsImage (g : Body ≃ₜ Body) torusMarking M) :
    IsOfSeams (imageMarking (X := OneHoledTorus.eSurface) g OneHoledTorus.marking) M := by
  obtain ⟨hc, hp, he, hd⟩ := hg
  obtain ⟨ic, ip, is⟩ := isImage_imageMarking (X := OneHoledTorus.eSurface) g OneHoledTorus.marking
  exact ⟨hc.trans ic.symm, hp.trans ip.symm, he.trans is.symm, hd.trans (image_empty _)⟩

/-- The marking has an S-move. -/
theorem exists_isSMove_torus :
    ∃ (M : FurtherTheory.Marking OneHoledTorus.eSurface IsStraightTriangle)
      (g : homeoGroup OneHoledTorus.eSurface.orientation (∅ : Set Body)),
      torusMarking.IsSMove M ∧ Marking.IsImage (g : Body ≃ₜ Body) torusMarking M := by
  obtain ⟨M', g, h, hg, -⟩ := SMoveWitness.exists_isSMove
  obtain ⟨M, hM⟩ := Marking.exists_isImage (X := OneHoledTorus.eSurface) g torusMarking
  refine ⟨M, g, (Marking.isSMove_iff_of_seams (isOfSeams_ofStandard _ _) (isOfSeams_image hM)).2 ?_,
    hM⟩
  rwa [← eq_imageMarking (X := OneHoledTorus.eSurface) g hg]

/-- Every homeomorphism which gives an S-move of the marking turns the class `(a, b)` to
`(b, -a)`. -/
theorem torusClass_of_isSMove
    {M : FurtherTheory.Marking OneHoledTorus.eSurface IsStraightTriangle}
    (h : torusMarking.IsSMove M)
    {g : homeoGroup OneHoledTorus.eSurface.orientation (∅ : Set Body)}
    (hg : Marking.IsImage (g : Body ≃ₜ Body) torusMarking M) (γ : C(Circle, Body)) :
    torusClass (((g : Body ≃ₜ Body) : C(Body, Body)).comp γ) =
      ![torusClass γ 1, -torusClass γ 0] :=
  SMoveWitness.torusClass_of_isSMove
    ((Marking.isSMove_iff_of_seams (isOfSeams_ofStandard _ _) (isOfSeams_image hg)).1 h) g
    (isImage_imageMarking (X := OneHoledTorus.eSurface) g OneHoledTorus.marking) γ

end FurtherNotions.SeamMoves
