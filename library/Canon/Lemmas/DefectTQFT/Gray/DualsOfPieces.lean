import Canon.Lemmas.DefectTQFT.Gray.DualBordismsCoherent
import Canon.Lemmas.DefectTQFT.Gray.DualCoherence
import Canon.Lemmas.DefectTQFT.Gray.Bend.CoevId
import Canon.Lemmas.DefectTQFT.Gray.Bend.ZigzagDagger
import Canon.Lemmas.DefectTQFT.Gray.Cells.Crossing
import Canon.Lemmas.DefectTQFT.Gray.Cells.HComp
import Canon.Lemmas.DefectTQFT.Gray.Cells.Strips
import Canon.Lemmas.DefectTQFT.Gray.Cells.TurnedBall
import Canon.Lemmas.DefectTQFT.Gray.Rigid.FoldCells
import Canon.Lemmas.DefectTQFT.Gray.Slide.MateMate
import Canon.DefectTQFT.Gray.DualEvaluation

/-!
# Duals of a presentation from bends, shells and cells

A presentation with coherent bordisms, the coevaluation of a composite and the shells of the mates
gives a linear Gray category with duals: zigzags and the rules of cells hold in every presentation.

## Main results

* `DefectTQFT.DualPresentation.isLinearGrayCategoryWithDuals_of`.
-/

open CategoryTheory MonoidalCategory Set

noncomputable section

universe v u

namespace DefectTQFT.DualPresentation

variable {k : Type v} [Field k] {D : DefectData.{u} 3} {A : AdjacencyReading D}
  (P : DualPresentation A)

/-- A presentation gives a linear Gray category with duals if its bordisms are coherent, the
coevaluation of a composite is the stacked coevaluations and mates are turned shells. -/
theorem isLinearGrayCategoryWithDuals_of (hB : P.dualGrayBordisms.toGrayBordisms.IsCoherent)
    (hcomp : ∀ {a b : P.dualGrayBordisms.Obj} {f g h : P.dualGrayBordisms.Hom₁ a b}
      (X : P.dualGrayBordisms.Hom₂ f g) (Y : P.dualGrayBordisms.Hom₂ g h),
      let B := P.dualGrayBordisms
      ∀ (e : B.comp₂ (B.dagger Y) (B.comp₂ (B.id₂ g) Y) = B.comp₂ (B.dagger Y) Y)
        (e' : B.sphere (B.id₂ h) (B.comp₂ (B.dagger (B.comp₂ X Y)) (B.comp₂ X Y)) =
          B.sphere (B.id₂ h) (B.comp₂ (B.dagger Y) (B.comp₂ (B.comp₂ (B.dagger X) X) Y))),
        B.coevBall (B.comp₂ X Y) ≫ eqToHom e' = B.vcompBalls (B.coevBall Y)
          (B.castBall e rfl (B.insideBalls (B.dagger Y) (B.coevBall X) Y)))
    (hshell : ∀ (hB : P.dualGrayBordisms.toGrayBordisms.IsCoherent) {a b : A.data.D3}
      {f g : SurfaceWord A.data a b} (X Y : FoldedSequence f g),
      P.IsTurnedShell (P.dualGrayBordisms.mate hB X Y))
    (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Braided] :
    (P.dualOperations Z).IsLinearGrayCategoryWithDuals := by
  have h := P.isDualCoherent_of hB (fun X => P.zigzag_dagger_eq X) (fun X => P.zigzag_eq X)
    (fun f => P.coevBall_id f) hcomp fun X Y e =>
    mate_mate_of hshell hB X Y e
  have hC : P.HasCellRules :=
    { isCell_idBall := fun X => P.isCell_idBall X
      isCell_vcomp := fun hs ht => hs.vcompBalls ht
      isCell_hcomp := fun hs ht => P.isCell_hcomp hs ht
      isCell_leftStrip := fun f _ _ _ _ _ hs => P.isCell_leftStrip f hs
      isCell_rightStrip := fun g _ hs => P.isCell_rightStrip g hs
      isCell_crossing := fun X Y => P.isCell_crossing X Y
      isCell_triangulator := fun f => isCell_triangulator f
      exists_inverse := fun hs => hs.exists_inverse hB
      eq_zorro := fun f _ _ _ hs ht => hs.eq_zorro f ht
      eq_fold := fun f _ _ _ hs ht => hs.eq_fold f ht
      isCell_mate := fun hB h _ _ _ _ X Y _ _ hs hr => isCell_mate_of hshell hB h X Y hs hr }
  exact (hC.hasTriangulatorEquations hB h).isLinearGrayCategoryWithDuals Z

end DefectTQFT.DualPresentation

end
