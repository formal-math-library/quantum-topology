/-
The bordisms of a presentation are coherent.
-/
import Canon.Lemmas.DefectTQFT.Gray.Crossing.BoxLeft
import Canon.Lemmas.DefectTQFT.Gray.Crossing.BoxMiddle
import Canon.Lemmas.DefectTQFT.Gray.Crossing.BoxRight
import Canon.Lemmas.DefectTQFT.Gray.Crossing.Invertible
import Canon.Lemmas.DefectTQFT.Gray.Crossing.Natural
import Canon.Lemmas.DefectTQFT.Gray.Horizontal.Assoc
import Canon.Lemmas.DefectTQFT.Gray.Horizontal.Interchange
import Canon.Lemmas.DefectTQFT.Gray.Horizontal.Units
import Canon.Lemmas.DefectTQFT.Gray.Lanes.IdBall
import Canon.Lemmas.DefectTQFT.Gray.Lanes.Rows
import Canon.Lemmas.DefectTQFT.Gray.Lanes.Split
import Canon.Lemmas.DefectTQFT.Gray.Lanes.StripComp
import Canon.Lemmas.DefectTQFT.Gray.Lanes.StripCompLeft
import Canon.Lemmas.DefectTQFT.Gray.Lanes.Three
import Canon.Lemmas.DefectTQFT.Gray.Lanes.Units
import Canon.Lemmas.DefectTQFT.Gray.PresentationBordisms
import Canon.Lemmas.DefectTQFT.Gray.SequenceLaws

/-!
# The bordisms of a presentation are coherent

## Main results

* `DefectTQFT.Presentation.isCoherent`.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe u

namespace DefectTQFT

variable {D : DefectData.{u} 3} {A : AdjacencyReading D}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G}

/-- The bordisms of a presentation are coherent. -/
theorem Presentation.isCoherent (P : Presentation glyph) (hglyph : glyph.IsLineOrFold) :
    P.grayBordisms.IsCoherent :=
  have hl : glyph.IsLineOrTurn := hglyph.isLineOrTurn
  { id_comp₁ := fun f => SurfaceWord.id_comp f
    comp₁_id := fun f => SurfaceWord.comp_id f
    comp₁_assoc := fun f g h => SurfaceWord.comp_assoc f g h
    id_comp₂ := fun X => StepSequence.nil_comp X
    comp₂_id := fun X => StepSequence.comp_nil X
    comp₂_assoc := fun X Y W => StepSequence.comp_assoc X Y W
    box₂_eq := fun X Y => StepSequence.box_eq X Y
    box₂_id := fun f g => StepSequence.nil_box_nil f g
    box₂_comp_id := fun X X' g => StepSequence.box_comp_nil X X' g
    box₂_id_comp := fun f _ _ _ Y Y' => StepSequence.box_nil_comp f Y Y'
    box₂_assoc := fun X Y W => StepSequence.box_assoc X Y W
    id_box₂ := fun X => StepSequence.id_box X
    box₂_id₁ := fun X => StepSequence.box_id X
    id_vcomp := P.id_vcomp hl _ _
    vcomp_id := P.vcomp_id hl _ _
    vcomp_assoc := P.vcomp_assoc hl _ _ _ _
    hcomp_assoc := fun e => P.hcomp_assoc hl _ _ _ _ _ _ e
    id_hcomp := fun e => P.id_hcomp hl _ _ e
    hcomp_id := fun e => P.hcomp_id hl _ _ e
    hcomp_idBall := fun X Y => P.hcomp_idBall hl X Y
    interchange := P.interchange hl _ _ _ _ _ _
    box_eq := fun e => P.box_eq hl _ _ _ _ e
    box_idBall := fun X Y => P.box_idBall hl X Y
    box_vcomp := P.box_vcomp hl _ _ _ _ _ _
    hcomp_rightStrip := fun g e => P.hcomp_rightStrip hl _ _ _ _ g e
    hcomp_leftStrip := fun f _ _ _ _ _ _ _ e => P.hcomp_leftStrip hl f _ _ _ _ e
    box_assoc := fun e => P.box_assoc hl _ _ _ _ _ _ e
    leftStrip_id₁ := fun e => P.leftStrip_id₁ hl _ _ e
    rightStrip_id₁ := fun e => P.rightStrip_id₁ hl _ _ e
    crossing_invertible := fun X Y => P.crossing_invertible hglyph X Y
    crossing_natural := fun X X' Y Y' => by
      simp only [GrayBordisms.after, GrayBordisms.before, GrayBordisms.rightStrip,
        GrayBordisms.leftStrip]
      exact P.crossing_natural hl X X' Y Y'
    crossing_id_left := fun f _ _ Y e => P.crossing_nil_left hl f Y e
    crossing_id_right := fun X g e => P.crossing_nil_right hl X g e
    crossing_comp_left := fun X X' Y e => P.crossing_comp_left hl X X' Y e _
    crossing_comp_right := fun X Y Y' e => P.crossing_comp_right hl X Y Y' e _
    crossing_box_left := fun X g _ _ W e => P.crossing_box_left hl X g W e
    crossing_box_middle := fun f _ _ Y _ _ W e => P.crossing_box_middle hl f Y W e
    crossing_box_right := fun X _ _ Y h e => by
      simp only [GrayBordisms.rightStrip, Category.assoc]
      exact P.crossing_box_right hl X Y h e }

end DefectTQFT

end
