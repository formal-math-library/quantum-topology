import Canon.Lemmas.DefectTQFT.Gray.DualSequenceLaws
import Canon.DefectTQFT.Gray.DualPresentation
import Canon.DefectTQFT.Bord.Category
import Canon.Lemmas.DefectTQFT.Gray.DualBordisms

/-!
# The bordisms of a presentation

The spheres and balls of a presentation are Gray bordisms in the category of defect bordisms,
and with the balls of the duals they are dual Gray bordisms.

## Main definitions

* `DefectTQFT.Presentation.grayBordisms`
* `DefectTQFT.DualPresentation.dualGrayBordisms`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G}

/-- The Gray bordisms of a presentation. -/
def Presentation.grayBordisms (P : Presentation glyph) :
    GrayBordisms (DefectObj D) where
  Obj := A.data.D3
  Hom₁ := SurfaceWord A.data
  Hom₂ f g := StepSequence G f g
  id₁ := SurfaceWord.id
  comp₁ := SurfaceWord.comp
  id₂ _ := .nil
  comp₂ X Y := X.comp Y
  box₂ X Y := X.box Y
  sphere := P.sphere
  idBall X := (P.idBall X).toHom
  vcomp {_ _ _ _ X Y W} := (P.vcomp X Y W).toHom
  hcomp {_ _ _ _ _ X X' Y Y'} := (P.hcomp X X' Y Y').toHom
  box {_ _ _ _ _ _ _ X X' Y Y'} := (P.box X X' Y Y').toHom
  crossing X Y := (P.crossing X Y).toHom

/-- The dual Gray bordisms of a presentation of diagrams with folds. -/
def DualPresentation.dualGrayBordisms (P : DualPresentation A) :
    DualGrayBordisms (DefectObj D) where
  toGrayBordisms := P.toPresentation.grayBordisms
  sharp := SurfaceWord.reverse
  dagger X := FoldedSequence.dagger X
  evBall X := (P.evBall X).toHom
  coevBall X := (P.coevBall X).toHom
  fold f := FoldedSequence.coev f
  zorro f := FoldedSequence.zorro f
  straight f := FoldedSequence.straight f
  zorro_folds f := FoldedSequence.zorro_eq_cast f
  straight_id f := FoldedSequence.straight_eq_cast f
  triangulatorBall f := (P.triangulatorBall f).toHom

end DefectTQFT

end
