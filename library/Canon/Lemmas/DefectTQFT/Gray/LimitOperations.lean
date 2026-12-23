/-
The operations of a theory, read on the spheres of a presentation.
-/
import Canon.DefectTQFT.Gray.Category

/-!
# The operations on 3-morphisms in a presentation

The identities, compositions and tensorators of the spaces of 3-morphisms agree with the theory on
all balls. So on the spheres of a presentation they are its operations.

## Main results

* `DefectTQFT.limitEquiv_id₃`, `limitEquiv_comp₃`, `limitEquiv_hcomp₃`, `limitEquiv_box₃`,
  `limitEquiv_tensorator`: the comparison with a presentation carries the operations to its own.
-/

noncomputable section

open CategoryTheory FurtherTheory.SphereValues

namespace DefectTQFT

universe v u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : A.data.D3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {k : Type v} [Field k] {glyph : Glyph A G} (hglyph : glyph.IsLineOrFold) (P : Presentation glyph)
  (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Braided] {f g h : SurfaceWord A.data a b}

/-- The identity of the presentation is the value on its cube over `X`. -/
theorem limitEquiv_id₃ (X : StepSequence G f g) :
    limitEquiv hglyph P Z X X ((diagramOperations hglyph Z).id₃ X) =
      (P.cellOperations Z).id₃ X :=
  (existsUnique_identity hglyph Z X).choose_spec.1 (sphere P hglyph _ _) _ (P.idBall_isBall X)

/-- The vertical composite of the presentation is the value on its stacked cubes. -/
theorem limitEquiv_comp₃ {X Y W : StepSequence G f g} (φ : threeMorphisms glyph Z X Y)
    (ψ : threeMorphisms glyph Z Y W) :
    limitEquiv hglyph P Z X W ((diagramOperations hglyph Z).comp₃ φ ψ) =
      (P.cellOperations Z).comp₃ (limitEquiv hglyph P Z X Y φ) (limitEquiv hglyph P Z Y W ψ) :=
  (existsUnique_vcomp hglyph Z X Y W).choose_spec.1 φ ψ (sphere P hglyph _ _)
    (sphere P hglyph _ _) (sphere P hglyph _ _) _ (P.vcomp_isBall X Y W)

/-- The horizontal composite of the presentation is the value on its cubes side by side. -/
theorem limitEquiv_hcomp₃ {X X' : StepSequence G f g} {Y Y' : StepSequence G g h}
    (φ : threeMorphisms glyph Z X X') (ψ : threeMorphisms glyph Z Y Y') :
    limitEquiv hglyph P Z (X.comp Y) (X'.comp Y') ((diagramOperations hglyph Z).hcomp₃ φ ψ) =
      (P.cellOperations Z).hcomp₃ (limitEquiv hglyph P Z X X' φ) (limitEquiv hglyph P Z Y Y' ψ) :=
  (existsUnique_hcomp hglyph Z X X' Y Y').choose_spec.1 φ ψ (sphere P hglyph _ _)
    (sphere P hglyph _ _) (sphere P hglyph _ _) _ (P.hcomp_isBall X X' Y Y')

variable {f' : SurfaceWord A.data a b} {p p' : SurfaceWord A.data b c}

/-- The Gray product of the presentation is the value on its cubes behind each other. -/
theorem limitEquiv_box₃ {X X' : StepSequence G f f'} {Y Y' : StepSequence G p p'}
    (φ : threeMorphisms glyph Z X X') (ψ : threeMorphisms glyph Z Y Y') :
    limitEquiv hglyph P Z (X.box Y) (X'.box Y') ((diagramOperations hglyph Z).box₃ φ ψ) =
      (P.cellOperations Z).box₃ (limitEquiv hglyph P Z X X' φ) (limitEquiv hglyph P Z Y Y' ψ) :=
  (existsUnique_box hglyph Z X X' Y Y').choose_spec.1 φ ψ (sphere P hglyph _ _)
    (sphere P hglyph _ _) (sphere P hglyph _ _) _ (P.box_isBall X X' Y Y')

/-- The tensorator of the presentation is the value on its crossing. -/
theorem limitEquiv_tensorator (X : StepSequence G f f') (Y : StepSequence G p p') :
    limitEquiv hglyph P Z _ _ ((diagramOperations hglyph Z).tensorator X Y) =
      (P.cellOperations Z).tensorator X Y :=
  (existsUnique_crossing hglyph Z X Y).choose_spec.1 (sphere P hglyph _ _) _
    (P.crossing_isBall X Y)

end DefectTQFT

end
