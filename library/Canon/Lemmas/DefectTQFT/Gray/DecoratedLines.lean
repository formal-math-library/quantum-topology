/-
The lines around which a cube is a decorated 3-manifold.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.Presentations
import Canon.Lemmas.FurtherTheory.ChartedSphere.LineLabels
import Canon.Lemmas.FurtherTheory.ChartedSphere.TwoLines

/-!
# Lines in decorated cubes

The cylinder over a string diagram is a cube with surfaces and lines.  It is a decorated 3-manifold
only if the label of each line fits the surfaces that meet there.

## Main definitions

* `DefectTQFT.LineLabel.anyLine`: lines with arbitrary labels and orientations.
* `DefectTQFT.LineLabel.singlePoint`: the string diagram with one point.

## Main results

* `DefectTQFT.LineLabel.bijOn_isBall`: the lines for which the cube is a decorated 3-manifold.
-/

open FurtherTheory.ChartedSphere Set

namespace DefectTQFT.LineLabel

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : A.data.D3}

variable (A) in
/-- A label and an orientation, drawn as a line whatever surfaces meet there. -/
abbrev anyLine : Glyph A fun _ _ => D.Label 1 × ℤˣ :=
  fun _ _ _ _ y => .line y.1 y.2

/-- The string diagram with one point `y`, into which the surfaces of `src` run and which those of
`tgt` leave. -/
abbrev singlePoint (src tgt : SurfaceWord A.data a b) (y : D.Label 1 × ℤˣ) :
    StepSequence (fun _ _ => D.Label 1 × ℤˣ) src tgt :=
  .single (alone y)

/-- **The lines between two words of surfaces** are exactly the labels with an orientation for which
the cube is a decorated 3-manifold.  The cube is the cylinder over the string diagram with one
point, so that the surfaces of both words meet at one line. -/
theorem bijOn_isBall (src tgt : SurfaceWord A.data a b) :
    BijOn (fun x : LineLabel src tgt => (x.label, x.sign)) univ
      {y | ∃ (N : DefectObj D) (W : DefectBordism (DefectObj.empty D) N)
        (ψ : N.complex.PictureIso cubeBoundary
          (sphereMark (anyLine A) (singlePoint src tgt y) (singlePoint src tgt y))
          fun q => [cubeOutward q]),
        W.IsBall (productMark (anyLine A) (singlePoint src tgt y)) ![1, 1, 1] ψ} := by
  refine ⟨fun x _ => ?_, fun x _ y _ h => ?_, fun y ⟨_, _, ψ, _⟩ => ?_⟩
  · obtain ⟨P⟩ := nonempty_presentation (isLineOrFold_glyph (A := A))
    let X : StepSequence LineLabel src tgt := .single (alone x)
    exact ⟨P.sphere X X, P.idBall X, P.sphereChart X X, P.idBall_isBall X⟩
  · cases x
    cases y
    cases h
    rfl
  · exact ⟨⟨y.1, y.2, fold_eq_of_sphere (alone y) (singlePoint src tgt y) ψ rfl⟩, trivial, rfl⟩

end DefectTQFT.LineLabel
