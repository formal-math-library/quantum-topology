/-
Presentations of the diagrams with folds and of the balls of their duals.
-/
import Canon.DefectTQFT.Gray.BendPictures
import Canon.DefectTQFT.Gray.Presentation

/-!
# Presentations of diagrams with folds

For a Gray category with duals the diagrams may have folds, and three further families of balls
are needed: the two bends of the cube over a 2-morphism and, for every 1-morphism, the ball in
which the Z drawn on one half of the sphere is pulled straight.

## Main definitions

* `DefectTQFT.DefectBordism.IsStraighteningBall`: the ball of the straight surfaces of a word on
  whose bottom its Z is pulled straight.
* `DefectTQFT.DualPresentation A`: the presentations of diagrams with folds and of their duals.
-/

noncomputable section

namespace DefectTQFT

universe u

open StratifiedComplex

/-- The point lies on the top or on one of the two faces of the middle coordinate of the unit
cube. -/
def OnTopOrEnds (q : Fin 3 → ℝ) : Prop :=
  q 1 = 0 ∨ q 1 = 1 ∨ q 2 = 1

variable {D : DefectData.{u} 3} {N : DefectObj D} {W : StratifiedComplex D.Label 0}
  {X : Set (Fin 3 → ℝ)} {μ ν : (Fin 3 → ℝ) → Mark D.Label}
  {n n' : (Fin 3 → ℝ) → List (Fin 3 → ℝ)}

/-- The object drawn by `ψ` on the boundary of the unit cube is attached by `m` as that boundary
after a map that takes each face to itself and keeps the lines across the surfaces on the top and on
the two faces of the middle coordinate. On the bottom nothing more is asked, so a diagram there may
be pulled straight. -/
def StratifiedComplex.PictureIso.IsStraighteningBoundary (φ : W.PictureIso X μ n)
    (ψ : N.complex.PictureIso cubeBoundary ν n') (m : ℕ → ℕ) : Prop :=
  φ.IsRescaledBoundary ψ m ![1, 1, 1] OnTopOrEnds

/-- The bordism is the ball of the triangulator of a word `f`. Its outgoing end is the sphere with
Zorro's Z of `f` on the bottom of the cube and straight surfaces on the top; its only strata are the
parallel straight surfaces of `f` and the bulks between them; and the end is carried to the boundary
of that cube pulling the Z straight: faces go to faces, and on the top and the two ends the lines
across the surfaces are kept.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.40

Convention: the cube stands for the ball, its bottom for the southern hemisphere, straight planes for the geodesics of the other components; the tip of a bend is no singular point, so the bottom may be mapped by any piecewise linear map. -/
def DefectBordism.IsStraighteningBall {A : AdjacencyReading D} {a b : A.data.D3}
    (W : DefectBordism (DefectObj.empty D) N) (f : SurfaceWord A.data a b)
    (ψ : N.complex.PictureIso cubeBoundary
      (sphereMark FoldedLabel.glyph (FoldedSequence.zorro f) (FoldedSequence.straight f))
      fun q => [cubeOutward q]) : Prop :=
  ∃ φ : W.complex.PictureIso (boxWithHoles ![1, 1, 1] [])
      (productMark FoldedLabel.glyph (FoldedSequence.straight f)) (fun _ => []),
    φ.IsStraighteningBoundary ψ W.outMap

/-- A choice, for the sequences of lines and bends, of the spheres and balls of a presentation
and of the balls of the duals: for every 2-morphism `X` the cube over `X` bent into an arch, with
`X` and its dagger at the bottom, and bent into a valley, with them at the top, and for every
1-morphism `f` the cube of the straight surfaces of `f` whose boundary shows the Z of `f` at the
bottom and the straight surfaces at the top.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.39
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.40
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.41

Convention: the cube stands for the ball, a bend has one corner, and the boundary of a triangulator goes to that of the straight cube by any map keeping the faces and, off the bottom, the lines across the surfaces. -/
structure DualPresentation (A : AdjacencyReading D) : Type u
    extends Presentation (FoldedLabel.glyph (A := A)) where
  /-- The ball of the evaluation of a 2-morphism. -/
  evBall : ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : FoldedSequence f g),
    DefectBordism (DefectObj.empty D) (sphere (X.comp (FoldedSequence.dagger X)) .nil)
  evBall_isBall : ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : FoldedSequence f g),
    (evBall X).IsBall (evMark X) ![1, 1, 1]
      (sphereChart (X.comp (FoldedSequence.dagger X)) .nil)
  /-- The ball of the coevaluation of a 2-morphism. -/
  coevBall : ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : FoldedSequence f g),
    DefectBordism (DefectObj.empty D)
      (sphere .nil (StepSequence.comp (FoldedSequence.dagger X) X))
  coevBall_isBall : ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : FoldedSequence f g),
    (coevBall X).IsBall (coevMark X) ![1, 1, 1]
      (sphereChart .nil (StepSequence.comp (FoldedSequence.dagger X) X))
  /-- The ball of the triangulator of a 1-morphism. -/
  triangulatorBall : ∀ {a b : A.data.D3} (f : SurfaceWord A.data a b),
    DefectBordism (DefectObj.empty D)
      (sphere (FoldedSequence.zorro f) (FoldedSequence.straight f))
  triangulatorBall_isBall : ∀ {a b : A.data.D3} (f : SurfaceWord A.data a b),
    (triangulatorBall f).IsStraighteningBall f
      (sphereChart (FoldedSequence.zorro f) (FoldedSequence.straight f))

end DefectTQFT

end
