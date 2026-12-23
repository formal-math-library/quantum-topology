/-
The Gray category with duals of the diagrams of a defect theory.
-/
import Canon.DefectTQFT.Gray.DualPresentation
import Canon.DefectTQFT.Gray.Realisation

/-!
# The Gray category with duals of a defect theory

The diagrams with lines and folds can be turned around in two ways, which gives duals of
1-morphisms and of 2-morphisms. The maps that exhibit them as duals are values of the theory on
balls in which a diagram is bent or straightened.

## Main definitions

* `DefectTQFT.DualGrayRealisation A Z E`: the identifications of a Gray category with the duals `E`
  with the one of the diagrams of lines and folds and of the vectors of `Z` on spheres.
-/

noncomputable section

open CategoryTheory MonoidalCategory Bicategory Functor.LaxMonoidal

namespace DefectTQFT

universe v u

attribute [local instance 2000] MonoidalCategory.toMonoidalCategoryStruct

variable {D : DefectData.{u} 3} {k : Type v} [Field k]

/-- Identifications of a Gray category `T` with duals `E` with the Gray category with duals `T_Z` of
the defect theory `Z`: those of `T` with the Gray category of the diagrams of lines and folds, under
which the duals are as follows.

The dual of a 1-morphism is the stack of its surfaces turned around, and its fold is the diagram in
which these surfaces turn back. The dual of a 2-morphism is its diagram turned around. Evaluation
and coevaluation are the values of `Z` on the balls in which the diagram is bent to an arch and to a
valley, and the triangulator is the value on the ball in which the Z-shaped surfaces are
straightened.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.39
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.40
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.41

Convention: cubes stand for round balls by radial projection and are piecewise linear; any bordism isomorphic to a picture represents it; bends are steps of a diagram and do not cancel; composites are written in the order of diagrams. -/
structure DualGrayRealisation (A : AdjacencyReading D) (Z : DefectObj D ⥤ ModuleCat.{v} k)
    [Z.Braided] {T : GrayCategory.{v, u, u, u}} [∀ a b (f g : T.Hom a b), Preadditive (f ⟶ g)]
    [∀ a b (f g : T.Hom a b), Linear k (f ⟶ g)] (E : T.Duals) extends
    GrayRealisation (FoldedLabel.glyph (A := A)) Z T where
  hom_reverse {a b : A.data.D3} (f : SurfaceWord A.data a b) : hom f.reverse = E.sharp (hom f)
  hom₂_dagger {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : FoldedSequence f g) :
    hom₂ (FoldedSequence.dagger X) = (E.pivotal _ _).dual (hom₂ X)
  hom₂_coev {a b : A.data.D3} (f : SurfaceWord A.data a b) :
    HEq (hom₂ (FoldedSequence.coev f)) (E.fold (hom f))
  ev_eq {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : FoldedSequence f g)
    (r : SphereDiagram FoldedLabel.glyph (X.comp (FoldedSequence.dagger X)) .nil) : ∃ v,
      IsEvaluation Z (·.IsBall (evMark X) ![1, 1, 1] r.chart) (ε Z (1 : k)) v ∧
        HEq (hom₃ r v) ((E.pivotal _ _).adj (hom₂ X)).counit
  coev_eq {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : FoldedSequence f g)
    (r : SphereDiagram FoldedLabel.glyph .nil
      (StepSequence.comp (FoldedSequence.dagger X) X)) : ∃ v,
      IsEvaluation Z (·.IsBall (coevMark X) ![1, 1, 1] r.chart) (ε Z (1 : k)) v ∧
        HEq (hom₃ r v) ((E.pivotal _ _).adj (hom₂ X)).unit
  triangulator_eq {a b : A.data.D3} (f : SurfaceWord A.data a b)
    (r : SphereDiagram FoldedLabel.glyph (FoldedSequence.zorro f) (FoldedSequence.straight f)) :
    ∃ v, IsEvaluation Z (·.IsStraighteningBall f r.chart) (ε Z (1 : k)) v ∧
        HEq (hom₃ r v) (E.triangulator (hom f)).hom

end DefectTQFT

end
