/-
The operations of the Gray category with duals of a defect theory.
-/
import Canon.DefectTQFT.Gray.Category
import Canon.DefectTQFT.Gray.DualOperations
import Canon.Lemmas.DefectTQFT.Gray.DualSequenceLaws

/-!
# The Gray category with duals of a defect theory

The diagrams may now have folds. The duals of cells of dimension below three do not depend on the
theory. The evaluations, coevaluations and triangulators are given by its values on bent cubes and
on the balls in which a folded surface is pulled straight.

## Main definitions

* `DefectTQFT.tZ Z`: the operations of `T_Z`.
-/

noncomputable section

open CategoryTheory

namespace DefectTQFT

open TensorValue

universe v u

/-- The structure `T_Z` of a defect theory `Z`: the operations of `T'_Z` for the diagrams that may
also have folds, with the reversed word as dual of a 1-morphism, the diagram turned round as dual of
a 2-morphism and the U-shaped diagram as fold. The evaluation, the coevaluation and the triangulator
are the elements of the limits of 3-morphisms that agree with `Z` on every cube over `X` bent into
an arch, on every one bent into a valley, and on every ball in which the Z of a 1-morphism is pulled
straight. By the lemmas quoted there is exactly one such element in each case.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.39
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.40
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.41
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.33

Convention: composites are written in the order in which the cells are traversed; the tip of a fold is a step of the diagram and folds do not cancel. -/
def tZ {D : DefectData.{u} 3} {k : Type v} [Field k] (Z : DefectObj D ⥤ ModuleCat.{v} k)
    [Z.Braided] : GrayDualOperations.{max u v, u, u, u} k False where
  toGrayOperations := diagramOperations (A := D.reading) FoldedLabel.isLineOrFold_glyph Z
  sharp := SurfaceWord.reverse
  dagger X := FoldedSequence.dagger X
  ev X := (existsUnique_ev Z X :
    ∃! φ : threeMorphisms FoldedLabel.glyph Z (X.comp (FoldedSequence.dagger X)) .nil,
      ∀ r (V : DefectBordism (DefectObj.empty D) r.obj),
        V.IsBall (evMark X) ![1, 1, 1] r.chart → φ.1 r = vec Z V.toHom).choose
  coev X := (existsUnique_coev Z X :
    ∃! φ : threeMorphisms FoldedLabel.glyph Z .nil (StepSequence.comp (FoldedSequence.dagger X) X),
      ∀ r (V : DefectBordism (DefectObj.empty D) r.obj),
        V.IsBall (coevMark X) ![1, 1, 1] r.chart → φ.1 r = vec Z V.toHom).choose
  fold f := FoldedSequence.coev f
  zorro f := FoldedSequence.zorro f
  straight f := FoldedSequence.straight f
  zorro_eq f := FoldedSequence.zorro_eq_cast f
  straight_eq f := FoldedSequence.straight_eq_cast f
  triangulator f := (existsUnique_triangulator Z f :
    ∃! φ : threeMorphisms FoldedLabel.glyph Z (FoldedSequence.zorro f) (FoldedSequence.straight f),
      ∀ r (V : DefectBordism (DefectObj.empty D) r.obj),
        V.IsStraighteningBall f r.chart → φ.1 r = vec Z V.toHom).choose

end DefectTQFT

end
