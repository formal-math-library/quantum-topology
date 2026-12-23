/-
The operations with duals that a defect theory gives to presented diagrams with folds.
-/
import Canon.DefectTQFT.Gray.DualOperations
import Canon.DefectTQFT.Gray.DualPresentation
import Canon.DefectTQFT.Gray.Evaluation
import Canon.Lemmas.DefectTQFT.Gray.DualSequenceLaws

/-!
# The Gray operations with duals of a defect theory

The duals of cells of dimension below three do not depend on the theory. The evaluations,
coevaluations and triangulators are its values on the balls drawn by the bends and by the
straightening.

## Main definitions

* `DefectTQFT.DualPresentation.dualOperations`: these operations.
-/

noncomputable section

open CategoryTheory

namespace DefectTQFT

universe v u

open TensorValue

/-- The structure `T_Z` of a defect theory `Z`: the Gray operations of `T'_Z` for the diagrams
that may also have folds, with the reversed word as dual of a 1-morphism, the diagram turned
round as dual of a 2-morphism, the U-shaped diagram as fold, and the vectors of `Z` on the two
bent cubes and on the straightening ball as evaluation, coevaluation and triangulator. As in
display (3.19), the spheres and balls are those of a choice `P` of representing diagrams.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.39
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.40
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.41

Convention: `P` is any choice of representing spheres and balls, as in (3.19), standing for the limit (3.20): choices exist, and the direct system of isomorphisms between their spheres carries the spaces and all operations, evaluations, coevaluations and triangulators of any choice to those of every other. -/
def DualPresentation.dualOperations {D : DefectData.{u} 3} {A : AdjacencyReading D}
    (P : DualPresentation A) {k : Type v} [Field k] (Z : DefectObj D ⥤ ModuleCat.{v} k)
    [Z.Monoidal] : GrayDualOperations.{v, u, u, u} k False where
  toGrayOperations := P.toPresentation.cellOperations Z
  sharp := SurfaceWord.reverse
  dagger X := FoldedSequence.dagger X
  ev X := vec Z (P.evBall X).toHom
  coev X := vec Z (P.coevBall X).toHom
  fold f := FoldedSequence.coev f
  zorro f := FoldedSequence.zorro f
  straight f := FoldedSequence.straight f
  zorro_eq f := FoldedSequence.zorro_eq_cast f
  straight_eq f := FoldedSequence.straight_eq_cast f
  triangulator f := vec Z (P.triangulatorBall f).toHom

end DefectTQFT

end
