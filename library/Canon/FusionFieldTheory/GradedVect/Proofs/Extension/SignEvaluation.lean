/-
The elbows in the rows of an exchange are evaluations.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SaddleMembers
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SignElbows

/-!
# The elbows of an exchange in an oriented theory

An oriented theory which is strict on the bordisms over one level reads the fold alone of an
exchange, and its two ends, as the cells of their curves.  So an elbow of a row over two labels
with these curves is an evaluation of the last two objects at its start.

## Main results

* `FusionFieldTheory.Extension.saddleValue_eq_curveCells`: values at rows.
* `FusionFieldTheory.Extension.isEvaluation_elbowRow`: **the elbow is an evaluation.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherBord Canon.Bordism
open CobordismLow CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionTwo.Generation (saddleSub)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast elbowRow elbowEnds)
open FusionFieldTheory.Codiagonal (lineIndex)

noncomputable section

namespace FusionFieldTheory.Extension

variable {M : Local.Diagram 2} {G : fieldBord (structureClassType 2 (Signs 2)) ⟶ M}
  {φ : forgetLast ⋙ fieldBord (frameType 1 1) ⟶ M}
  (h : levelInclusion ≫ G = Functor.whiskerLeft forgetLast orientedSlice ≫ φ)

include h in
/-- The value at a row of the saddles is the cells of its curve. -/
theorem saddleValue_eq_curveCells {m a : ℕ}
    (x : (saddleSub.toDiagram.obj (Local.Index.mk m (cellIndex a 0))) _⦋0⦌) :
    saddleValue (saddleReading G) x = (curveCells φ m a 0).app (op ⦋0⦌)
      ((rowCurves m a).app (op ⦋0⦌) ((saddleOriented.app _).app (op ⦋0⦌) x)) :=
  (saddleValue_saddleReading G x).trans (congrArg (fun t : (fieldBord
    (structureClassType 2 (Signs 2))).obj (Local.Index.mk m (cellIndex a 0)) ⟶ _ ↦
      t.app (op ⦋0⦌) ((saddleOriented.app _).app (op ⦋0⦌) x))
    (rowCurves_comp_curveCells h m a).symm)

variable {v : Fin 2 → Fin 2 → ℝ} (hv : LinearIndependent ℝ v) (j i : Fin 2)
  (hMf : Canon.IsInjectivelyFibrant M) {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)}

include h hMf in
/-- **The elbow of a row of an exchange is an evaluation** of the last two objects at its
start. -/
theorem isEvaluation_elbowRow {g : Fin 3 → Option (Fin 2)}
    (hg : g = ![some 0, some 1, none] ∨ g = ![some 1, some 0, none])
    {a b c Q T o o' q : LabelBicat hM oneLabel} {zt : TripleObj hM a b c}
    {wy : TensorObj hM b c Q} {or' : TensorObj hM a Q T} {eu : TensorObj hM o o' q}
    (hright : (labelMap hM lastPair).obj zt.triple = wy.pair)
    {n : or'.pair ⟶ eu.pair} {κ : ((fieldBord (frameType 1 1)).obj (lineIndex 2 ⦋1⦌)) _⦋0⦌}
    (hn : mapPoint (pinnedι _) n.edge = (curveCells φ 2 1 0).app (op ⦋0⦌) κ)
    {x₃ : levelPoint (pinned (labelCells M 3)) 0}
    (hstart : startOf n.edge = labelPin foldLast x₃)
    {κ₃ : ((fieldBord (frameType 1 1)).obj (lineIndex 3 ⦋0⦌)) _⦋0⦌}
    (hx : imageAt (pinnedι _) x₃ = (curveCells φ 3 0 0).app (op ⦋0⦌) κ₃)
    (hxa : markOf (pinnedMark _) x₃ = zt.triple.mark)
    (hκ : labelCut sndLabel κ =
      (rowCurves 1 1).app (op ⦋0⦌) ((saddleOriented.app _).app (op ⦋0⦌) (elbowRow hv j i)))
    (hκ₃ : labelCut lastPair κ₃ =
      (rowCurves 2 0).app (op ⦋0⦌) ((saddleOriented.app _).app (op ⦋0⦌) (elbowEnds hv j i g))) :
    IsEvaluation wy ((TensorObj.pairFun or' eu).obj n).2 := by
  have hsnd : (foldLast ≫ sndLabel : threeLabel ⟶ oneLabel) = lastPair ≫ gammaFold :=
    SegalGamma.hom_ext (by decide +revert)
  obtain ⟨w, rfl, rfl, rfl⟩ := wy
  have hev : ((TensorObj.pairFun or' eu).obj n).2.edge = labelPin sndLabel n.edge :=
    edge_labelHom hM sndLabel _ _ n
  refine (isEvaluation_of_elbowPins hM hMf (saddleReading G) hv j i
    ((TensorObj.pairFun or' eu).obj n).2 (markOf_labelPin lastPair hright hxa) ?_ hg ?_ ?_).1
  · rw [hev]
    refine (levelMap_mapPoint (labelSpace sndLabel) _ n.edge).trans
      ((congrArg (labelPin sndLabel) hstart).trans ?_)
    exact (labelPin_labelPin hsnd x₃).trans (labelPin_labelPin rfl x₃).symm
  · exact (imageAt_labelPin_eq lastPair hx).trans
      ((congrArg _ hκ₃).trans (saddleValue_eq_curveCells h _).symm)
  · rw [hev]
    exact (imageAt_labelPin_eq sndLabel hn).trans
      ((congrArg _ hκ).trans (saddleValue_eq_curveCells h _).symm)

end FusionFieldTheory.Extension
