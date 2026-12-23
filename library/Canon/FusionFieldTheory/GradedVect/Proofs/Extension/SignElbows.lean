/-
The curves of the rows of a sign at its elbow.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ElbowEvaluations
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.ElbowRows

/-!
# The elbow in the rows of a sign

The square right of the cut of a sign has two labels, the one of the two sheets of the fold and
the one of the further sheet, and the column at the cut has a label for each sheet.  So the second
component of a row of the square is the fold alone, and the last two labels of a row of the column
are its two ends.

## Main results

* `FusionFieldTheory.Extension.labelCut_sndLabel_signRow`: **the curve of the elbow.**
* `FusionFieldTheory.Extension.labelCut_lastPair_signColumn`: **the curve of its ends.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherBord Canon.Bordism
open CobordismLow CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionTwo.Generation (saddleSub)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites.Exchange (labelIndex secondIndex labelFun middleMember rightSquare
  atStart map_label_middleMember map_label_rightSquare)
open CobordismLow.Slices (forgetLast elbowRow elbowEnds)
open FusionFieldTheory.Codiagonal (lineIndex)

noncomputable section

namespace FusionFieldTheory.Extension

/-- The image of the curve of an oriented row under a map of labels. -/
theorem labelCut_rowCurves_secondRow {m m' a : ℕ} (g : @Quiver.Hom SegalGamma _ m m') (i : Fin 2)
    (x : (saddleSub.toDiagram.obj (Local.Index.mk m (cellIndex a 1))) _⦋0⦌)
    {x' : (saddleSub.toDiagram.obj (Local.Index.mk m' (cellIndex a 1))) _⦋0⦌}
    (hx : (saddleSub.toDiagram.map (labelIndex g (cellIndex a 1))).app (op ⦋0⦌) x = x')
    {r : (saddleSub.toDiagram.obj (Local.Index.mk m' (cellIndex a 0))) _⦋0⦌}
    (hr : (saddleSub.toDiagram.map (secondIndex m' a (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))).app
      (op ⦋0⦌) x' = r) :
    labelCut g ((rowCurves m a).app (op ⦋0⦌) ((saddleOriented.app _).app (op ⦋0⦌)
        ((saddleSub.toDiagram.map (secondIndex m a (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))).app
          (op ⦋0⦌) x))) =
      (rowCurves m' a).app (op ⦋0⦌) ((saddleOriented.app _).app (op ⦋0⦌) r) := by
  subst hr hx
  let β := SimplexCategory.const ⦋0⦌ ⦋1⦌ i
  let y := (saddleSub.toDiagram.map (secondIndex m a β)).app (op ⦋0⦌) x
  have h := app_comp_eq (rowCurves_label (m := m) (m' := m') g a)
    ((saddleOriented.app _).app (op ⦋0⦌) y)
  have h' := app_comp_eq (saddleOriented.naturality (labelIndex g (cellIndex a 0))) y
  refine h.symm.trans (congrArg ((rowCurves m' a).app (op ⦋0⦌)) (h'.symm.trans
    (congrArg ((saddleOriented.app _).app (op ⦋0⦌)) ?_)))
  refine app_comp_eq ((saddleSub.toDiagram.map_comp _ _).symm.trans ((congrArg
    saddleSub.toDiagram.map ?_).trans (saddleSub.toDiagram.map_comp _ _))) x
  exact Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

variable {v : Fin 2 → Fin 2 → ℝ} (hv : LinearIndependent ℝ v) (j i : Fin 2)

/-- **The second component of a row right of the cut is the fold alone.** -/
theorem labelCut_sndLabel_signRow {f : Fin 3 → Option (Fin 2)}
    (hf : ∀ b, (![some 0, some 0, none] : Fin 3 → Option (Fin 1)) b =
      (f b).bind (labelFun sndLabel)) :
    labelCut sndLabel ((rowCurves 2 1).app (op ⦋0⦌) ((saddleOriented.app _).app (op ⦋0⦌)
        ((saddleSub.toDiagram.map (secondIndex 2 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))).app
          (op ⦋0⦌) (rightSquare hv j (atStart 0) rightLines le_rightLines OrderHom.id f)))) =
      (rowCurves 1 1).app (op ⦋0⦌) ((saddleOriented.app _).app (op ⦋0⦌) (elbowRow hv j i)) :=
  labelCut_rowCurves_secondRow sndLabel i _ (map_label_rightSquare sndLabel hf)
    (rowAt_elbowMember hv j i)

/-- **The last two labels of a row of the column at the cut are the ends of the fold.** -/
theorem labelCut_lastPair_signColumn {f : Fin 3 → Option (Fin 3)} {g : Fin 3 → Option (Fin 2)}
    (hg : ∀ b, g b = (f b).bind (labelFun lastPair)) :
    labelCut lastPair ((rowCurves 3 0).app (op ⦋0⦌) ((saddleOriented.app _).app (op ⦋0⦌)
        ((saddleSub.toDiagram.map (secondIndex 3 0 (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))).app
          (op ⦋0⦌) (middleMember hv j (atStart 0) OrderHom.id f)))) =
      (rowCurves 2 0).app (op ⦋0⦌) ((saddleOriented.app _).app (op ⦋0⦌) (elbowEnds hv j i g)) :=
  labelCut_rowCurves_secondRow lastPair i _ (map_label_middleMember lastPair hg)
    (rowAt_middleMember hv j i)

end FusionFieldTheory.Extension
