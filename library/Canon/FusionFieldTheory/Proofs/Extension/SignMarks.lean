/-
Columns far to the left with a prescribed image over no labels.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ConstantPins
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ExchangeColumns
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.EdgePairs
import Canon.FusionFieldTheory.Proofs.Caps.CornerOfAdjunction

/-!
# The mark of the column far to the left over no labels

The values over no labels are connected and the map to them has a section, so it is a fibration.
Hence the column far to the left of a sign can be pinned with a mark whose image over no labels is
any given point.

## Main results

* `FusionFieldTheory.Extension.exists_path_zeroImage`: cells moved over no labels.
* `FusionFieldTheory.Extension.exists_leftColumn_zeroImage`: **the column far to the left.**
-/

open CategoryTheory Simplicial Opposite HigherCat.Bridge
open HigherCat hiding cellIndex
open CobordismLow.Sites.Exchange
open CobordismLow CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.Extension

variable {Z : Local.Diagram 2} (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
  (hF : Canon.IsInjectivelyFibrant Z)

include hZ hF in
/-- A cell over any labels is joined to one with a given image over no labels. -/
theorem exists_path_zeroImage {m : ℕ} (x : levelPoint (labelCells Z m) 0)
    (p : levelPoint (labelCells Z 0) 0) :
    ∃ γ : ((labelCells Z m _⦋0⦌) _⦋0⦌) _⦋1⦌, ((labelCells Z m _⦋0⦌) _⦋0⦌).δ 1 γ = x ∧
      mapPoint (cellsMap 1 ((Functor.curry.obj Z).map (gammaToZero m)))
        (((labelCells Z m _⦋0⦌) _⦋0⦌).δ 0 γ) = p := by
  let f : Local.Index.mk m (cellIndex 0 0) ⟶ Local.Index.mk (0 : ℕ) (cellIndex 0 0) :=
    (gammaToZero m, 𝟙 _)
  have : HomotopicalAlgebra.Fibration (Z.map f) :=
    EdgePairs.hasSectionFibrations_of_isInjectivelyFibrant hF f (SegalGamma.unitHom m, 𝟙 _)
      (Prod.ext ((SegalGamma.hom_ext fun i ↦ Subsingleton.elim (α := Fin 1) _ _))
          (Category.id_comp _))
  have : SSet.KanComplex (Z.obj (Local.Index.mk (0 : ℕ) (cellIndex 0 0))) := hF.kanComplex_obj _
  obtain ⟨η⟩ := Canon.nonempty_edge_of_π₀_mk_eq
    (X := Z.obj (Local.Index.mk (0 : ℕ) (cellIndex 0 0)))
    ((subsingleton_π₀_gammaZero (C := Functor.curry.obj Z) hZ (op (cellIndex 0 0))).elim
      (SSet.π₀.mk ((Z.map f).app (op ⦋0⦌) x)) (SSet.π₀.mk p))
  obtain ⟨γ, h₁, h₂⟩ := Canon.exists_lift_edge (Z.map f) x 1 η.edge η.src_eq
  exact ⟨γ, h₁, (SSet.δ_naturality_apply (Z.map f) 0 γ).trans ((congrArg _ h₂).trans η.tgt_eq)⟩

include hZ hF in
/-- **The column far to the left** with a mark of given image over no labels. -/
theorem exists_leftColumn_zeroImage (y : (mapSpace Generation.saddleSub.toDiagram Z) _⦋0⦌)
    {v : Fin 2 → Fin 2 → ℝ} (hv : LinearIndependent ℝ v) (j : Fin 2)
    (p : levelPoint (labelCells Z 0) 0) :
    ∃ c, imageAt (pinnedι _) c = leftValue y hv j ∧
      mapPoint (cellsMap 1 ((Functor.curry.obj Z).map (gammaToZero 3))) (columnMark c) = p := by
  obtain ⟨γ, h₁, hp⟩ := exists_path_zeroImage hZ hF (sideRow j (leftValue y hv j)) p
  obtain ⟨γ', hγ', -, -, hmark⟩ := exists_path_lift (isSegalSpace_cells_row hZ (3 : ℕ)) 0 γ
    (pinPoint (((labelCells Z 3 _⦋0⦌) _⦋0⦌).δ 0 γ)) (mapPoint_pinnedι_pinPoint _).symm
  obtain ⟨c, hc, hcx⟩ := exists_column hZ hF (sideLevel j) (leftValue y hv j)
    (((pinned (labelCells Z 3) _⦋0⦌) _⦋0⦌).δ 1 γ')
    ((SSet.δ_naturality_apply _ 1 γ').trans ((congrArg _ hγ').trans h₁))
  refine ⟨c, hc, Eq.trans (congrArg _ ?_) hp⟩
  exact (columnMark_rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (sideLevel j)) c).symm.trans
    ((congrArg columnMark hcx).trans ((hmark 1).trans (markOf_pinPoint _)))

end FusionFieldTheory.Extension
