/-
The row of the module arrow of an adjunction.
-/
import Canon.CobordismProgram.UnitSourceArrows
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.WhiskerAction
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.AdjunctionPoints

/-!
# The left arrow as a row

The cell of one letter from the monad's object to the module's goes to the left adjoint. So its row
in the truncated module of a strict adjunction is the left arrow, with constant paths, and a left
arrow with given ends names the objects of the adjunction.

## Main results

* `HigherFusion.ends_of_leftArrow_eq`
* `HigherFusion.IsRow.eq_leftArrow`, `HigherFusion.IsRow.eq_arrowAt_of_leftArrow`
-/

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open HigherFusion.BarResolution
open HigherFusion.SplitColimits (imageCell leftArrow cellEnd_segCell cellEnd_imageCell)
open HigherFusion.AdjunctionCells (one two segCell)
open Canon (MultiSimplex)

noncomputable section

namespace HigherFusion

variable {X : NUpleSimplicialSpace.{0} 3}

/-- The segment of the first letter is the left adjoint. -/
theorem segCell_eq_leftAdjoint :
    segCell 0 1 (by decide) = FreeAdjunctionCell.leftAdjoint :=
  FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)

/-- The image of the first letter is the value at the left adjoint. -/
theorem imageCell_segCell_eq_of_leftArrow (a : adjunctionShape ⟶ X) {c : (X.curry _⦋1⦌).Obj}
    (h : (a.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌) FreeAdjunctionCell.leftAdjoint =
      c) : imageCell a (segCell 0 1 (by decide)) = c :=
  (congrArg ((a.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌))
    segCell_eq_leftAdjoint).trans h

/-- **A left arrow with given ends names the objects of the adjunction.** -/
theorem ends_of_leftArrow_eq (a : adjunctionShape ⟶ X) {x y : X.Obj} {c : (X.curry _⦋1⦌).Obj}
    (hc : ∀ j, cellEnd X j c = objVertex X (![x, y] j) (op (zeroIndex 2)))
    (h : (a.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌) FreeAdjunctionCell.leftAdjoint =
      c) : objMap a one = x ∧ objMap a two = y :=
  have e : ∀ j, objVertex X (objMap a (![one, two, one, two, one] (![0, 1] j))) (op (zeroIndex 2)) =
      objVertex X (![x, y] j) (op (zeroIndex 2)) := fun j =>
    (cellEnd_imageCell a j (cellEnd_segCell 0 1 (by decide) j)).symm.trans
      ((congrArg (cellEnd X j) (imageCell_segCell_eq_of_leftArrow a h)).trans (hc j))
  ⟨eq_of_objVertex_eq (e 0), eq_of_objVertex_eq (e 1)⟩

/-- A cell of one letter from `1` to `2`, glued, is the left adjoint. -/
theorem glueModules_eq_segCell (w : MonadModulesCell 1 0) (h₀ : w.obj 0 = 1) (h₁ : w.obj 1 = 2)
    (l : w.len 0 0 1 (Fin.zero_le _) = 1) :
    (w.glueModules : FreeAdjunctionCell 1 0) = segCell 0 1 (by decide) := by
  refine FreeAdjunctionCell.ext_of_len_zero ?_ ?_
  · funext i
    fin_cases i <;> simp [MonadModulesCell.glueModules, MonadModulesCell.glueObj, h₀, h₁] <;> decide
  · intro i j h
    change (if w.IsIdle i j then 1 else w.len 0 i j h) = _
    fin_cases i <;> fin_cases j
    · exact (if_neg (by simp [MonadModulesCell.IsIdle, h₀])).trans ((w.len_self 0 0).trans rfl)
    · exact (if_neg (by simp [MonadModulesCell.IsIdle, h₀])).trans (l.trans rfl)
    · exact absurd h (by decide)
    · exact (if_pos (by simp [MonadModulesCell.IsIdle, h₁])).trans rfl

/-- The value of the module of an adjunction at a cell of one letter from `1` to `2` is the left
adjoint. -/
theorem cubeValue_moduleLeft (a : adjunctionShape ⟶ X)
    {v : rightModuleCells₂.obj (op (biIndex 1 0))}
    (h₀ : v.1.obj (0 : Fin 2) = 1) (h₁ : v.1.obj (1 : Fin 2) = 2)
    (hl : v.1.len 0 (0 : Fin 2) (1 : Fin 2) (Fin.zero_le _) = 1) :
    ((X.curry _⦋1⦌).map (fromZero (arrowIndex 0)).op).app (op ⦋0⦌)
        (cubeValue (S := rightModuleCells₂)
          ((truncation 2 1).map (rightModuleIncl ≫ moduleToAdjunction ≫ a)) v) =
      imageCell a (segCell 0 1 (by decide)) := by
  rw [cubeValue_truncation]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (((curryMap a).app (op ⦋1⦌)).naturality _) (op ⦋0⦌)) _).symm.trans (congrArg (imageCell a) ?_)
  have e : ∀ u : FreeAdjunctionCell 1 0, u.obj = (MonadModulesCell.glueModules v.1).obj →
      (∀ i j h, u.len 0 i j h = (MonadModulesCell.glueModules v.1).len 0 i j h) →
        u = segCell 0 1 (by decide) := fun u ho hl' =>
    (FreeAdjunctionCell.ext_of_len_zero ho hl').trans (glueModules_eq_segCell v.1 h₀ h₁ hl)
  exact e _ rfl fun _ _ _ => rfl

/-- **The row of the module arrow is the left arrow.** -/
theorem IsRow.eq_leftArrow {a : adjunctionShape ⟶ X}
    {μ : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X}
    (hμ : μ = (truncation 2 1).map (rightModuleIncl ≫ moduleToAdjunction ≫ a))
    {v : rightModuleCells₂.obj (op (biIndex 1 0))}
    (h₀ : v.1.obj (0 : Fin 2) = 1) (h₁ : v.1.obj (1 : Fin 2) = 2)
    (hl : v.1.len 0 (0 : Fin 2) (1 : Fin 2) (Fin.zero_le _) = 1)
    {x y : X.Obj} {l : (X.homSpace x y).Obj} (hA : IsRow μ (arrowsSpan x y) v l)
    (hu : objMap a one = x) (hz : objMap a two = y) : l = leftArrow a hu hz := by
  subst hμ
  have h := cellEnd_cubeValue _ (arrowsSpan x y) v hA.1
  refine (hA.eq_map_valueAt _).trans ((congrArg _ (valueAt_arrowsSpan _ v hA.1 h)).trans ?_)
  exact (map_arrowAt _ _ h).trans (arrowAt_congr (cubeValue_moduleLeft a h₀ h₁ hl) _ _)

/-- With a given left arrow the row of the module arrow is that arrow, with constant paths. -/
theorem IsRow.eq_arrowAt_of_leftArrow {a : adjunctionShape ⟶ X}
    {μ : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X}
    (hμ : μ = (truncation 2 1).map (rightModuleIncl ≫ moduleToAdjunction ≫ a))
    {v : rightModuleCells₂.obj (op (biIndex 1 0))}
    (h₀ : v.1.obj (0 : Fin 2) = 1) (h₁ : v.1.obj (1 : Fin 2) = 2)
    (hl : v.1.len 0 (0 : Fin 2) (1 : Fin 2) (Fin.zero_le _) = 1)
    {x y : X.Obj} {l : (X.homSpace x y).Obj} (hA : IsRow μ (arrowsSpan x y) v l)
    {c : (X.curry _⦋1⦌).Obj}
    (hc : ∀ j, cellEnd X j c = objVertex X (![x, y] j) (op (zeroIndex 2)))
    (h : (a.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌) FreeAdjunctionCell.leftAdjoint =
      c) : l = arrowAt c hc :=
  (hA.eq_leftArrow hμ h₀ h₁ hl (ends_of_leftArrow_eq a hc h).1
    (ends_of_leftArrow_eq a hc h).2).trans
      (arrowAt_congr (imageCell_segCell_eq_of_leftArrow a h) _ _)

/-- The face of the action witness opposite to its first vertex is such a cell. -/
theorem face_zero_of_witness {W : rightModuleCells₂.obj (op (biIndex 2 0))}
    (hW₁ : W.1.obj (1 : Fin 3) = 1) (hW₂ : W.1.obj (2 : Fin 3) = 2)
    (hl₁ : W.1.len 0 (1 : Fin 3) (2 : Fin 3) (by decide) = 1) :
    let v := rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 0) (𝟙 ⦋0⦌)).op W
    v.1.obj (0 : Fin 2) = 1 ∧ v.1.obj (1 : Fin 2) = 2 ∧
      v.1.len 0 (0 : Fin 2) (1 : Fin 2) (Fin.zero_le _) = 1 :=
  ⟨hW₁, hW₂, hl₁⟩

end HigherFusion

end
