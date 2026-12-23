import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.ModuleMap
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.ModuleBijection
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.MovingModuleMap

/-!
# The cells at the action of a right module

The witness of a letter followed by the module and the action on it, the cells of one letter, and
the two objects of a module.

## Main definitions

* `HigherFusion.objectAt`: the object of a module at a cell with no segment.
* `HigherFusion.objectsOf`: the object `x` at `1`, `y` at `2`.

## Main results

* `HigherFusion.exists_actionCells`
* `HigherFusion.eq_face_of_len_eq_one`
* `HigherFusion.isOver_objectsOf`
-/

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open HigherFusion.BarResolution HigherFusion.CellElements
open Canon (MultiSimplex)

noncomputable section

namespace HigherFusion

/-- **The witness of a letter followed by the module, and the action on it.** -/
theorem exists_actionCells :
    ∃ (W : rightModuleCells₂.obj (op (biIndex 2 0))) (w : rightModuleCells₂.obj (op (biIndex 1 1))),
      W.1.obj (0 : Fin 3) = 1 ∧ W.1.obj (1 : Fin 3) = 1 ∧ W.1.obj (2 : Fin 3) = 2 ∧
      W.1.len 0 (0 : Fin 3) (1 : Fin 3) (Fin.zero_le _) = 1 ∧
      W.1.len 0 (1 : Fin 3) (2 : Fin 3) (by decide) = 1 ∧ HasShape w 2 1 0 ∧
      rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w =
        rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 1) (𝟙 ⦋0⦌)).op W ∧
      rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w =
        rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 0) (𝟙 ⦋0⦌)).op W := by
  obtain ⟨G, hG, hl, -⟩ := exists_grid_of_data (a := 2) (b := 0) (![1, 1, 2] : Fin 3 → Fin 3)
    (by decide) (by decide) (fun _ _ => 1) (fun _ _ _ _ => Nat.one_pos)
    (fun i _ h => absurd h (by revert i; decide)) (fun _ r => r.elim0) (fun _ r => r.elim0)
    (fun _ r => r.elim0) (fun _ r => r.elim0) fun _ r => r.elim0
  let W : rightModuleCells₂.obj (op (biIndex 2 0)) :=
    ⟨G, fun i => (congrFun hG i).trans_ne ((by decide : ∀ i, ![(1 : Fin 3), 1, 2] i ≠ 0) i)⟩
  obtain ⟨w, w₀, w₁, l₀, l₁⟩ := exists_step_toOne (o := 2) (by decide) 2 fun _ => two_pos
  have hs : Shaped (𝟙 rightModuleCells₂) w 2 1 0 := shaped_mk w₀ w₁ l₀ l₁
  refine ⟨W, w, congrFun hG 0, congrFun hG 1, congrFun hG 2, hl 0 0, hl 0 1, hs,
    eq_of_row (funext fun i => ?_) fun i => ?_, eq_of_row (funext fun i => ?_) fun i => ?_⟩
  · fin_cases i
    exacts [w₀.trans (congrFun hG 0).symm, w₁.trans (congrFun hG 2).symm]
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    refine l₀.trans (Eq.trans ?_ (G.len_add 0 0 1 2 (Fin.zero_le _) (by decide)))
    exact (congrArg₂ (· + ·) (hl 0 0) (hl 0 1)).symm
  · fin_cases i
    exacts [w₀.trans (congrFun hG 1).symm, w₁.trans (congrFun hG 2).symm]
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact l₁.trans (hl 0 1).symm

/-- The objects of a cell of the right module are `1` or `2`. -/
theorem gridOf_obj_eq_one_or_two {a b : ℕ} (w : rightModuleCells₂.obj (op (biIndex a b)))
    (i : Fin (a + 1)) : (gridOf w).obj i = 1 ∨ (gridOf w).obj i = 2 := by
  have h := gridOf_obj_ne_zero w i
  revert h
  generalize (gridOf w).obj i = o
  revert o
  decide

/-- **A cell of one letter is the letter or the module arrow of the witness.** -/
theorem eq_face_of_len_eq_one {W : rightModuleCells₂.obj (op (biIndex 2 0))}
    (hW₀ : W.1.obj (0 : Fin 3) = 1) (hW₁ : W.1.obj (1 : Fin 3) = 1) (hW₂ : W.1.obj (2 : Fin 3) = 2)
    (hl₀ : W.1.len 0 (0 : Fin 3) (1 : Fin 3) (Fin.zero_le _) = 1)
    (hl₁ : W.1.len 0 (1 : Fin 3) (2 : Fin 3) (by decide) = 1)
    (v : rightModuleCells₂.obj (op (biIndex 1 0)))
    (hv : v.1.len 0 0 (Fin.last _) (Fin.zero_le _) = 1) :
    v = rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 2) (𝟙 ⦋0⦌)).op W ∨
      v = rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 0) (𝟙 ⦋0⦌)).op W := by
  have h₀ : (gridOf v).obj 0 = 1 := by
    refine (gridOf_obj_eq_one_or_two v 0).resolve_right fun h => ?_
    have hidle := (gridOf v).len_idle 0 0 1 (Fin.zero_le _) (by rw [h]; decide)
      (h.trans (le_antisymm (h.symm.le.trans ((gridOf v).obj_monotone (Fin.zero_le _)))
        (Fin.le_last _)))
    exact absurd (hv.symm.trans hidle) Nat.one_ne_zero
  rcases gridOf_obj_eq_one_or_two v 1 with h₁ | h₁
  · refine Or.inl (eq_of_row (funext fun i => ?_) fun i => ?_)
    · fin_cases i
      exacts [h₀.trans hW₀.symm, h₁.trans hW₁.symm]
    · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact hv.trans hl₀.symm
  · refine Or.inr (eq_of_row (funext fun i => ?_) fun i => ?_)
    · fin_cases i
      exacts [h₀.trans hW₁.symm, h₁.trans hW₂.symm]
    · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact hv.trans hl₁.symm

/-- Cells with no segment and equal objects are equal. -/
theorem eq_of_object {v v' : rightModuleCells₂.obj (op (biIndex 0 0))}
    (h : (gridOf v).obj 0 = (gridOf v').obj 0) : v = v' :=
  cell_eq_of_obj_eq rfl (funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact h)

variable {X : NUpleSimplicialSpace.{0} 3}

/-- The object of a map of the cells at a cell with no segment. -/
def objectAt (μ : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X)
    (v : rightModuleCells₂.obj (op (biIndex 0 0))) : X.Obj :=
  (X.map (fromZero (cubeIndex 0 0 (zeroIndex 1))).op).app (op ⦋0⦌) (cubeValue μ v)

/-- A cell with no segment lies over its object. -/
theorem isOver_objectAt (μ : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X)
    (v : rightModuleCells₂.obj (op (biIndex 0 0))) : IsOver μ (fun _ => objectAt μ v) v := by
  intro j
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  have e : toZero (cubeIndex 0 0 (zeroIndex 1)) ≫ fromZero (cubeIndex 0 0 (zeroIndex 1)) = 𝟙 _ :=
    funext fun i => by fin_cases i <;> exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
  refine Eq.trans ?_ (congrArg ((μ.app (op (biIndex 0 0))).app (op ⦋0⦌))
    (congrArg (fun t => rightModuleCells₂.map (Quiver.Hom.op t) v)
      (funext fun i => by fin_cases i <;> exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _ :
        biHom (K := biIndex 0 0) (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌) = 𝟙 _))).symm
  refine Eq.trans (congrArg ((nestedMap X 0 0).app (op ⦋0⦌)) ?_)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (unnestedMap_nestedMap X 0 0) (op ⦋0⦌))
      ((μ.app (op (biIndex 0 0))).app (op ⦋0⦌) v)).trans
        (congrArg ((μ.app (op (biIndex 0 0))).app (op ⦋0⦌))
          (ConcreteCategory.congr_hom (rightModuleCells₂.map_id _) v).symm))
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ _) (op ⦋0⦌))
    (cubeValue μ v)).symm.trans ((congrArg (fun t => (X.map (Quiver.Hom.op t)).app (op ⦋0⦌)
      (cubeValue μ v)) e).trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app (X.map_id _) (op ⦋0⦌)) (cubeValue μ v)))

/-- The object of a strict module at a cell with object `2` is its target. -/
theorem objectAt_truncation_of_two (m : rightModuleShape ⟶ X)
    (v : rightModuleCells₂.obj (op (biIndex 0 0))) (h : (gridOf v).obj 0 = 2) :
    objectAt ((truncation 2 1).map m) v =
      targetObject (by simp) m := by
  refine (congrArg ((X.map (fromZero _).op).app (op ⦋0⦌)) (cubeValue_truncation m v)).trans
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (m.naturality (fromZero _).op) (op ⦋0⦌))
      _).symm.trans (congrArg ((m.app (op (zeroIndex 3))).app (op ⦋0⦌)) (Subtype.ext ?_)))
  exact (MonadModulesCell.eq_restrict_rightTarget _ fun _ => h).trans
    (MonadModulesCell.eq_restrict_rightTarget MonadModulesCell.rightTarget fun _ => rfl).symm

/-- The object `y` at `2` and `x` elsewhere. -/
def objectsOf (x y : X.Obj) (v : rightModuleCells₂.obj (op (biIndex 0 0))) : X.Obj :=
  if (gridOf v).obj 0 = 2 then y else x

/-- **The objects of a module.** A map of the cells with object `x` at a cell over `1` and `y` at
one over `2` has every cell over `objectsOf x y` of its vertices. -/
theorem isOver_objectsOf (μ : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X) {x y : X.Obj}
    {v₁ v₂ : rightModuleCells₂.obj (op (biIndex 0 0))} (h₁ : (gridOf v₁).obj 0 = 1)
    (h₂ : (gridOf v₂).obj 0 = 2) (hx : objectAt μ v₁ = x) (hy : objectAt μ v₂ = y)
    (v : rightModuleCells₂.obj (op (biIndex 0 0))) :
    IsOver μ (fun _ => objectsOf x y v) v := by
  have e : objectsOf x y v = objectAt μ v := by
    rcases gridOf_obj_eq_one_or_two v 0 with h | h
    · rw [objectsOf, if_neg (by rw [h]; decide), eq_of_object (h.trans h₁.symm), hx]
    · rw [objectsOf, if_pos h, eq_of_object (h.trans h₂.symm), hy]
  rw [e]
  exact isOver_objectAt μ v

/-- A cell lies over `objectsOf x y` of its objects. -/
theorem isOver_of_objectsOf {μ : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X}
    {x y : X.Obj} (hμ : ∀ v, IsOver μ (fun _ => objectsOf x y v) v) {a b : ℕ}
    (w : rightModuleCells₂.obj (op (biIndex a b))) {o : Fin (a + 1) → X.Obj}
    (ho : ∀ i, o i = if (gridOf w).obj i = 2 then y else x) : IsOver μ o w :=
  (congrArg (IsOver μ · w) (funext fun i => (ho i).symm)).mp (isOver_objects hμ w)

end HigherFusion

end
