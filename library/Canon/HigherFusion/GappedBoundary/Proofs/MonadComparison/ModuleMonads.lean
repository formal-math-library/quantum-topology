import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.AdjunctionArrows
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.ModuleActionCells
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.PairedModule

/-!
# The monads and the objects of moved and paired modules

A module moved by a map of slices keeps its monad. Under a product with a strict right unit so
does a module paired with an arrow out of the unit, and the module paired with the unit itself is
unchanged. Strict modules with one monad have one object at `1`, and the module of an adjunction
lies over the objects of the adjunction.

## Main results

* `HigherFusion.monadToRightModule_moduleMap`, `HigherFusion.monadToRightModule_pair`.
* `HigherFusion.lift_collapseModule_unit`: pairing with the unit changes nothing.
* `HigherFusion.objectAt_eq_of_monad_eq`, `HigherFusion.isOver_objectsOf_adjunction`.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace
open HigherFusion.Condensation HigherFusion.BarResolution HigherFusion.CellElements

noncomputable section

namespace HigherFusion

variable {X : NUpleSimplicialSpace.{0} 3} (m : rightModuleShape ⟶ X)

/-- A module moved by a map of slices keeps its monad. -/
theorem monadToRightModule_moduleMap {r : (X.obj (op fun _ => ⦋0⦌)) _⦋0⦌}
    (Q : slice X (targetObject (by simp) m) ⟶ slice X r)
    (hQ : Q ≫ sliceProj X r = sliceProj X _) :
    monadToRightModule ≫ moduleMap Q hQ = monadToRightModule ≫ m :=
  moduleSubShapeIncl_moduleMap Q hQ (by simp) (by decide)

section Unital

variable {G : X ⊗ X ⟶ X} {u : X.Obj}
  (hG : lift (𝟙 X) (toPointShape X ≫ pointMap X u) ≫ G = 𝟙 X)

include hG in
/-- A map paired with the constant at a right unit is the map. -/
theorem lift_const_comp_of_rightUnital {S : NUpleSimplicialSpace.{0} 3} (f : S ⟶ X) :
    lift f (toPointShape S ≫ pointMap X u) ≫ G = f := by
  have e : f ≫ toPointShape X = toPointShape S :=
    NatTrans.ext (funext fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  calc lift f (toPointShape S ≫ pointMap X u) ≫ G
      = (f ≫ lift (𝟙 X) (toPointShape X ≫ pointMap X u)) ≫ G := by
        rw [comp_lift, Category.comp_id, ← Category.assoc, e]
    _ = f := by rw [Category.assoc, hG, Category.comp_id]

include hG in
/-- A module paired with an arrow out of a right unit keeps its monad. -/
theorem monadToRightModule_pair (v : (X.obj (op (CobordismProgram.arrowIndex 2))) _⦋0⦌)
    (hv : (CobordismProgram.sourceMap X).app (op ⦋0⦌) v = u) :
    monadToRightModule ≫ lift m (collapseModule v) ≫ G = monadToRightModule ≫ m := by
  subst hv
  rw [← Category.assoc, comp_lift, monadToRightModule_collapseModule]
  exact lift_const_comp_of_rightUnital hG _

/-- The module of a degenerate arrow is constant. -/
theorem collapseModule_degenerate :
    collapseModule ((X.map (toZero (CobordismProgram.arrowIndex 2)).op).app (op ⦋0⦌) u) =
      toPointShape rightModuleShape ≫ pointMap X u := by
  refine BarResolution.discreteShape_hom_ext fun K w => ?_
  change (X.obj K).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _ =
    (SSet.stdSimplex.isTerminalObj₀.from (rightModuleShape.obj K) ≫
      SSet.const ((X.map (toZero K.unop).op).app (op ⦋0⦌) u)).app (op ⦋0⦌) w
  rw [SSet.comp_const, show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from
    Quiver.Hom.unop_inj (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _), (X.obj K).map_id]
  exact (act_comp X _ _ u).trans
    ((congrArg (act X · u) (hom_zeroIndex_ext _ _)).trans (SSet.yonedaEquiv_const _).symm)

include hG in
/-- A module paired with a right unit is the module. -/
theorem lift_collapseModule_unit :
    lift m (collapseModule
      ((X.map (toZero (CobordismProgram.arrowIndex 2)).op).app (op ⦋0⦌) u)) ≫ G = m := by
  rw [collapseModule_degenerate]
  exact lift_const_comp_of_rightUnital hG m

end Unital

/-- The object of a strict module at a cell, as a value on objects. -/
theorem objectAt_truncation (v : rightModuleCells₂.obj (op (biIndex 0 0))) :
    objectAt ((truncation 2 1).map m) v = (m.app (op (zeroIndex 3))).app (op ⦋0⦌)
      ((moduleCells {0}ᶜ).map (fromZero (cubeIndex 0 0 (zeroIndex 1))).op
        ((moduleCells {0}ᶜ).map (nestInv 0 0).op v)) :=
  (congrArg ((X.map (fromZero _).op).app (op ⦋0⦌)) (cubeValue_truncation m v)).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (m.naturality (fromZero _).op) (op ⦋0⦌))
      _).symm

/-- Strict modules with one monad have one object at `1`. -/
theorem objectAt_eq_of_monad_eq {m m' : rightModuleShape ⟶ X}
    (h : monadToRightModule ≫ m = monadToRightModule ≫ m')
    {v : rightModuleCells₂.obj (op (biIndex 0 0))} (hv : (gridOf v).obj 0 = 1) :
    objectAt ((truncation 2 1).map m) v = objectAt ((truncation 2 1).map m') v := by
  rw [objectAt_truncation, objectAt_truncation]
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app h (op (zeroIndex 3))) (op ⦋0⦌))
    (⟨((moduleCells {0}ᶜ).map (fromZero (cubeIndex 0 0 (zeroIndex 1))).op
      ((moduleCells {0}ᶜ).map (nestInv 0 0).op v)).1, fun i =>
        (congrArg v.1.obj (Subsingleton.elim (α := Fin 1) _ _)).trans hv⟩ :
      (moduleCells {1}).obj (op (zeroIndex 3)))

open AdjunctionCells in
/-- The module of an adjunction lies over the two objects of the adjunction. -/
theorem isOver_objectsOf_adjunction (a : adjunctionShape ⟶ X)
    (v : rightModuleCells₂.obj (op (biIndex 0 0))) :
    IsOver (S := rightModuleCells₂)
      ((truncation 2 1).map (rightModuleIncl ≫ moduleToAdjunction ≫ a))
      (fun _ => objectsOf (objMap a one) (objMap a two) v) v := by
  have e : objectsOf (objMap a one) (objMap a two) v =
      objectAt ((truncation 2 1).map (rightModuleIncl ≫ moduleToAdjunction ≫ a)) v := by
    rcases gridOf_obj_eq_one_or_two v 0 with h | h
    · rw [objectsOf, if_neg (by rw [h]; decide), objectAt_truncation]
      let c := (moduleCells {0}ᶜ).map (fromZero (cubeIndex 0 0 (zeroIndex 1))).op
        ((moduleCells {0}ᶜ).map (nestInv 0 0).op v)
      have hc : ∀ i, c.1.obj i = 1 := fun i =>
        (congrArg v.1.obj (Subsingleton.elim (α := Fin 1) _ _)).trans h
      refine congrArg ((a.app (op (zeroIndex 3))).app (op ⦋0⦌)) (Eq.symm ?_)
      refine (MonadModulesCell.glueModules_of_forall_eq_one c.1 hc).trans
        (FreeAdjunctionCell.ext_of_forall (fun i => (hc i).trans ?_) (fun r i j hij => ?_)
          fun r s hrs i j hij x y e => ?_)
      · fin_cases i; rfl
      · obtain rfl : i = j := Subsingleton.elim (α := Fin 1) _ _
        refine (c.1.len_self r i).trans ?_
        fin_cases i; fin_cases r; rfl
      · obtain rfl : i = j := Subsingleton.elim (α := Fin 1) _ _
        exact absurd x.isLt (by simp [MonadModulesCell.ofMonad, c.1.len_self])
    · rw [objectsOf, if_pos h, objectAt_truncation_of_two _ v h]
      refine congrArg ((a.app (op (zeroIndex 3))).app (op ⦋0⦌)) (Eq.symm ?_)
      exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)
  rw [e]
  exact isOver_objectAt _ v

end HigherFusion

end
