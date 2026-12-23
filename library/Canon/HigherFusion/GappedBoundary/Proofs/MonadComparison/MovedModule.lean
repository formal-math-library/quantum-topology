/-
The right modules of an adjunction moved along an arrow or paired with an arrow.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.ModuleMonads
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.MovingPair
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.BarComposites

/-!
# Moved and paired modules of an adjunction

The right module of a strict adjunction, moved along an arrow out of the target or paired with an
arrow by a product unital at the source of that arrow, has the monad of the adjunction. Its
objects are the source and the new target, and cells relate its values to those of the module.

* `HigherFusion.exists_movedModule`
* `HigherFusion.exists_pairedModule_cells`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace
open HigherFusion.Condensation HigherFusion.BarResolution
open HigherFusion.AdjunctionCells (one two)
open Canon (MultiSimplex)

noncomputable section

namespace HigherFusion

variable {X : NUpleSimplicialSpace.{0} 3}

/-- Maps with the same monad have the same values at cells over `1`. -/
theorem cubeValue_eq_of_monad_eq {m m' : rightModuleShape ⟶ X}
    (h : monadToRightModule ≫ m' = monadToRightModule ≫ m) {a b : ℕ}
    (w : rightModuleCells₂.obj (op (biIndex a b))) (hw : ∀ i, w.1.obj i = 1) :
    cubeValue (S := rightModuleCells₂) ((truncation 2 1).map m') w =
      cubeValue (S := rightModuleCells₂) ((truncation 2 1).map m) w := by
  refine (cubeValue_truncation m' w).trans (Eq.trans ?_ (cubeValue_truncation m w).symm)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h _) (op ⦋0⦌))
    (⟨((moduleCells {0}ᶜ).map (nestInv a b).op w).1, fun _ => hw _⟩ :
      (moduleCells {1}).obj (op (cubeIndex a b (zeroIndex 1))))

/-- The target of the right module of an adjunction. -/
theorem targetObject_adjunction (a : adjunctionShape ⟶ X) :
    targetObject (by simp) (rightModuleIncl ≫ moduleToAdjunction ≫ a) = objMap a two :=
  congrArg ((a.app (op (zeroIndex 3))).app (op ⦋0⦌))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))

/-- A module with the monad of an adjunction lies over the source of the adjunction and the
target of the module. -/
theorem isOver_objectsOf_of_monad_eq (a : adjunctionShape ⟶ X) (m : rightModuleShape ⟶ X)
    (h : monadToRightModule ≫ m = monadToRightModule ≫ rightModuleIncl ≫ moduleToAdjunction ≫ a)
    {s : X.Obj} (hs : targetObject (by simp) m = s) (W : rightModuleCells₂.obj (op (biIndex 2 0)))
    (hW₀ : W.1.obj (0 : Fin 3) = 1) (hW₂ : W.1.obj (2 : Fin 3) = 2)
    (v : rightModuleCells₂.obj (op (biIndex 0 0))) :
    IsOver (S := rightModuleCells₂) ((truncation 2 1).map m)
      (fun _ => objectsOf (objMap a one) s v) v := by
  let at' (j : Fin 3) : rightModuleCells₂.obj (op (biIndex 0 0)) :=
    rightModuleCells₂.map
      (biHom (K := biIndex 2 0) (SimplexCategory.const ⦋0⦌ ⦋2⦌ j) (𝟙 ⦋0⦌)).op W
  have hv : (gridOf (at' 0)).obj 0 = 1 := hW₀
  refine isOver_objectsOf _ (v₁ := at' 0) (v₂ := at' 2) hW₀ hW₂
    ((objectAt_eq_of_monad_eq h hv).trans ?_) ((objectAt_truncation_of_two m _ hW₂).trans hs) v
  let μ : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X :=
    (truncation 2 1).map (rightModuleIncl ≫ moduleToAdjunction ≫ a)
  refine (congrFun ((isOver_objectAt μ (at' 0)).objects_eq
    (isOver_objectsOf_adjunction a (at' 0))) 0).trans (if_neg ?_)
  rw [hv]; decide

/-- **The module of an adjunction moved along an arrow out of its target.** -/
theorem exists_movedModule (fX : Canon.IsInjectivelyFibrant X) (hX : IsCompleteNFoldSegal X)
    (a : adjunctionShape ⟶ X) {s : X.Obj} (c : (X.curry _⦋1⦌).Obj)
    (hc : ∀ j, cellEnd X j c = objVertex X (![objMap a two, s] j) (op (zeroIndex 2)))
    (W : rightModuleCells₂.obj (op (biIndex 2 0))) (w : rightModuleCells₂.obj (op (biIndex 1 1)))
    (hW₀ : W.1.obj (0 : Fin 3) = 1) (hW₁ : W.1.obj (1 : Fin 3) = 1) (hW₂ : W.1.obj (2 : Fin 3) = 2)
    (e₀ : rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w =
      rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 1) (𝟙 ⦋0⦌)).op W)
    (e₁ : rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w =
      rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 0) (𝟙 ⦋0⦌)).op W) :
    ∃ (m' : rightModuleShape ⟶ X)
      (μ ν : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X)
      (C : MovingCells μ ν W w (objMap a two) s),
      μ = (truncation 2 1).map (rightModuleIncl ≫ moduleToAdjunction ≫ a) ∧
      ν = (truncation 2 1).map m' ∧ monadToRightModule ≫ m' = monadToAdjunction ≫ a ∧
      (∀ v, IsOver μ (fun _ => objectsOf (objMap a one) (objMap a two) v) v) ∧
      (∀ v, IsOver ν (fun _ => objectsOf (objMap a one) s v) v) ∧ C.arrow = c ∧
      cubeValue μ (rightModuleCells₂.map
          (biHom (K := biIndex 2 0) (SimplexCategory.δ 2) (𝟙 ⦋0⦌)).op W) =
        cubeValue ν (rightModuleCells₂.map
          (biHom (K := biIndex 2 0) (SimplexCategory.δ 2) (𝟙 ⦋0⦌)).op W) := by
  let m := rightModuleIncl ≫ moduleToAdjunction ≫ a
  have hm : monadToRightModule ≫ m = monadToAdjunction ≫ a := by
    rw [← monadToRightModule_moduleToAdjunction, Category.assoc, Category.assoc]
  have ht := targetObject_adjunction a
  obtain ⟨Q, hQ, hQc⟩ := SplitColimits.exists_sliceMap_of_cell fX hX.1.1 (G := m) (r := s)
    (h₂ := by simp) c fun j => (hc j).trans (by rw [ht])
  obtain ⟨C, hC⟩ := nonempty_movingCells_moduleMap m Q hQ W w hW₀ hW₁ hW₂ e₀ e₁
  have hmon := monadToRightModule_moduleMap m Q hQ
  refine ⟨moduleMap Q hQ, _, _, { C with cellEnd_arrow := fun j => ?_ }, rfl, rfl,
    hmon.trans hm, isOver_objectsOf_adjunction a,
    isOver_objectsOf_of_monad_eq a _ hmon (targetObject_moduleMap Q hQ) W hW₀ hW₂,
    hC.trans hQc, (cubeValue_eq_of_monad_eq hmon _ fun i => ?_).symm⟩
  · rw [hC, hQc]
    exact hc j
  · fin_cases i
    exacts [hW₀, hW₁]

/-- The source of the left adjoint. -/
theorem sourceMap_leftAdjoint (a : adjunctionShape ⟶ X) :
    (CobordismProgram.sourceMap X).app (op ⦋0⦌)
        ((a.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌)
          FreeAdjunctionCell.leftAdjoint) = objMap a one :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (a.naturality _) (op ⦋0⦌)) _).symm.trans
    (congrArg ((a.app (op (zeroIndex 3))).app (op ⦋0⦌))
      (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)))

/-- **The module of an adjunction paired with the left arrow of a second one** by a product that
is unital at the source of the second. -/
theorem exists_pairedModule_cells (G : X ⊗ X ⟶ X) (aL av : adjunctionShape ⟶ X)
    (hG : lift (𝟙 X) (toPointShape X ≫ pointMap X (objMap av one)) ≫ G = 𝟙 X)
    (W : rightModuleCells₂.obj (op (biIndex 2 0))) (w : rightModuleCells₂.obj (op (biIndex 1 1)))
    (hW₀ : W.1.obj (0 : Fin 3) = 1) (hW₁ : W.1.obj (1 : Fin 3) = 1) (hW₂ : W.1.obj (2 : Fin 3) = 2)
    (e₀ : rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w =
      rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 1) (𝟙 ⦋0⦌)).op W)
    (e₁ : rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w =
      rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 0) (𝟙 ⦋0⦌)).op W) :
    let m₁ : rightModuleShape ⟶ X := lift (rightModuleIncl ≫ moduleToAdjunction ≫ aL)
      (collapseModule ((av.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌)
        FreeAdjunctionCell.leftAdjoint)) ≫ G
    ∃ (μ ρ : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X)
      (_ : MovingCells μ ρ W w (objMap aL two) (targetObject (by simp) m₁)),
      μ = (truncation 2 1).map (rightModuleIncl ≫ moduleToAdjunction ≫ aL) ∧
      ρ = (truncation 2 1).map m₁ ∧ monadToRightModule ≫ m₁ = monadToAdjunction ≫ aL ∧
      (∀ v, IsOver μ (fun _ => objectsOf (objMap aL one) (objMap aL two) v) v) ∧
      (∀ v, IsOver ρ (fun _ => objectsOf (objMap aL one) (targetObject (by simp) m₁) v) v) ∧
      cubeValue μ (rightModuleCells₂.map
          (biHom (K := biIndex 2 0) (SimplexCategory.δ 2) (𝟙 ⦋0⦌)).op W) =
        cubeValue ρ (rightModuleCells₂.map
          (biHom (K := biIndex 2 0) (SimplexCategory.δ 2) (𝟙 ⦋0⦌)).op W) := by
  intro m₁
  let m := rightModuleIncl ≫ moduleToAdjunction ≫ aL
  have hm : monadToRightModule ≫ m = monadToAdjunction ≫ aL := by
    rw [← monadToRightModule_moduleToAdjunction, Category.assoc, Category.assoc]
  have hmon : monadToRightModule ≫ m₁ = monadToRightModule ≫ m :=
    monadToRightModule_pair m hG _ (sourceMap_leftAdjoint av)
  obtain ⟨C⟩ := nonempty_movingCells_pair m G ((av.app (op (CobordismProgram.arrowIndex 2))).app
    (op ⦋0⦌) FreeAdjunctionCell.leftAdjoint) W w hW₀ hW₁ hW₂ e₀ e₁
  rw [sourceMap_leftAdjoint, lift_collapseModule_unit m hG, targetObject_adjunction] at C
  refine ⟨_, _, C, rfl, rfl, hmon.trans hm,
    isOver_objectsOf_adjunction aL, isOver_objectsOf_of_monad_eq aL m₁ hmon rfl W hW₀ hW₂,
    (cubeValue_eq_of_monad_eq hmon _ fun i => ?_).symm⟩
  fin_cases i
  exacts [hW₀, hW₁]

end HigherFusion

end
