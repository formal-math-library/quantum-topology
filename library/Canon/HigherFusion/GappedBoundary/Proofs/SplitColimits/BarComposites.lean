/-
The two diagrams of composition witnesses of a bar diagram of two adjunctions.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.SliceMap
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.RowPaths
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.AdjunctionPoints
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.CutLevels
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.DiagramSpace
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.MovedComposite

/-!
# The witnesses over the bar diagram

In an injectively fibrant 3-fold Segal space let two strict adjunctions `aL`, `aP` have one monad.
The bar diagram of the left module of the first and the right module of the second has two
diagrams of composition witnesses: with the right adjoint of the second, composed to a
restriction of the split diagram of the first, and with any other arrow out of the same object,
composed to the bar diagram of modules with the same monad and left module.

## Main results

* `HigherFusion.SplitColimits.hasVertices_levels`
* `HigherFusion.SplitColimits.arrowAt_rightValue`
* `HigherFusion.SplitColimits.exists_cell_of_arrow`
* `HigherFusion.SplitColimits.exists_moved_witness`
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open HigherCat.NUpleSimplicialSpace
open HigherFusion.Condensation HigherFusion.BarResolution

namespace HigherFusion.SplitColimits

open AdjunctionCells (one two)

variable {B : NUpleSimplicialSpace.{0} 3}

/-- The ends of the constant diagram at an arrow. -/
theorem hasEnds_pointMap {x y : B.Obj} (v : (B.curry _⦋1⦌).Obj)
    (hv : ∀ j, cellEnd B j v = objVertex B (![x, y] j) (op (zeroIndex 2))) :
    HasEnds (pointMap (B.curry _⦋1⦌) v) x y := by
  have key : ∀ j : Fin 2, pointMap (B.curry _⦋1⦌) v ≫
      B.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op =
        toPointShape _ ≫ B.objPoint (![x, y] j) := fun j => by
    refine (constPoint_eq_pointMap _).trans ((congrArg (pointMap _) ?_).trans
      (constPoint_eq_pointMap _).symm)
    refine Eq.trans ?_ ((hv j).trans ?_)
    · refine (SSet.yonedaEquiv_comp _ _).trans (congrArg _ ?_)
      refine (SSet.yonedaEquiv_const _).trans ?_
      rw [toZero_zeroIndex, op_id, (B.curry _⦋1⦌).map_id]
      rfl
    · exact (congrArg SSet.yonedaEquiv ((congrArg (· ≫ _)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans (Category.id_comp _))).symm
  exact hasEnds_iff.2 ⟨key 0, key 1⟩

/-- The lift of the constant diagram at an arrow is constant at the arrow with constant paths. -/
theorem arrowsLift_constant {x y : B.Obj} {W : NUpleSimplicialSpace.{0} 2} (v : (B.curry _⦋1⦌).Obj)
    (hv : ∀ j, cellEnd B j v = objVertex B (![x, y] j) (op (zeroIndex 2)))
    (h : HasEnds (toPointShape W ≫ pointMap (B.curry _⦋1⦌) v) x y) :
    coherentNat.ofNatTrans (arrowsLift _ h) =
      constDiagram W (B.homSpace x y) (arrowAt v hv) := by
  refine congrArg coherentNat.ofNatTrans (Eq.trans (comp_arrowsLift (toPointShape W) _
    (hasEnds_pointMap v hv)).symm ?_)
  refine congrArg (toPointShape W ≫ ·) ((constPoint_eq_pointMap _).trans (congrArg (pointMap _) ?_))
  refine congrArg SSet.yonedaEquiv (hoPullback.lift_congr
    (NatTrans.congr_app (hasEnds_pointMap v hv) _) ?_
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  refine SSet.yonedaEquiv.injective ?_
  refine (SSet.yonedaEquiv_const _).trans ?_
  rw [toZero_zeroIndex, op_id, (B.curry _⦋1⦌).map_id, Equiv.apply_symm_apply]
  rfl

/-- The right adjoint of a strict adjunction, as a cell. -/
abbrev rightValue (a : adjunctionShape ⟶ B) : (B.curry _⦋1⦌).Obj :=
  (a.app (arrowIndexFunctor.obj (op (zeroIndex 2)))).app (op ⦋0⦌)
    FreeAdjunctionCell.rightAdjoint

/-- The ends of the right adjoint in the walking adjunction. -/
theorem cellEnd_rightAdjoint (j : Fin 2) :
    cellEnd adjunctionShape j (rightValue (𝟙 adjunctionShape)) =
      objVertex adjunctionShape (![two, one] j) (op (zeroIndex 2)) := by
  refine Eq.trans ?_ (SSet.yonedaEquiv_const _).symm
  fin_cases j <;>
    exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)

/-- The ends of the right adjoint of a strict adjunction. -/
theorem cellEnd_rightValue (a : adjunctionShape ⟶ B) (j : Fin 2) :
    cellEnd B j (rightValue a) =
      objVertex B (![objMap a two, objMap a one] j) (op (zeroIndex 2)) := by
  have h := congrArg (fun v => (a.app _).app (op ⦋0⦌) v) (cellEnd_rightAdjoint j)
  refine ((ConcreteCategory.congr_hom (NatTrans.congr_app (a.naturality ((consFunctor 2).map
    ((SimplexCategory.const ⦋0⦌ ⦋1⦌ j, 𝟙 (zeroIndex 2)) :
      ((⦋0⦌, zeroIndex 2) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶
        (⦋1⦌, zeroIndex 2))).op) (op ⦋0⦌)) _).symm.trans h).trans ?_
  refine Eq.trans (congrArg _ (SSet.yonedaEquiv_const _)) ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (a.naturality (toZero _).op) (op ⦋0⦌))
    _).trans (Eq.trans ?_ (SSet.yonedaEquiv_const _).symm)
  fin_cases j <;> rfl

/-- Every arrow has a cell with its ends in its class. -/
theorem exists_cell_of_arrow (hB : Canon.IsInjectivelyFibrant B) {x y : B.Obj}
    (R : (B.homSpace x y).Obj) :
    ∃ (v : (B.curry _⦋1⦌).Obj)
      (hv : ∀ j, cellEnd B j v = objVertex B (![x, y] j) (op (zeroIndex 2))),
      SSet.π₀.mk (arrowAt v hv) = SSet.π₀.mk R := by
  let k : (Fin 2 → SimplexCategory)ᵒᵖ := op (zeroIndex 2)
  have := fibration_endsAt (X := B) k hB
  have sq : IsPullback (pullback.fst (endsAt (X := B) k) (HigherFusion.endsPoint k x y))
      (pullback.snd _ _)
      (endsAt (X := B) k) (HigherFusion.endsPoint k x y) := IsPullback.of_hasPullback _ _
  obtain ⟨c, hc⟩ := (isWeakEquivalence_hoPullback_lift_of_fibration_fst sq).bijective_mapπ₀.2
    (SSet.π₀.mk R)
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨ζ, rfl⟩ := SSet.yonedaEquiv.surjective p
  have e : (ζ ≫ pullback.fst _ _) ≫ endsAt (X := B) k = HigherFusion.endsPoint k x y := by
    rw [Category.assoc, pullback.condition, ← Category.assoc,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (ζ ≫ pullback.snd _ _) (𝟙 _), Category.id_comp]
  let v : (B.curry _⦋1⦌).Obj := SSet.yonedaEquiv (ζ ≫ pullback.fst _ _)
  have hv : ∀ j, cellEnd B j v = objVertex B (![x, y] j) k := fun j => by
    have e₀ := congrArg (fun t => SSet.yonedaEquiv (t ≫ CartesianMonoidalCategory.fst _ _)) e
    have e₁ := congrArg (fun t => SSet.yonedaEquiv (t ≫ CartesianMonoidalCategory.snd _ _)) e
    fin_cases j
    · exact (SSet.yonedaEquiv_comp _ _).symm.trans e₀
    · exact (SSet.yonedaEquiv_comp _ _).symm.trans e₁
  refine ⟨v, hv, Eq.trans (congrArg SSet.π₀.mk ?_) hc⟩
  refine Eq.trans (congrArg SSet.yonedaEquiv ?_) (SSet.yonedaEquiv_comp ζ _)
  exact (hoPullback.lift_congr _ (Equiv.symm_apply_apply _ _)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).trans (hoPullback.comp_lift _ ζ).symm

/-- A cell between two objects is the arrow of a map of slices. -/
theorem exists_sliceMap_of_cell (hB : Canon.IsInjectivelyFibrant B)
    (hS : HigherCat.IsNUpleSegal (n := 3) B) {S : Set (Fin 3)} {h₂ : (2 : Fin 3) ∈ S}
    {G : moduleSubShape S ⟶ B} {r : B.Obj} (v : (B.curry _⦋1⦌).Obj)
    (hv : ∀ j, cellEnd B j v = objVertex B (![targetObject h₂ G, r] j) (op (zeroIndex 2))) :
    ∃ Q : slice B (targetObject h₂ G) ⟶ slice B r,
      Q ≫ sliceProj B r = sliceProj B (targetObject h₂ G) ∧ pointArrow Q = v := by
  let p : B.Obj := targetObject h₂ G
  let L : Fin 3 → SimplexCategory := fun _ => ⦋0⦌
  let φ : shiftFirst.obj L ⟶ (consFunctor 2).obj (⦋1⦌, zeroIndex 2) :=
    Fin.cases (𝟙 (⦋1⦌ : SimplexCategory)) fun _ => 𝟙 _
  -- a vertex of the cell, read at any index
  have hend : ∀ (j : Fin 2) {c : Fin 3 → SimplexCategory} (g : c ⟶ shiftFirst.obj L),
      (∀ i, (g 0).toOrderHom i = j) →
        act B g (act B φ v) = degenerateAt B (![p, r] j) (op c) (op ⦋0⦌) := fun j c g hg => by
    let z : c ⟶ (consFunctor 2).obj (⦋0⦌, zeroIndex 2) :=
      Fin.cases (SimplexCategory.const _ _ 0) fun _ => SimplexCategory.const _ _ 0
    have e : g ≫ φ = z ≫ (consFunctor 2).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ j, 𝟙 (zeroIndex 2)) :
        ((⦋0⦌, zeroIndex 2) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶
          (⦋1⦌, zeroIndex 2)) :=
      hom_shift_ext hg fun i => Subsingleton.elim (α := _ ⟶ (⦋0⦌ : SimplexCategory)) _ _
    refine (act_comp B φ g v).trans
      ((congrArg (act B · v) e).trans ((act_comp B _ z v).symm.trans ?_))
    refine (congrArg (act B z) ((hv j).trans (SSet.yonedaEquiv_const _))).trans
      (Eq.trans ?_ (degenerateAt_zero _ _ _).symm)
    exact (act_comp B _ _ _).trans (congrArg (act B · _) (hom_zeroIndex_ext _ _))
  let σ : ((slice B r).obj (op L)) _⦋0⦌ := ⟨act B φ v, fun c g hg => hend 1 g hg⟩
  let e : basePoint ⟶ slice B r :=
    { app := fun k =>
        { app := fun m => ↾fun _ => ((slice B r).obj k).map (SimplexCategory.const m.unop ⦋0⦌ 0).op
            (((slice B r).map (show k.unop ⟶ L from fun _ => SimplexCategory.const _ _ 0).op).app
              (op ⦋0⦌) σ)
          naturality := fun m m' θ => ConcreteCategory.hom_ext _ _ fun _ =>
            (congrArg (fun t => ((slice B r).obj k).map t _) (Quiver.Hom.unop_inj
              (Subsingleton.elim _ _) : (SimplexCategory.const m'.unop ⦋0⦌ 0).op =
                (SimplexCategory.const m.unop ⦋0⦌ 0).op ≫ θ)).trans
              (ConcreteCategory.congr_hom (((slice B r).obj k).map_comp _ θ) _) }
      naturality := fun k k' f => SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun _ => by
        refine Eq.trans ?_ (NatTrans.naturality_apply ((slice B r).map f) _ _).symm
        refine congrArg (((slice B r).obj k').map _) (Eq.trans ?_ (ConcreteCategory.congr_hom
          (NatTrans.congr_app ((slice B r).map_comp _ f) (op ⦋0⦌)) σ))
        exact congrArg (fun g => ((slice B r).map g).app (op ⦋0⦌) σ)
          (Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _)) }
  have he : e ≫ sliceProj B r = slicePoint B p ≫ sliceProj B p := by
    refine NatTrans.ext (funext fun k => SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _
      fun _ => ?_)
    let c : k.unop ⟶ L := fun _ => SimplexCategory.const _ _ 0
    refine (NatTrans.naturality_apply (B.map (frontFirst k.unop).op) _ _).trans ?_
    refine Eq.trans ?_ (degenerateAt_map B p (frontFirst k.unop).op m).symm
    rw [show (B.map (frontFirst k.unop).op).app (op ⦋0⦌)
        (((slice B r).map c.op).app (op ⦋0⦌) σ).1 = degenerateAt B p k (op ⦋0⦌) from
      (act_comp B _ _ _).trans (hend 0 _ fun i => by
        change (shiftTop.map (c 0)).toOrderHom i.castSucc = _
        rw [shiftTop_map_castSucc]
        exact Fin.ext (congrArg Fin.val
          (Fin.fin_one_eq_zero ((c 0).toOrderHom i) : _ = (0 : Fin 1)) :))]
    exact degenerateAt_simplexMap B p k _
  obtain ⟨Q, hQ, hQe⟩ := exists_sliceMap hB hS e he
  refine ⟨Q, hQ, ?_⟩
  rw [pointArrow, hQe]
  let c₀ : (consFunctor 2).obj (⦋0⦌, zeroIndex 2) ⟶ L := fun _ => SimplexCategory.const _ _ 0
  refine (congrArg (fun t => act B (consShift 0 (op (zeroIndex 2))) (Subtype.val t))
    ((congrArg (fun t => ((slice B r).obj _).map t _) (congrArg Quiver.Hom.op
      (Subsingleton.elim _ (𝟙 (⦋0⦌ : SimplexCategory))))).trans
        (by rw [op_id, CategoryTheory.Functor.map_id]; rfl :
          _ = ((slice B r).map c₀.op).app (op ⦋0⦌) σ))).trans ?_
  refine (act_comp B _ _ _).trans ((act_comp B _ _ _).trans ?_)
  refine Eq.trans (congrArg (act B · v) ?_) (act_id B v)
  refine hom_shift_ext (fun i => ?_) fun j =>
    Subsingleton.elim (α := _ ⟶ (⦋0⦌ : SimplexCategory)) _ _
  fin_cases i <;> rfl

/-- The right adjoint as a cell is that of the named arrow. -/
theorem arrowAt_rightValue (a : adjunctionShape ⟶ B) {u z : B.Obj} (hu : objMap a one = u)
    (hz : objMap a two = z)
    (h : ∀ j, cellEnd B j (rightValue a) = objVertex B (![z, u] j) (op (zeroIndex 2))) :
    arrowAt (rightValue a) h = rightArrow a hu hz :=
  arrowAt_congr (congrArg (imageCell a) (FreeAdjunctionCell.ext_of_forall (by decide) (by decide)
    (by decide) :
      (FreeAdjunctionCell.rightAdjoint : ((adjunctionShape.curry _⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌)
        =
          AdjunctionCells.segCell 1 2 (by decide))) _ _

/-- The object `2` of the monad with two modules. -/
theorem rightTarget_eq_outerObject :
    (⟨MonadModulesCell.rightTarget, fun _ => trivial⟩ :
      (moduleCells Set.univ).obj (op (zeroIndex 3))) = MonadModulesCell.outerObject 1 :=
  Subtype.ext (MonadModulesCell.eq_of_obj_eq _ _ rfl)

variable {aL aP : adjunctionShape ⟶ B} {H : rowShape₀ (Δ[1] : SSet.{0}) ⊗ moduleShape ⟶ B}
  {z P u : B.Obj}

/-- The outer objects of the modules at level `0`. -/
theorem levelZero_outerObject
    (hl : (_ ◁ leftModuleIncl) ≫ H =
      CartesianMonoidalCategory.snd _ _ ≫ leftModuleIncl ≫ moduleToAdjunction ≫ aL)
    (hr : (_ ◁ rightModuleIncl) ≫ H = levelsToAdjunction ≫ aP) (hzL : objMap aL two = z)
    (hP : objMap aP two = P) (j : Fin 2) :
    ((levelSection LevelChoice.zero ≫ H).app (op (zeroIndex 3))).app (op ⦋0⦌)
      (MonadModulesCell.outerObject j) = ![z, P] j := by
  fin_cases j
  · refine ((ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (leftModuleIncl_levelSection hl LevelChoice.zero) (op (zeroIndex 3))) (op ⦋0⦌))
        (⟨(MonadModulesCell.outerObject 0).1, fun i => by fin_cases i; decide⟩ :
          (moduleCells {2}ᶜ).obj (op (zeroIndex 3)))).trans ?_).trans hzL
    exact congrArg ((aL.app _).app (op ⦋0⦌)) (FreeAdjunctionCell.ext_of_forall (by decide)
      (by decide) (by decide) : _ = two)
  · refine ((ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (rightModuleIncl_levelSection_zero hr) (op (zeroIndex 3))) (op ⦋0⦌))
        (⟨(MonadModulesCell.outerObject 1).1, fun i => by fin_cases i; decide⟩ :
          (moduleCells {0}ᶜ).obj (op (zeroIndex 3)))).trans ?_).trans hP
    exact congrArg ((aP.app _).app (op ⦋0⦌)) (FreeAdjunctionCell.ext_of_forall (by decide)
      (by decide) (by decide) : _ = two)

/-- The witnesses of appending a vertex have the named vertices. -/
theorem hasVertices_levels
    (hl : (_ ◁ leftModuleIncl) ≫ H =
      CartesianMonoidalCategory.snd _ _ ≫ leftModuleIncl ≫ moduleToAdjunction ≫ aL)
    (hr : (_ ◁ rightModuleIncl) ≫ H = levelsToAdjunction ≫ aP)
    (hcut : levelSection LevelChoice.cut ≫ H =
      moduleToLeftModule ≫ leftModuleIncl ≫ moduleToAdjunction ≫ aL)
    (hzL : objMap aL two = z) (hP : objMap aP two = P) (huL : objMap aL one = u) :
    HasVertices (appendWitness H) z P u := by
  have h := hasVertices_appendWitness hcut
  rw [levelZero_outerObject hl hr hzL hP 0, levelZero_outerObject hl hr hzL hP 1] at h
  rwa [show ((leftModuleIncl ≫ moduleToAdjunction ≫ aL).app (op (zeroIndex 3))).app (op ⦋0⦌)
      (leftSplitObject 1) = u from (congrArg ((aL.app _).app (op ⦋0⦌))
        (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide) : _ = one)).trans huL]
          at h

/-- **The witnesses with another arrow.** Over the bar diagram there are witnesses with constant
second arrows at any cell `v` out of the target, composed to the bar diagram of modules with the
monad and the left module of the first adjunction. -/
theorem exists_moved_witness (hB : Canon.IsInjectivelyFibrant B)
    (hS : HigherCat.IsNUpleSegal (n := 3) B)
    (hl : (_ ◁ leftModuleIncl) ≫ H =
      CartesianMonoidalCategory.snd _ _ ≫ leftModuleIncl ≫ moduleToAdjunction ≫ aL)
    (hr : (_ ◁ rightModuleIncl) ≫ H = levelsToAdjunction ≫ aP) (hzL : objMap aL two = z)
    (hP : objMap aP two = P) (v : (B.curry _⦋1⦌).Obj)
    (hv : ∀ j, cellEnd B j v = objVertex B (![P, u] j) (op (zeroIndex 2))) :
    ∃ (TR : chainShape BarIndex ⟶ B.curry _⦋2⦌) (GR : moduleShape ⟶ B),
      HasVertices TR z P u ∧
      TR ≫ B.curry.δ 2 = appendWitness H ≫ B.curry.δ 2 ∧
      TR ≫ B.curry.δ 0 = toPointShape (chainShape BarIndex) ≫ pointMap (B.curry _⦋1⦌) v ∧
      TR ≫ B.curry.δ 1 = barIncl ≫ Functor.whiskerLeft arrowIndexFunctor GR ∧
      monadToRightModule ≫ rightModuleIncl ≫ GR = monadToAdjunction ≫ aP ∧
      leftModuleIncl ≫ GR = leftModuleIncl ≫ moduleToAdjunction ≫ aL ∧
      targetObject (Set.mem_univ 2) GR = u := by
  let G := levelSection LevelChoice.zero ≫ H
  have eP : targetObject (Set.mem_univ 2) G = P :=
    (congrArg ((G.app (op (zeroIndex 3))).app (op ⦋0⦌)) rightTarget_eq_outerObject).trans
      (levelZero_outerObject hl hr hzL hP 1)
  obtain ⟨Q, hQ, hQv⟩ := exists_sliceMap_of_cell hB hS (h₂ := Set.mem_univ 2) (G := G) (r := u) v
    (eP ▸ hv)
  have hTR := hasVertices_moveWitness Q hQ
  rw [levelZero_outerObject hl hr hzL hP 0, levelZero_outerObject hl hr hzL hP 1,
    show ((moduleMap Q hQ).app (op (zeroIndex 3))).app (op ⦋0⦌) (MonadModulesCell.outerObject 1) = u
      from
      (congrArg (((moduleMap Q hQ).app (op (zeroIndex 3))).app (op ⦋0⦌))
        rightTarget_eq_outerObject).symm.trans (targetObject_moduleMap Q hQ)] at hTR
  refine ⟨moveWitness Q, moduleMap Q hQ, hTR,
    (moveWitness_δ_two Q hQ).trans appendWitness_δ_two.symm,
    (moveWitness_δ_zero Q).trans (by rw [hQv]), moveWitness_δ_one Q hQ, ?_,
    (moduleSubShapeIncl_moduleMap Q hQ (Set.subset_univ _) (by simp)).trans
      (leftModuleIncl_levelSection hl LevelChoice.zero), targetObject_moduleMap Q hQ⟩
  rw [← monadToRightModule_moduleToAdjunction, Category.assoc, Category.assoc,
    ← rightModuleIncl_levelSection_zero hr]
  exact moduleSubShapeIncl_moduleMap Q hQ (T := ({1} : Set (Fin 3))) (Set.subset_univ _) (by decide)

end HigherFusion.SplitColimits
