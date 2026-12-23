import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.ModuleActionCells
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.PairedCornerEndo
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.RowImages
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.WhiskerAction

/-!
# The rows of an arrow as a module

The left adjoint of a strict adjunction, as a module, lies over the two objects of the adjunction;
at a witness of a letter and the module it has the witness of the identity and the left adjoint,
and it is the module of one strict arrow.

## Main results

* `HigherFusion.exists_collapseRows`
-/

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open HigherFusion.SplitColimits (imageCell)
open HigherFusion.AdjunctionCells
open Canon (MultiSimplex)
open Canon.MultiSimplicialSpace (Hom)

noncomputable section

namespace HigherFusion

variable {X : NUpleSimplicialSpace.{0} 3}

/-- A module that is one strict arrow lies over its two objects. -/
theorem isOver_objectsOf_of_arrow {x y : X.Obj} {M : (Hom x y).Object}
    {κ : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X}
    (hκ : ∀ {a b : ℕ} (w : rightModuleCells₂.obj (op (biIndex a b))), cubeValue κ w =
      (X.map (cubeHom (moduleCut₂ w) (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0) (𝟙 _)).op).app (op ⦋0⦌)
        (arrowCell M))
    (v : rightModuleCells₂.obj (op (biIndex 0 0))) :
    IsOver κ (fun _ => objectsOf x y v) v := by
  have e : objectsOf x y v = objectAt κ v := by
    let r := (moduleCut₂ v).toOrderHom 0
    have hr : (![x, y] r : X.Obj) = objectsOf x y v := by
      rcases gridOf_obj_eq_one_or_two v 0 with h | h
      · rw [objectsOf, if_neg (by rw [h]; decide)]
        exact congrArg ![x, y] (if_neg fun hh => absurd
          ((show v.1.obj (0 : Fin 1) = (1 : Fin 3) from h).symm.trans hh) (by decide))
      · rw [objectsOf, if_pos h]
        exact congrArg ![x, y] (if_pos h)
    have hend : (X.map (cubeHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ r) (𝟙 ⦋0⦌) (𝟙 _)).op).app (op ⦋0⦌)
        (arrowCell M) = (X.map (toZero (cubeIndex 0 0 (zeroIndex 1))).op).app (op ⦋0⦌)
          (![x, y] r) := by
      rw [← curry_map_app]
      exact strictVal_vertex
        (((Hom x y).map (toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))).op).app (op ⦋0⦌) M) r
    rw [← hr, objectAt, hκ v,
      show cubeHom (moduleCut₂ v) (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 (zeroIndex 1)) =
        cubeHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ r) (𝟙 ⦋0⦌) (𝟙 _) from
          congrArg₂ (fun s t => cubeHom s t (𝟙 _)) (SimplexCategory.eq_const_of_zero _)
            (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _), hend]
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ _) (op ⦋0⦌)) _)
    rw [← op_comp, hom_zeroIndex_ext (fromZero _ ≫ toZero _) (𝟙 _), op_id, X.map_id]
    rfl
  rw [e]
  exact isOver_objectAt κ v

/-- The left adjoint has the two objects of the adjunction as its ends. -/
theorem map_arrowCollapse_leftAdjoint (av : adjunctionShape ⟶ X) (r : Fin 2) :
    (X.map (cubeHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ r) (𝟙 ⦋0⦌) (𝟙 _)).op).app (op ⦋0⦌)
        ((X.map (arrowCollapse (K := cubeIndex 1 0 (zeroIndex 1)) (𝟙 ⦋1⦌)).op).app (op ⦋0⦌)
          ((av.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌)
            FreeAdjunctionCell.leftAdjoint)) =
      (X.map (toZero (cubeIndex 0 0 (zeroIndex 1))).op).app (op ⦋0⦌)
        (![objMap av one, objMap av two] r) := by
  have nat : ∀ {K L : MultiSimplex 3} (g : K ⟶ L) (c : (adjunctionShape.obj (op L)) _⦋0⦌),
      (X.map g.op).app (op ⦋0⦌) ((av.app (op L)).app (op ⦋0⦌) c) =
        (av.app (op K)).app (op ⦋0⦌) ((adjunctionShape.map g.op).app (op ⦋0⦌) c) := fun g c =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app (av.naturality g.op) (op ⦋0⦌)) c).symm
  refine (congrArg ((X.map _).app (op ⦋0⦌)) (nat _ _)).trans ((nat _ _).trans ?_)
  fin_cases r
  all_goals
    refine Eq.trans (congrArg ((av.app _).app (op ⦋0⦌)) ?_) (nat (toZero _) _).symm
    exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)

/-- At a witness of a letter and the module the value is the identity and the left adjoint. -/
theorem cubeValue_collapseWitness (av : adjunctionShape ⟶ X)
    {W : rightModuleCells₂.obj (op (biIndex 2 0))} (hW₀ : W.1.obj (0 : Fin 3) = 1)
    (hW₁ : W.1.obj (1 : Fin 3) = 1) (hW₂ : W.1.obj (2 : Fin 3) = 2) :
    ((X.curry _⦋2⦌).map (fromZero (arrowIndex 0)).op).app (op ⦋0⦌)
        (cubeValue (S := rightModuleCells₂) ((truncation 2 1).map (collapseModule
          ((av.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌)
            FreeAdjunctionCell.leftAdjoint))) W) =
      imageCell av (rowCell unitLeft 0) := by
  have nat : ∀ {K L : MultiSimplex 3} (g : K ⟶ L) (c : (adjunctionShape.obj (op L)) _⦋0⦌),
      (X.map g.op).app (op ⦋0⦌) ((av.app (op L)).app (op ⦋0⦌) c) =
        (av.app (op K)).app (op ⦋0⦌) ((adjunctionShape.map g.op).app (op ⦋0⦌) c) := fun g c =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app (av.naturality g.op) (op ⦋0⦌)) c).symm
  have hcut : moduleCut₂ W = SimplexCategory.Hom.mk (a := ⦋2⦌) (b := ⦋1⦌)
      ⟨![0, 0, 1], by decide⟩ :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i : Fin 3 => by
      fin_cases i
      exacts [if_neg fun hh => absurd (hW₀.symm.trans hh) (by decide),
        if_neg fun hh => absurd (hW₁.symm.trans hh) (by decide), if_pos hW₂]))
  rw [cubeValue_collapseModule, hcut]
  refine (congrArg (((X.curry _⦋2⦌).map (fromZero (arrowIndex 0)).op).app (op ⦋0⦌))
    ((congrArg ((X.map _).app (op ⦋0⦌)) (nat _ _)).trans (nat _ _))).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (((curryMap av).app (op ⦋2⦌)).naturality _) (op ⦋0⦌)) _).symm.trans (congrArg (imageCell av) ?_)
  exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)

/-- **The rows of the left adjoint as a module.** It lies over the two objects, has at a witness
of a letter and the module the image of the witness of the identity and the left adjoint, and is
the module of one strict arrow. -/
theorem exists_collapseRows (av : adjunctionShape ⟶ X)
    (κ : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X)
    (hκ : κ = (truncation 2 1).map (collapseModule
      ((av.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌) FreeAdjunctionCell.leftAdjoint)))
    {W : rightModuleCells₂.obj (op (biIndex 2 0))} (hW₀ : W.1.obj (0 : Fin 3) = 1)
    (hW₁ : W.1.obj (1 : Fin 3) = 1) (hW₂ : W.1.obj (2 : Fin 3) = 2)
    {t₁ : (adjunctionShape.compSpace one one two).Obj}
    (ht₁ : witnessCell (K := op (zeroIndex 2)) t₁ = rowCell unitLeft 0) :
    (∀ v, IsOver κ (fun _ => objectsOf (objMap av one) (objMap av two) v) v) ∧
      IsRow κ (compsSpan (objMap av one) (objMap av one) (objMap av two)) W
        (objMap (compSpaceMap av one one two) t₁) ∧
      ∃ M : (Hom (objMap av one) (objMap av two)).Object,
        arrowPoint M = objMap (homSpaceMap av one two) left ∧
          ∀ {a b : ℕ} (w : rightModuleCells₂.obj (op (biIndex a b))), cubeValue κ w =
            (X.map (cubeHom (moduleCut₂ w) (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0) (𝟙 _)).op).app (op ⦋0⦌)
              (arrowCell M) := by
  obtain ⟨M, hM⟩ := exists_arrowCell_eq _ (map_arrowCollapse_leftAdjoint av)
  have hv : ∀ {a b : ℕ} (w : rightModuleCells₂.obj (op (biIndex a b))), cubeValue κ w =
      (X.map (cubeHom (moduleCut₂ w) (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0) (𝟙 _)).op).app (op ⦋0⦌)
        (arrowCell M) := fun w => by
    rw [hM, hκ]
    exact cubeValue_collapseModule _ w
  have hO := isOver_objectsOf_of_arrow hv
  let o : Fin 3 → X.Obj := fun k => if k = 2 then objMap av two else objMap av one
  have hWo : IsOver κ ![objMap av one, objMap av one, objMap av two] W :=
    isOver_comp_obj (o := o) (fun v => hO v) W fun i => by
      fin_cases i
      exacts [if_neg fun hh => absurd (hW₀.symm.trans hh) (by decide),
        if_neg fun hh => absurd (hW₁.symm.trans hh) (by decide), if_pos hW₂]
  obtain ⟨p, hp⟩ := exists_isRow κ
    (compsSpan (objMap av one) (objMap av one) (objMap av two)) W hWo
  have htri : ((X.curry _⦋2⦌).map (fromZero (arrowIndex 0)).op).app (op ⦋0⦌) (cubeValue κ W) =
      imageCell av (rowCell unitLeft 0) := by
    rw [hκ]
    exact cubeValue_collapseWitness av hW₀ hW₁ hW₂
  have hend := cellEnd_cubeValue κ
    (compsSpan (objMap av one) (objMap av one) (objMap av two)) W hWo
  have hred : ∀ j, cellEnd X j (imageCell av (rowCell unitLeft 0)) =
      objVertex X (![objMap av one, objMap av one, objMap av two] j) (op (zeroIndex 2)) :=
    fun j => (congrArg (cellEnd X j) htri.symm).trans ((cellEnd_natural X j _ _).trans
      ((congrArg _ (hend j)).trans (map_objVertex X _ _)))
  have h₀ : ∀ j, cellEnd adjunctionShape j (rowCell unitLeft 0) =
      objVertex adjunctionShape (![one, one, two] j) (op (zeroIndex 2)) := fun j => by
    refine Eq.trans ?_ (SSet.yonedaEquiv_const _).symm
    fin_cases j <;> exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)
  have hpt : ∀ t : (adjunctionShape.compSpace one one two).Obj,
      witnessCell (K := op (zeroIndex 2)) t = rowCell unitLeft 0 →
      p = objMap (compSpaceMap av one one two) t := fun t ht =>
    (hp.eq_witnessAt κ fun j => (congrArg (cellEnd X j) htri).trans (hred j)).trans
      ((SplitColimits.witnessAt_congr htri _ hred).trans
        (SplitColimits.objMap_compSpaceMap_of_witnessCell av hasConstantPaths t _ ht h₀ hred).symm)
  refine ⟨hO, hpt t₁ ht₁ ▸ hp, M, ?_, hv⟩
  -- both are the row of the module at the second segment
  obtain ⟨t, ht, -, o₂, -⟩ := exists_witness_oneLeft
  let u := rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 0) (𝟙 ⦋0⦌)).op W
  have hu : IsOver κ ![objMap av one, objMap av two] u := hWo.faces.2.1
  have hA := hp.comap (compSecondMap (objMap av one) (objMap av one) (objMap av two)) hu
  refine (CornerCells.isRow_arrowPoint (hκ := hv) hu ?_).unique (A' := _) ?_
  · exact CornerCells.moduleCut₂_eq_id u
      (fun hh => absurd
        (((show (gridOf u).obj 0 = W.1.obj (1 : Fin 3) from rfl).trans hW₁).symm.trans hh)
        (by decide))
      ((show (gridOf u).obj 1 = W.1.obj (2 : Fin 3) from rfl).trans hW₂)
  · have e : objMap (homSpaceMap av one two) left = objMap (compSecondMap (objMap av one)
        (objMap av one) (objMap av two)).spaceMap p := by
      rw [hpt t ht]
      exact (objMap_eq_of_comm (compSpaceMap_comp_compSecond av one one two) o₂).symm
    rw [e]
    exact hA

end HigherFusion
