/-
The composite of a bar diagram with an arrow out of its second end.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.MovedCell
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.AppendedComposite

/-!
# The composite with the arrow of a map of slices

A map of slices `Q` out of the value at `2` of two modules has an arrow, its value at the point.
The bridges of the cells of the bar diagram are strict composition witnesses: their first arrows
are the bar diagram, their second arrows are constant at the arrow of `Q` and their composites
are the bar diagram of the modules moved by `Q`.

## Main definitions

* `HigherFusion.SplitColimits.moveWitness`

## Main results

* `HigherFusion.SplitColimits.moveWitness_δ_two`, `HigherFusion.SplitColimits.moveWitness_δ_zero`
* `HigherFusion.SplitColimits.moveWitness_δ_one`
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open HigherCat.NUpleSimplicialSpace
open HigherFusion.Condensation HigherFusion.BarResolution

namespace HigherFusion.SplitColimits

variable {B : NUpleSimplicialSpace.{0} 3} {G : moduleShape ⟶ B}
  {r : B.Obj} (Q : slice B (targetObject (Set.mem_univ 2) G) ⟶ slice B r)

/-- The added vertex is natural in the first and the later indices. -/
theorem consShift_naturality {a a' : ℕ} {g : (⦋a⦌ : SimplexCategory) ⟶ ⦋a'⦌}
    {K K' : Fin 2 → SimplexCategory} (f : K ⟶ K') :
    consShift a (op K) ≫ shiftFirst.map ((consFunctor 2).map
        ((g, f) : ((⦋a⦌, K) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶ (⦋a'⦌, K'))) =
      (consFunctor 2).map ((shiftTop.map g, f) :
        ((⦋a + 1⦌, K) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶ (⦋a' + 1⦌, K')) ≫
          consShift a' (op K') := by
  funext j
  induction j using Fin.cases with
  | zero => exact (Category.id_comp (shiftTop.map g)).trans (Category.comp_id (shiftTop.map g)).symm
  | succ j => exact (Category.id_comp (f j)).trans (Category.comp_id (f j)).symm

/-- A cell of the bar diagram ends at `2`. -/
theorem barIncl_obj_last {K : (Fin 2 → SimplexCategory)ᵒᵖ} {m : SimplexCategoryᵒᵖ}
    (σ : ((chainShape BarIndex).obj K).obj m) :
    (show (moduleCells Set.univ).obj (arrowIndexFunctor.obj K) from
      (barIncl.app K).app m σ).1.obj (Fin.last _) = 2 :=
  rfl

/-- The witnesses: the bridges of the cells of the bar diagram. -/
def moveWitness : chainShape BarIndex ⟶ B.curry _⦋2⦌ where
  app K :=
    { app := fun m => ↾fun σ => act B (consShift 1 K)
        (bridge Q (K := (arrowIndexFunctor.obj K).unop) ((barIncl.app K).app m σ)
          (barIncl_obj_last σ) m)
      naturality := fun m m' ψ => ConcreteCategory.hom_ext _ _ fun σ =>
        Eq.trans ((congrArg (act B (consShift 1 K))
          (bridge_simplexMap Q (K := (arrowIndexFunctor.obj K).unop) ((barIncl.app K).app m σ)
            (barIncl_obj_last σ) ψ)).symm) (act_simplexMap B (consShift 1 K) ψ _) }
  naturality K K' f := SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun σ => by
    let g : (arrowIndexFunctor.obj K').unop ⟶ (arrowIndexFunctor.obj K).unop :=
      (arrowIndexFunctor.map f).unop
    refine (congrArg (act B (consShift 1 K')) (bridge_map Q (m := m)
      (K := (arrowIndexFunctor.obj K).unop) ((barIncl.app K).app m σ) (barIncl_obj_last σ) g
        (barIncl_obj_last (((chainShape BarIndex).map f).app m σ))).symm).trans ?_
    refine (act_comp B _ _ _).trans (Eq.trans ?_ (act_comp B _ _ _).symm)
    refine congrArg (fun h => act B h _) ((consShift_naturality f.unop).trans ?_)
    exact congrArg (fun t => (consFunctor 2).map ((t, f.unop) : ((⦋2⦌, K'.unop) :
      SimplexCategory × (Fin 2 → SimplexCategory)) ⟶ (⦋2⦌, K.unop)) ≫ consShift 1 K)
      (shiftTop.map_id ⦋1⦌)

variable (hQ : Q ≫ sliceProj B r = sliceProj B (targetObject (Set.mem_univ 2) G))

include hQ

/-- The first arrows: the bar diagram. -/
theorem moveWitness_δ_two :
    moveWitness Q ≫ B.curry.δ 2 = barIncl ≫ Functor.whiskerLeft arrowIndexFunctor G := by
  refine NatTrans.ext (funext fun K => SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _
    fun σ => ?_)
  refine (act_comp B _ _ _).trans (Eq.trans ?_
    (bridge_front Q hQ (K := (arrowIndexFunctor.obj K).unop) ((barIncl.app K).app m σ)
      (barIncl_obj_last σ)))
  refine congrArg (fun h => act B h _) (funext fun j => ?_)
  induction j using Fin.cases with
  | zero =>
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    fin_cases i <;> rfl
  | succ j => exact Category.comp_id (𝟙 (K.unop j))

omit hQ in
/-- The second arrows: constant at the arrow of the map of slices. -/
theorem moveWitness_δ_zero :
    moveWitness Q ≫ B.curry.δ 0 =
      toPointShape (chainShape BarIndex) ≫ pointMap (B.curry _⦋1⦌) (pointArrow Q) := by
  refine NatTrans.ext (funext fun K => SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _
    fun σ => ?_)
  let w : (moduleCells Set.univ).obj (arrowIndexFunctor.obj K) := (barIncl.app K).app m σ
  let L₀ : Fin 3 → SimplexCategory := (consFunctor 2).obj (⦋0⦌, K.unop)
  let g : L₀ ⟶ (arrowIndexFunctor.obj K).unop := (consFunctor 2).map
    ((SimplexCategory.const ⦋0⦌ ⦋1⦌ 1, 𝟙 K.unop) :
      ((⦋0⦌, K.unop) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶ (⦋1⦌, K.unop))
  let v : (moduleCells Set.univ).obj (op L₀) := (moduleCells Set.univ).map g.op w
  have hv : ∀ i, v.1.obj i = 2 := fun _ => rfl
  let z : L₀ ⟶ (consFunctor 2).obj (⦋0⦌, zeroIndex 2) := (consFunctor 2).map
    ((𝟙 ⦋0⦌, toZero K.unop) :
      ((⦋0⦌, K.unop) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶ (⦋0⦌, zeroIndex 2))
  let c : m.unop ⟶ ⦋0⦌ := SimplexCategory.const _ _ 0
  let x : (basePoint.{0}.obj (op ((consFunctor 2).obj (⦋0⦌, zeroIndex 2)))).obj (op ⦋0⦌) :=
    ⟨(Quiver.Hom.op fun _ => SimplexCategory.const _ _ 0 :
      op (fun _ : Fin 3 => ⦋0⦌) ⟶ op ((consFunctor 2).obj (⦋0⦌, zeroIndex 2)))⟩
  let e := slicePoint B (targetObject (Set.mem_univ 2) G) ≫ Q
  have h₁ : (consFunctor 2).map
      ((SimplexCategory.δ (0 : Fin 3), 𝟙 K.unop) :
        ((⦋1⦌, K.unop) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶ (⦋2⦌, K.unop)) ≫
        consShift 1 K = consShift 0 K ≫ shiftFirst.map g := by
    refine Eq.trans ?_ (consShift_naturality (g := SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 K.unop)).symm
    refine congrArg (fun t => (consFunctor 2).map ((t, 𝟙 K.unop) : ((⦋1⦌, K.unop) :
      SimplexCategory × (Fin 2 → SimplexCategory)) ⟶ (⦋2⦌, K.unop)) ≫ consShift 1 K) ?_
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    fin_cases i <;> rfl
  refine (act_comp B _ _ _).trans ((congrArg (fun h => act B h _) h₁).trans ?_)
  refine ((act_comp B (shiftFirst.map g) (consShift 0 K) _).symm.trans (congrArg (act B _)
    ((bridge_map Q (K := (arrowIndexFunctor.obj K).unop) w (barIncl_obj_last σ) g (hv _)).trans
      (bridge_last Q v hv (((basePoint.{0}.map z.op).app m
        ((basePoint.{0}.obj (op _)).map c.op x))))))).trans ?_
  rw [show ((e.app (op L₀)).app m ((basePoint.{0}.map z.op).app m
      ((basePoint.{0}.obj (op _)).map c.op x))).1 =
    act B (shiftFirst.map z) ((B.obj _).map c.op ((e.app (op _)).app (op ⦋0⦌) x).1) from
      congrArg Subtype.val ((ConcreteCategory.congr_hom (NatTrans.congr_app
        (e.naturality z.op) m) _).trans (congrArg (((slice B r).map z.op).app m)
          (NatTrans.naturality_apply (e.app (op _)) c.op x)))]
  refine (act_comp B _ _ _).trans ((congrArg (fun h => act B h _)
    (consShift_naturality (g := 𝟙 ⦋0⦌) (toZero K.unop))).trans ?_)
  refine (act_simplexMap B _ c.op _).trans (congrArg ((B.obj _).map c.op) ?_)
  refine (act_comp B _ _ _).symm.trans ?_
  exact congrArg (fun t => act B ((consFunctor 2).map ((t, toZero K.unop) : ((⦋1⦌, K.unop) :
      SimplexCategory × (Fin 2 → SimplexCategory)) ⟶ (⦋1⦌, zeroIndex 2))) (pointArrow Q))
    (shiftTop.map_id ⦋0⦌)

/-- The composites: the bar diagram of the moved modules. -/
theorem moveWitness_δ_one :
    moveWitness Q ≫ B.curry.δ 1 =
      barIncl ≫ Functor.whiskerLeft arrowIndexFunctor (moduleMap Q hQ) := by
  refine NatTrans.ext (funext fun K => SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _
    fun σ => ?_)
  refine (act_comp B _ _ _).trans (Eq.trans ?_ (moduleMap_app_of_last_eq Q hQ
    (K := (arrowIndexFunctor.obj K).unop) (w := (barIncl.app K).app m σ)
      (barIncl_obj_last σ)).symm)
  refine congrArg (fun h => act B h _) (funext fun j => ?_)
  induction j using Fin.cases with
  | zero =>
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    fin_cases i <;> rfl
  | succ j => exact (Category.comp_id (𝟙 (K.unop j))).trans (Category.comp_id (𝟙 _)).symm

/-- The witnesses have constant vertices. -/
theorem hasVertices_moveWitness :
    HasVertices (moveWitness Q) ((G.app (op (zeroIndex 3))).app (op ⦋0⦌)
      (MonadModulesCell.outerObject 0))
      ((G.app (op (zeroIndex 3))).app (op ⦋0⦌) (MonadModulesCell.outerObject 1))
      (((moduleMap Q hQ).app (op (zeroIndex 3))).app (op ⦋0⦌) (MonadModulesCell.outerObject 1)) :=
        by
  have e : ∀ (k : Fin 3) (j : Fin 2),
      moveWitness Q ≫ B.curry.map
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ ((SimplexCategory.δ k).toOrderHom j)).op =
      (moveWitness Q ≫ B.curry.δ k) ≫
        B.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op := fun k j => by
    rw [Category.assoc, SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
      SimplexCategory.const_comp]
  refine ⟨?_, ?_, ?_⟩
  · refine (e 2 0).trans ?_
    rw [moveWitness_δ_two Q hQ]
    exact (hasEnds_iff.1 (hasEnds_bar G)).1
  · refine (e 2 1).trans ?_
    rw [moveWitness_δ_two Q hQ]
    exact (hasEnds_iff.1 (hasEnds_bar G)).2
  · refine (e 1 1).trans ?_
    rw [moveWitness_δ_one Q hQ]
    exact (hasEnds_iff.1 (hasEnds_bar (moduleMap Q hQ))).2

end HigherFusion.SplitColimits
