/-
The faces of the witnesses of appending a vertex.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.AppendedVertex

/-!
# The faces of the appended witnesses

The face `2` of a witness of appending a vertex is the bar diagram of the glued modules, the face
`0` is constant at the right adjoint of the second adjunction and the face `1` is the bar diagram
of the levels that are `1` exactly at `2`.

## Main results

* `HigherFusion.SplitColimits.appendWitness_δ_two`, `HigherFusion.SplitColimits.appendWitness_δ_one`
* `HigherFusion.SplitColimits.appendWitness_δ_zero`
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open SSet.stdSimplex (objEquiv)
open HigherFusion.BarResolution Canon Canon.MultiSimplicialSpace

namespace HigherFusion

namespace MonadModulesCell

/-- The identity string at `2` of the monad with two modules. -/
def rightIdentity : MonadModulesCell 1 0 :=
  restrict (a := ⦋0⦌) (b := ⦋0⦌) (a' := ⦋1⦌) (b' := ⦋0⦌) (SimplexCategory.const _ _ 0) (𝟙 _)
    rightTarget

end MonadModulesCell

/-- The right adjoint of the walking adjunction: one letter from `2` to `1`. -/
def FreeAdjunctionCell.rightAdjoint : FreeAdjunctionCell 1 0 :=
  MonadModulesCell.rightIdentity.levelGlue OrderHom.id

namespace SplitColimits

variable {B : NUpleSimplicialSpace.{0} 3} {aP : adjunctionShape ⟶ B}
  {H : rowShape₀ (Δ[1] : SSet.{0}) ⊗ moduleShape ⟶ B}

/-- A change of index of the witnesses on their cells. -/
theorem appendWitness_face (i : Fin 3) {m : SimplexCategoryᵒᵖ} {K : (Fin 2 → SimplexCategory)ᵒᵖ}
    (σ : ((chainShape BarIndex).obj K).obj m) :
    ((appendWitness H ≫ (NUpleSimplicialSpace.curry B).map (SimplexCategory.δ i).op).app K).app m
        σ =
      (H.app (arrowIndexFunctor.obj K)).app m
        (levelPoint (K := (arrowIndexFunctor.obj K).unop) (SimplexCategory.δ i ≫ witnessLevel),
          ((barIncl ≫ (NUpleSimplicialSpace.curry moduleShape).map
            (SimplexCategory.δ i ≫ SimplexCategory.σ (1 : Fin 2)).op).app K).app m σ) := by
  let f : (consFunctor 2).obj (⦋1⦌, K.unop) ⟶ (consFunctor 2).obj (⦋2⦌, K.unop) :=
    (consFunctor 2).map ((SimplexCategory.δ i, 𝟙 K.unop) :
      ((⦋1⦌, K.unop) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶ (⦋2⦌, K.unop))
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (H.naturality f.op) m)
    ((witnessCell.app K).app m σ)).symm.trans ?_
  refine congrArg ((H.app (arrowIndexFunctor.obj K)).app m) (Prod.ext ?_ ?_)
  · exact (map_levelPoint f witnessLevel m).trans rfl
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      ((NUpleSimplicialSpace.curry moduleShape).map_comp (SimplexCategory.σ (1 : Fin 2)).op
        (SimplexCategory.δ i).op).symm K) m) ((barIncl.app K).app m σ)).trans ?_
    rfl

/-- The first face: the glued modules. -/
theorem appendWitness_δ_two :
    appendWitness H ≫ (NUpleSimplicialSpace.curry B).map (SimplexCategory.δ (2 : Fin 3)).op =
      barIncl ≫ Functor.whiskerLeft arrowIndexFunctor (levelSection LevelChoice.zero ≫ H) := by
  refine NatTrans.ext (funext fun K => SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _
    fun σ => (appendWitness_face 2 σ).trans ?_)
  refine congrArg ((H.app (arrowIndexFunctor.obj K)).app m) (Prod.ext ?_ ?_)
  · exact congrArg (fun θ => levelPoint (K := (arrowIndexFunctor.obj K).unop) θ)
      (by decide : SimplexCategory.δ (2 : Fin 3) ≫ witnessLevel =
        SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)
  · rw [show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ from by decide,
      op_id, CategoryTheory.Functor.map_id]
    rfl

/-- The composite face: the levels that are `1` exactly at `2`. -/
theorem appendWitness_δ_one :
    appendWitness H ≫ (NUpleSimplicialSpace.curry B).map (SimplexCategory.δ (1 : Fin 3)).op =
      barIncl ≫ Functor.whiskerLeft arrowIndexFunctor (levelSection LevelChoice.cut ≫ H) := by
  refine NatTrans.ext (funext fun K => SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _
    fun σ => (appendWitness_face 1 σ).trans ?_)
  refine congrArg ((H.app (arrowIndexFunctor.obj K)).app m) (Prod.ext ?_ ?_)
  · refine congrArg (fun θ => levelPoint (K := (arrowIndexFunctor.obj K).unop) θ)
      ((by decide : SimplexCategory.δ (1 : Fin 3) ≫ witnessLevel = 𝟙 ⦋1⦌).trans ?_)
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    fin_cases i <;> rfl
  · rw [show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ from by decide,
      op_id, CategoryTheory.Functor.map_id]
    rfl

/-- The second face is constant at the right adjoint. -/
theorem appendWitness_δ_zero (hr : (_ ◁ rightModuleIncl) ≫ H = levelsToAdjunction ≫ aP) :
    appendWitness H ≫ (NUpleSimplicialSpace.curry B).map (SimplexCategory.δ (0 : Fin 3)).op =
      toPointShape (chainShape BarIndex) ≫ pointMap ((NUpleSimplicialSpace.curry B) _⦋1⦌)
        ((aP.app (arrowIndexFunctor.obj (op (zeroIndex 2)))).app (op ⦋0⦌)
          FreeAdjunctionCell.rightAdjoint) := by
  refine NatTrans.ext (funext fun K => SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _
    fun (σ : ComposableArrows BarIndex (K.unop 0).len) => (appendWitness_face 0 σ).trans ?_)
  let L : Fin 3 → SimplexCategory := (arrowIndexFunctor.obj K).unop
  let L₀ : Fin 3 → SimplexCategory := (arrowIndexFunctor.obj (op (zeroIndex 2))).unop
  let z : L ⟶ L₀ := (arrowIndexFunctor.map (toZero K.unop).op).unop
  let c : (moduleCells {0}ᶜ).obj (op L₀) :=
    ⟨MonadModulesCell.rightIdentity, fun _ => by change (2 : Fin 3) ∈ _; decide⟩
  have hc : ((barIncl ≫ (NUpleSimplicialSpace.curry moduleShape).map
      (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2)).op).app K).app m σ =
      (⟨((moduleCells {0}ᶜ).map z.op c).1, fun _ => trivial⟩ :
        (moduleCells Set.univ).obj (op L)) := by
    refine Subtype.ext ((MonadModulesCell.eq_restrict_rightTarget _ fun i => ?_).trans
      (MonadModulesCell.eq_restrict_rightTarget _ fun i => rfl).symm)
    fin_cases i <;> rfl
  refine (congrArg₂ (fun θ v => (H.app (op L)).app m (levelPoint (K := L) θ, v))
    ((by decide : SimplexCategory.δ (0 : Fin 3) ≫ witnessLevel = 𝟙 ⦋1⦌) :
      SimplexCategory.δ (0 : Fin 3) ≫ witnessLevel = z 0 ≫ 𝟙 _) hc).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hr (op L)) m)
    (levelCell (z 0 ≫ 𝟙 _) ((moduleCells {0}ᶜ).map z.op c))).trans ?_
  refine (congrArg ((aP.app (op L)).app m) (rfl : _ =
    (adjunctionShape.map z.op).app m (FreeAdjunctionCell.rightAdjoint : adjunctionCells.obj
      (op L₀)))).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (aP.naturality z.op) m) _).trans ?_
  refine (congrArg ((B.map z.op).app m) (NatTrans.naturality_apply (aP.app (op L₀))
    (SimplexCategory.const m.unop ⦋0⦌ 0).op
    (FreeAdjunctionCell.rightAdjoint : adjunctionCells.obj (op L₀)))).trans ?_
  exact NatTrans.naturality_apply (B.map z.op) (SimplexCategory.const m.unop ⦋0⦌ 0).op _

end SplitColimits

end HigherFusion
