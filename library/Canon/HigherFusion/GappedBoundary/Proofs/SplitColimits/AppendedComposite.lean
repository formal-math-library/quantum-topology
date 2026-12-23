/-
The bar diagram of two adjunctions composed with the right adjoint splits.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.AppendedFaces
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.StrictLift

/-!
# The composite with the right adjoint

For two adjunctions with one monad the bar diagram of the first's left module and the second's
right module has strict composition witnesses with the second's right adjoint whose composite is,
up to homotopy, the restriction of the split diagram of the first's left module.

## Main results

* `HigherFusion.SplitColimits.appendWitness_δ_one_eq`
* `HigherFusion.SplitColimits.hasVertices_appendWitness`
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open HigherCat.NUpleSimplicialSpace
open SSet.stdSimplex (objEquiv)
open HigherFusion.BarResolution Canon Canon.MultiSimplicialSpace

namespace HigherFusion.SplitColimits

variable {B : NUpleSimplicialSpace.{0} 3}

/-- The bar diagram of a map out of the two modules has constant ends. -/
theorem hasEnds_bar (G : moduleShape ⟶ B) :
    HasEnds (barIncl ≫ Functor.whiskerLeft arrowIndexFunctor G)
      ((G.app (op (zeroIndex 3))).app (op ⦋0⦌) (MonadModulesCell.outerObject 0))
      ((G.app (op (zeroIndex 3))).app (op ⦋0⦌) (MonadModulesCell.outerObject 1)) :=
  hasEnds_iff.2
    ⟨shape_comp_end barIncl MonadModulesCell.outerObject (fun _ _ _ i => by fin_cases i <;> rfl) G
      0,
      shape_comp_end barIncl MonadModulesCell.outerObject (fun _ _ _ i => by fin_cases i <;> rfl) G
        1⟩

/-- The split diagram of a left module has constant ends. -/
theorem hasEnds_leftSplit (l : moduleSubShape {2}ᶜ ⟶ B) :
    HasEnds (leftSplitIncl ≫ Functor.whiskerLeft arrowIndexFunctor l)
      ((l.app (op (zeroIndex 3))).app (op ⦋0⦌) (leftSplitObject 0))
      ((l.app (op (zeroIndex 3))).app (op ⦋0⦌) (leftSplitObject 1)) :=
  hasEnds_iff.2
    ⟨shape_comp_end leftSplitIncl leftSplitObject (fun _ _ _ i => by fin_cases i <;> rfl) l 0,
      shape_comp_end leftSplitIncl leftSplitObject (fun _ _ _ i => by fin_cases i <;> rfl) l 1⟩

variable {aL : adjunctionShape ⟶ B} {H : rowShape₀ (Δ[1] : SSet.{0}) ⊗ moduleShape ⟶ B}

/-- **The composite with the right adjoint is the split diagram.** -/
theorem appendWitness_δ_one_eq
    (hcut : levelSection LevelChoice.cut ≫ H =
      moduleToLeftModule ≫ leftModuleIncl ≫ moduleToAdjunction ≫ aL) :
    appendWitness H ≫ B.curry.δ 1 =
      chainShapeMap (BarIndex.reverse ⋙ SplitIndex.forgetFirst) ≫ leftSplitIncl ≫
        Functor.whiskerLeft arrowIndexFunctor
          (leftModuleIncl ≫ moduleToAdjunction ≫ aL) := by
  refine (appendWitness_δ_one (H := H)).trans ?_
  rw [hcut, ← Category.assoc, ← Category.assoc (chainShapeMap _), ← barIncl_moduleToLeftModule,
    Category.assoc, Category.assoc]
  rfl

/-- The witnesses have constant vertices. -/
theorem hasVertices_appendWitness
    (hcut : levelSection LevelChoice.cut ≫ H =
      moduleToLeftModule ≫ leftModuleIncl ≫ moduleToAdjunction ≫ aL) :
    HasVertices (appendWitness H)
      (((levelSection LevelChoice.zero ≫ H).app (op (zeroIndex 3))).app (op ⦋0⦌)
        (MonadModulesCell.outerObject 0))
      (((levelSection LevelChoice.zero ≫ H).app (op (zeroIndex 3))).app (op ⦋0⦌)
        (MonadModulesCell.outerObject 1))
      (((leftModuleIncl ≫ moduleToAdjunction ≫ aL).app (op (zeroIndex 3))).app (op ⦋0⦌)
        (leftSplitObject 1)) := by
  have e : ∀ (k : Fin 3) (j : Fin 2),
      appendWitness H ≫ B.curry.map
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ ((SimplexCategory.δ k).toOrderHom j)).op =
      (appendWitness H ≫ B.curry.map (SimplexCategory.δ k).op) ≫
        B.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op := fun k j => by
    rw [Category.assoc, ← Functor.map_comp, ← op_comp, SimplexCategory.const_comp]
  refine ⟨?_, ?_, ?_⟩
  · refine (e 2 0).trans ?_
    rw [appendWitness_δ_two]
    exact (hasEnds_iff.1 (hasEnds_bar _)).1
  · refine (e 2 1).trans ?_
    rw [appendWitness_δ_two]
    exact (hasEnds_iff.1 (hasEnds_bar _)).2
  · refine (e 1 1).trans ?_
    rw [appendWitness_δ_one, hcut]
    refine (hasEnds_iff.1 (hasEnds_bar _)).2.trans ?_
    rfl

end HigherFusion.SplitColimits
