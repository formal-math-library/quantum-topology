/-
Pinned triangles of composition witnesses commute with maps.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.AdjointPairs

/-!
# Pinned triangles and maps

The pinned triangle of the image of a composition witness is the image of its pinned triangle.

* `BraidedDualizability.Reading.pinComp_comp_pinnedMap`
-/

universe v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismGeneral.Algebras

namespace BraidedDualizability.Reading

variable {n : ℕ} {P C : NUpleSimplicialSpace.{v} (n + 2)}

/-- Pinned triangles commute with maps. -/
theorem pinComp_comp_pinnedMap (γ : P ⟶ C) (x y z : P.Obj) :
    zeroSliceMap' (compSpaceMap γ x y z) ≫ pinComp C (objMap γ x) (objMap γ y) (objMap γ z) =
      pinComp P x y z ≫ (Bridge.pinnedMap (cellsMap 1 γ)).app (op ⦋2⦌) := by
  refine NatTrans.ext (funext fun b => ?_)
  change (zeroSliceMap' (compSpaceMap γ x y z)).app b ≫ (pinComp C _ _ _).app b =
    (pinComp P x y z).app b ≫ ((Bridge.pinnedMap (cellsMap 1 γ)).app (op ⦋2⦌)).app b
  dsimp only [compSpaceMap, pinComp, Bridge.pinnedMap, hoPullbackFunctor.map, zeroSliceMap',
    Bridge.pinned, hoPullbackRows, hoPullbackRows.map, Functor.whiskerLeft_app]
  erw [hoPullback.map_comp, hoPullback.map_comp]
  · refine hoPullback.map_congr _ _ ?_ ?_ ?_
    · exact cellsLevel_comp_cellsMap γ (op ⦋2⦌) b
    · refine ((Category.id_comp _).trans ?_)
      refine Eq.trans ?_ (SSet.const_comp _ _).symm
      refine congrArg SSet.const (funext fun (v : Fin 3) => ?_)
      fin_cases v
      exacts [(mapPoint_levelObject γ x).symm, (mapPoint_levelObject γ y).symm,
        (mapPoint_levelObject γ z).symm]
    · refine vertexPower.hom_ext fun (v : Fin 3) => ?_
      have e := cellsLevel_comp_cellsMap γ (op ⦋0⦌) b
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (vertexPower.lift_π (a := op ⦋2⦌) _ v)).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (vertexPower.map_π (a := op ⦋2⦌) _ v)).trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ _) (vertexPower.lift_π (a := op ⦋2⦌) _ v))))).symm))
      fin_cases v
      · exact congrArg (CartesianMonoidalCategory.fst _ _ ≫ ·) e
      · exact congrArg ((CartesianMonoidalCategory.snd _ _ ≫
          CartesianMonoidalCategory.fst _ _) ≫ ·) e
      · exact congrArg ((CartesianMonoidalCategory.snd _ _ ≫
          CartesianMonoidalCategory.snd _ _) ≫ ·) e
  all_goals
    rw [← NatTrans.comp_app, ← NatTrans.comp_app]
    congr 1
    all_goals ext : 1
    all_goals simp [objPoint_comp_curryMap]
    all_goals rfl

end BraidedDualizability.Reading
