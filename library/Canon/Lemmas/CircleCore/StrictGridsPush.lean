import Canon.Lemmas.CircleCore.StrictGrids

/-!
# Strict grids under maps

A map of multiple simplicial spaces that carries `x` to `x'` carries strict grids at `x` to strict
grids at `x'`, compatibly with their cells and with all double loops.

## Main definition

* `AdditionalLemmas.CircleCore.strictGrids.push`

## Main result

* `AdditionalLemmas.CircleCore.toLoops_comp_loopMap`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherFusion

noncomputable section

namespace AdditionalLemmas.CircleCore

section Chains

variable {n : ℕ} {Y Y' : NUpleSimplicialSpace.{u} (n + 1)} (g : Y ⟶ Y') {y : Y.Obj} {y' : Y'.Obj}
  (h : objMap g y = y')

/-- Strict chains of identities go to strict chains of identities. -/
theorem objMap_push_strictIdentities (a : SimplexCategory) :
    objMap (strictChains.push g h a) (strictIdentities y a) = strictIdentities y' a := by
  subst h
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  have h : degenerateChain y a ≫ strictChains.push g rfl a = degenerateChain (objMap g y) a := by
    rw [← cancel_mono (strictChains.ι _ a)]
    refine (Category.assoc (Y.objPoint y) _ _).trans
      ((congrArg (Y.objPoint y ≫ ·) (curryMap_naturality g _)).trans ?_)
    rw [← Category.assoc, objPoint_comp_curryMap]
    rfl
  exact NatTrans.congr_app h _

end Chains

variable {n : ℕ} {X X' : NUpleSimplicialSpace.{u} (n + 3)} (g : X ⟶ X') {x : X.Obj} {x' : X'.Obj}
  (h : objMap g x = x')

/-- The map induced on strict grids by a map that carries `x` to `x'`. -/
def strictGrids.push (a b : SimplexCategory) : strictGrids x a b ⟶ strictGrids x' a b :=
  strictChains.push (strictChains.push g h a) (objMap_push_strictIdentities g h a) b

/-- The underlying cells. -/
theorem strictGrids.push_ι (a b : SimplexCategory) :
    strictGrids.push g h a b ≫ strictGrids.ι a b =
      strictGrids.ι a b ≫ (curryMap ((curryMap g).app (op a))).app (op b) :=
  rfl

/-- Maps that compose to the identity do so on strict grids. -/
theorem strictGrids.push_comp_push_eq_id {g' : X' ⟶ X} (hg : g ≫ g' = 𝟙 X) (h' : objMap g' x' = x)
    (a b : SimplexCategory) :
    strictGrids.push g h a b ≫ strictGrids.push g' h' a b = 𝟙 _ := by
  have hc := congrArg (fun t => (curryMap ((curryMap t).app (op a))).app (op b)) hg
  simp only [curryMap_comp, NatTrans.comp_app, curryMap_id, NatTrans.id_app] at hc
  rw [← cancel_mono (strictGrids.ι a b), Category.assoc, strictGrids.push_ι, ← Category.assoc,
    strictGrids.push_ι, Category.assoc, hc, Category.comp_id, Category.id_comp]

/-- Strict grids as grids, under maps. -/
theorem toGrids_comp_gridPush (a b : SimplexCategory) :
    toGrids a b ≫ gridPush g h a b = strictGrids.push g h a b ≫ toGrids a b := by
  have h₁ : endChainsPush (toEndChains a) (objMap_toEndChains x a) b ≫ gridPush g h a b =
      endChainsPush (strictChains.push g h a) (objMap_push_strictIdentities g h a) b ≫
        endChainsPush (toEndChains a) (objMap_toEndChains x' a) b :=
    (endChainsPush_comp _ _ _ _ b).trans (Eq.trans
      (endChainsPush_congr (toEndChains_comp_push g h a) _ _ b) (endChainsPush_comp _ _ _ _ b).symm)
  refine (Category.assoc _ _ _).trans ((congrArg (toEndChains b ≫ ·) h₁).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ endChainsPush _ _ b)
    (toEndChains_comp_push _ (objMap_push_strictIdentities g h a) b)).trans (Category.assoc _ _ _))

/-- **Strict double loops as double loops, under maps.** -/
theorem toLoops_comp_loopMap :
    toLoops ≫ loopMap g h = strictGrids.push g h ⦋1⦌ ⦋1⦌ ≫ toLoops := by
  have h₁ := chainEdge_comp_homSpaceMapOfEq (homSpaceMapOfEq g h h)
    (objMap_homSpaceMapOfEq_idHom g h) (𝟙 ⦋1⦌)
  have h₂ := gridColumn_comp_endChainsPush g h (b := ⦋1⦌) (𝟙 ⦋1⦌)
  have h₃ := toGrids_comp_gridPush g h ⦋1⦌ ⦋1⦌
  rw [toLoops, toLoops, Category.assoc, Category.assoc, h₁, reassoc_of% h₂, reassoc_of% h₃]

end AdditionalLemmas.CircleCore
