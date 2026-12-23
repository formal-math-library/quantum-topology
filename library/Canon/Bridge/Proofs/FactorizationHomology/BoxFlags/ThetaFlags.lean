import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.ChainFibre
import Canon.Bridge.Proofs.InfinityCat.ClassificationComparison

/-!
# Flags in the classifying diagram of the little cubes

On flags, which are the cells of the identity maps, the evaluation of cells is the reading of
boxes in little cubes, applied to the chain of families of boxes of the flag.

## Main results

* `FactorizationHomology.ChainLevels.cellEval_ofFlags`
* `FactorizationHomology.ChainLevels.curry_cellEval_ofFlags`
-/

open CategoryTheory SSet Simplicial Opposite MonoidalCategory MonoidalClosed InfinityCat

noncomputable section

namespace FactorizationHomology.ChainLevels

variable {n k : ℕ} {x : ComposableArrows FinPtd.{0} k}

/-- Morphisms of families with the same boxes and the same map of indices are read alike. -/
theorem toCubeFam_map_congr {m m' : ℕ} {b c : Fin m → RnBox n} {b' c' : Fin m' → RnBox n}
    (h : b = c) (h' : b' = c') (f : BoxTuple.of b ⟶ BoxTuple.of b')
    (g : BoxTuple.of c ⟶ BoxTuple.of c') (e : f.1 = g.1) :
    (BoxTuple.toCubeFam n).map f = (BoxTuple.toCubeFam n).map g := by
  subst h h'
  rw [BoxTuple.hom_ext e]

/-- Across identity maps a crossing is the reading of a morphism of families of boxes. -/
theorem crossHom_one {z z' : ChainIndex x → RnBox n} {r r' : Fin (k + 1)}
    (hA : (chainForest x).Carries z 1) (hz : z ≤ z') (h : r ≤ r')
    (g : BoxTuple.of (fun a : Fin (x.obj r).card => z ⟨r, a⟩) ⟶
      BoxTuple.of fun a : Fin (x.obj r').card => z' ⟨r', a⟩) (e : g.1 = chainMap x h) :
    crossHom hA hz h = (BoxTuple.toCubeFam n).map g :=
  toCubeFam_map_congr (funext fun a => by simp [BoxForest.toRoot_one])
    (funext fun a => by simp [BoxForest.toRoot_one]) (cross hA hz h) g e.symm

variable (n x) in
/-- On flags the evaluation of cells reads the boxes in little cubes. -/
theorem cellEval_ofFlags :
    (Δ[k] : SSet.{0}) ◁ (chainForest x).ofFlags n ≫ cellEval n x =
      (Δ[k] : SSet.{0}) ◁ nerveMap (flagLevel n x) ≫
        evalChain (BoxTuple.reindexing (n := n)) (op ⦋k⦌) ≫
          nerveMap (BoxTuple.toCubeFam n) ≫ LittleCubesOperad.ofNerve n := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨θ, F⟩ => ?_
  let S : Crossing n x d.unop.len := cellCrossing n x θ (((chainForest x).ofFlags n).app d F)
  have hS : ∀ t, S.assign t = 1 := fun t =>
    BoxForest.oneSimplices_apply (n := n) (ι := ChainIndex x) F t
  have hA : ∀ i, (chainForest x).Carries (S.tuple i) 1 := fun i =>
    ((chainForest x).carries_one_iff _).2 ((F : ComposableArrows _ _).obj i).2
  refine (S.toSimplex_of_const 1 hS hA).trans (congrArg ((LittleCubesOperad.ofNerve n).app d) ?_)
  refine CategoryTheory.Functor.ext (fun i => rfl) fun i j f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine crossHom_one _ _ _ _ (funext fun a => ?_)
  show (chainMap x (S.level.monotone (leOfHom f)) a).bind some = _
  simp

/-- Hence the map of flags to the maps out of the simplex is that of their chains. -/
theorem curry_cellEval_ofFlags :
    (chainForest x).ofFlags n ≫ curry (cellEval n x) =
      nerveMap (flagLevel n x) ≫ curry (evalChain (BoxTuple.reindexing (n := n)) (op ⦋k⦌) ≫
        nerveMap (BoxTuple.toCubeFam n) ≫ LittleCubesOperad.ofNerve n) := by
  rw [← curry_natural_left, cellEval_ofFlags, curry_natural_left]

end FactorizationHomology.ChainLevels

end
