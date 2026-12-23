import Canon.HigherCat.HoCat
import Canon.Lemmas.HigherCat.EdgeClass
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.HoPullbackLift

/-!
# Strict edges

Where the ends of edges are a fibration the morphisms of the homotopy category of a Segal space
are classes of edges with the given ends; maps send classes of edges to those of their images.

## Main results

* `HigherFusion.SplitColimits.exists_homOfEdge_eq`
* `HigherFusion.SplitColimits.map_homOfEdge`
-/

noncomputable section

open CategoryTheory Simplicial Opposite Limits HigherCat
open HomotopicalAlgebra SSet.modelCategoryQuillen
open CartesianMonoidalCategory (lift)

namespace HigherFusion.SplitColimits

/-- Where the ends are a fibration every component of a space of arrows has a strict edge. -/
theorem exists_point_π₀_eq {Y : SimplicialObject SSet.{0}} [Fibration
      (lift (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))]
    {x y : (Y _⦋0⦌) _⦋0⦌} (a : (HigherCat.mapSpace Y x y) _⦋0⦌) :
    ∃ (e : (Y _⦋1⦌) _⦋0⦌) (hx : edgeSource Y e = x) (hy : edgeTarget Y e = y),
      SSet.π₀.mk (mapSpace.point Y e hx hy) = SSet.π₀.mk a := by
  let p := lift (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
  let g : Δ[0] ⟶ _ := lift (SSet.const x) (SSet.const y)
  obtain ⟨c, hc⟩ := (isWeakEquivalence_hoPullback_lift_of_fibration_fst
    (IsPullback.of_hasPullback p g)).bijective_mapπ₀.surjective (SSet.π₀.mk a)
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨ζ, rfl⟩ := SSet.yonedaEquiv.surjective z
  let e : (Y _⦋1⦌) _⦋0⦌ := SSet.yonedaEquiv (ζ ≫ pullback.fst p g)
  have he : SSet.const e = ζ ≫ pullback.fst p g :=
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const e)
  have hends : (p.app (op ⦋0⦌)) e = (x, y) := by
    have h₁ : ζ ≫ pullback.fst p g ≫ p = g := by
      rw [pullback.condition, ← Category.assoc]
      exact (congrArg (· ≫ g) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans
        (Category.id_comp g)
    refine (SSet.yonedaEquiv_comp _ p).symm.trans ?_
    rw [Category.assoc, h₁]
    exact Prod.ext (SSet.yonedaEquiv_const x) (SSet.yonedaEquiv_const y)
  refine ⟨e, congrArg Prod.fst hends, congrArg Prod.snd hends, Eq.trans ?_ hc⟩
  refine congrArg SSet.π₀.mk (Eq.trans ?_ (SSet.yonedaEquiv_comp ζ _))
  refine congrArg SSet.yonedaEquiv ?_
  exact (hoPullback.lift_congr _ he (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).trans
    (hoPullback.comp_lift _ ζ).symm

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{0} (n + 1)}

/-- **Morphisms are classes of strict edges**, in a Segal space where the ends of edges are a
fibration. -/
theorem exists_homOfEdge_eq (h : IsSegalSpace X.zeroSlice) [Fibration
      (lift (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))]
    {x y : X.Obj} (f : hoCat.mk x ⟶ hoCat.mk y) :
    ∃ e hs ht, hoCat.homOfEdge (x := x) (y := y) e hs ht = f := by
  obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq h f
  obtain ⟨e, hs, ht, he⟩ := exists_point_π₀_eq (Y := X.zeroSlice) (x := X.objZero x)
    (y := X.objZero y) a
  exact ⟨e, hs, ht, hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq he)⟩

/-- A map acts on the levels over the later indices zero. -/
abbrev zeroSliceMap (f : X ⟶ Y) : X.zeroSlice ⟶ Y.zeroSlice :=
  Functor.whiskerRight (NUpleSimplicialSpace.curryMap f)
    ((evaluation _ _).obj (op (zeroIndex n)))

/-- It sends objects to their images. -/
theorem zeroSliceMap_objZero (f : X ⟶ Y) (x : X.Obj) :
    ((zeroSliceMap f).app (op ⦋0⦌)).app (op ⦋0⦌) (X.objZero x) =
      Y.objZero (NUpleSimplicialSpace.objMap f x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (f.naturality (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op) (op ⦋0⦌)) x

/-- The functor of a map sends the class of an edge to that of its image. -/
theorem map_homOfEdge (f : X ⟶ Y) {x y : X.Obj} (e : (X.zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource X.zeroSlice e = X.objZero x) (ht : edgeTarget X.zeroSlice e = X.objZero y) :
    (hoCat.map f).map (hoCat.homOfEdge e hs ht) =
      hoCat.homOfEdge (x := NUpleSimplicialSpace.objMap f x)
        (y := NUpleSimplicialSpace.objMap f y)
        (((zeroSliceMap f).app (op ⦋1⦌)).app (op ⦋0⦌) e)
        ((edgeSource_map (zeroSliceMap f) e).trans
          ((congrArg _ hs).trans (zeroSliceMap_objZero f x)))
        ((edgeTarget_map (zeroSliceMap f) e).trans
          ((congrArg _ ht).trans (zeroSliceMap_objZero f y))) := by
  refine (hoCat.map_map_homMk f _).trans
    (congrArg (fun t => hoCat.homMk (x := NUpleSimplicialSpace.objMap f x)
      (y := NUpleSimplicialSpace.objMap f y) t) ?_)
  dsimp only [NUpleSimplicialSpace.objMap, NUpleSimplicialSpace.homSpaceMap,
    hoPullbackFunctor.map]
  exact congrArg SSet.yonedaEquiv ((hoPullback.lift_map _ _ _ _ _ _).trans
    (hoPullback.lift_congr _ (SSet.const_comp _ _) (Category.comp_id _)))

end HigherFusion.SplitColimits
