/-
Images of arrows of shapes with constant paths are determined by the images of their cells.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.CounitEdge

/-!
# Strict images

In a space with constant paths every point of a space of arrows is a cell with constant paths. So
two maps that agree on its cell carry it to the same point.

* `HigherFusion.SplitColimits.exists_eq_arrowAt`
* `HigherFusion.SplitColimits.objMap_twoArrow_congr`
-/

noncomputable section

open CategoryTheory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace
open scoped MonoidalCategory

namespace HigherFusion.SplitColimits

variable {n : ℕ} {S X : NUpleSimplicialSpace.{0} (n + 1)}

/-- A point of a space of arrows of a space with constant paths is its cell with constant
paths. -/
theorem exists_eq_arrowAt (hS : ∀ L, HasConstantPaths (S.obj L)) {x y : S.Obj}
    {K : (Fin n → SimplexCategory)ᵒᵖ} (p : ((S.homSpace x y).obj K) _⦋0⦌) :
    ∃ h, arrowAt (homCell p) h = p := by
  obtain ⟨e, w, hp⟩ := hoPullback.exists_eq_lift_of_hasConstantPaths ((hS _).tensor (hS _)) _ _
    (SSet.yonedaEquiv.symm p)
  have he : homCell p = e := by
    refine (congrArg homCell ((SSet.yonedaEquiv.apply_symm_apply p).symm.trans
      (congrArg SSet.yonedaEquiv hp))).trans ?_
    exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const e))
  have hw : ∀ j, cellEnd S j e = objVertex S (![x, y] j) K := by
    have h := (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv w).trans
      (congrArg SSet.yonedaEquiv (Category.id_comp _)))
    rw [SSet.yonedaEquiv_const] at h
    intro j
    fin_cases j
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  refine ⟨fun j => he ▸ hw j, homCell_injective hS (homCell_arrowAt _ _)⟩

/-- Two maps that agree on the cell of a point of a space of arrows carry it to one point. -/
theorem app_homSpaceMapOfEq_congr (hS : ∀ L, HasConstantPaths (S.obj L)) {f f' : S ⟶ X}
    {x y : S.Obj} {x' y' : X.Obj} (hx : objMap f x = x') (hy : objMap f y = y')
    (hx' : objMap f' x = x') (hy' : objMap f' y = y') {K : (Fin n → SimplexCategory)ᵒᵖ}
    (p : ((S.homSpace x y).obj K) _⦋0⦌) (h : imageCell f (homCell p) = imageCell f' (homCell p)) :
    ((homSpaceMapOfEq f hx hy).app K).app (op ⦋0⦌) p =
      ((homSpaceMapOfEq f' hx' hy').app K).app (op ⦋0⦌) p := by
  obtain ⟨hp, e⟩ := exists_eq_arrowAt hS p
  have key : ∀ {g : S ⟶ X} (hgx : objMap g x = x') (hgy : objMap g y = y'),
      ∃ hg, ((homSpaceMapOfEq g hgx hgy).app K).app (op ⦋0⦌) (arrowAt (homCell p) hp) =
        arrowAt (imageCell g (homCell p)) hg := fun hgx hgy =>
    ⟨fun j => (cellEnd_imageCell _ j (hp j)).trans
      (congrArg (fun o => objVertex X o K) (by fin_cases j <;> assumption)),
      hoPullbackFunctor_map_fibreVertex _ _ _ _ _⟩
  obtain ⟨hg, eg⟩ := key hx hy
  obtain ⟨hg', eg'⟩ := key hx' hy'
  rw [e] at eg eg'
  rw [eg, eg']
  exact arrowAt_congr h _ _

/-- Two maps that agree on the cell of an arrow between arrows carry it to one arrow. -/
theorem objMap_twoArrow_congr {S X : NUpleSimplicialSpace.{0} 3}
    (hS : ∀ L, HasConstantPaths (S.obj L)) {f f' : S ⟶ X}
    {x y : S.Obj} {x' y' : X.Obj} (hx : objMap f x = x') (hy : objMap f y = y')
    (hx' : objMap f' x = x') (hy' : objMap f' y = y') {A B : (S.homSpace x y).Obj}
    {A' B' : (X.homSpace x' y').Obj} (hA : objMap (homSpaceMapOfEq f hx hy) A = A')
    (hB : objMap (homSpaceMapOfEq f hx hy) B = B')
    (hA' : objMap (homSpaceMapOfEq f' hx' hy') A = A')
    (hB' : objMap (homSpaceMapOfEq f' hx' hy') B = B')
    (r : ((S.homSpace x y).homSpace A B).Obj)
    (h : imageCell f (twoCell r) = imageCell f' (twoCell r)) :
    objMap (homSpaceMapOfEq (homSpaceMapOfEq f hx hy) hA hB) r =
      objMap (homSpaceMapOfEq (homSpaceMapOfEq f' hx' hy') hA' hB') r :=
  app_homSpaceMapOfEq_congr (S := S.homSpace x y) (hasConstantPaths_homSpace _ hS x y) hA hB hA'
    hB' r (app_homSpaceMapOfEq_congr hS hx hy hx' hy'
      (homCell (S := S.homSpace x y) (x := A) (y := B) (K := op (zeroIndex 1)) r) h)

end HigherFusion.SplitColimits

end
