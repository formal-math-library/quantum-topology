/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Autonomous.ListSlide
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.MoveSlabs

/-!
# Sliding a strand past a turn

A strand that crosses one leg of a cup or a cap crosses the other leg instead when the turn is
moved to its other side, and a coupon commutes with a crossing to its right.  Hence the drawings
of the three cells of the moves `{0, 1}`, `{3, 4}`, which turn the strands beside the others,
have the same composites of slabs as those which turn them between.

## Main results

* `DefectTQFT.SurgeryHQFT.couponSlab_crossSlab`: a coupon and a crossing to its right.
* `DefectTQFT.SurgeryHQFT.cupSlab_crossSlab`, `DefectTQFT.SurgeryHQFT.crossSlab_capSlab`: the
  slides.
* `DefectTQFT.SurgeryHQFT.cupSlab_couponSlab_crossSlab`,
  `DefectTQFT.SurgeryHQFT.crossSlab_couponSlab_capSlab`: the slides through a coupon.
-/

open CategoryTheory MonoidalCategory Autonomous
open TangleB.RibbonCat (signedObj)

universe v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
  [RightRigidCategory D] (θ : 𝟭 D ≅ 𝟭 D) (l : List (D × Bool)) (p d : Bool) (V : D)
  (y t e : D × Bool) (r : List (D × Bool))

/-- A coupon commutes with a crossing to its right. -/
theorem couponSlab_crossSlab (a b : List (D × Bool))
    (f : RibbonGraphB.tensorList (a.map signedObj) ⟶ RibbonGraphB.tensorList (b.map signedObj)) :
    listWhiskerLeft signedObj l (couponSlab [] a b (y :: t :: r) f) ≫
        listWhiskerLeft signedObj l (crossSlab b p y t r) =
      listWhiskerLeft signedObj l (crossSlab a p y t r) ≫
        listWhiskerLeft signedObj l (couponSlab [] a b (t :: y :: r) f) := by
  rw [← listWhiskerLeft_comp, ← listWhiskerLeft_comp]
  exact congrArg _ (appIso_conj_listWhiskerLeft signedObj _ _)

/-- A strand slides past a cup. -/
@[reassoc]
theorem cupSlab_crossSlab :
    listWhiskerLeft signedObj l (cupSlab θ [] V d (y :: r)) ≫
        listWhiskerLeft signedObj l (crossSlab [(V, d)] p (V, !d) y r) =
      listWhiskerLeft signedObj l (cupSlab θ [y] V d r) ≫
        listWhiskerLeft signedObj l (crossSlab [] (!p) y (V, d) ((V, !d) :: r)) := by
  rw [← listWhiskerLeft_comp, ← listWhiskerLeft_comp]
  exact congrArg _ (insertMap_crossing signedObj p y (V, d) (V, !d) _ r)

/-- A strand slides past a cap. -/
@[reassoc]
theorem crossSlab_capSlab :
    listWhiskerLeft signedObj l (crossSlab [(V, !d)] p y (V, d) r) ≫
        listWhiskerLeft signedObj l (capSlab θ [] V d (y :: r)) =
      listWhiskerLeft signedObj l (crossSlab [] (!p) (V, !d) y ((V, d) :: r)) ≫
        listWhiskerLeft signedObj l (capSlab θ [y] V d r) := by
  rw [← listWhiskerLeft_comp, ← listWhiskerLeft_comp]
  exact congrArg _ (crossing_removeMap signedObj p y (V, !d) (V, d) _ r)

/-- A strand slides past a cup whose left leg enters a coupon. -/
@[reassoc]
theorem cupSlab_couponSlab_crossSlab (b : List (D × Bool))
    (f : RibbonGraphB.tensorList ([e, (V, d)].map signedObj) ⟶
      RibbonGraphB.tensorList (b.map signedObj)) :
    listWhiskerLeft signedObj l (cupSlab θ [e] V d (y :: r)) ≫
        listWhiskerLeft signedObj l (couponSlab [] [e, (V, d)] b ((V, !d) :: y :: r) f) ≫
        listWhiskerLeft signedObj l (crossSlab b p (V, !d) y r) =
      listWhiskerLeft signedObj l (cupSlab θ [e, y] V d r) ≫
        listWhiskerLeft signedObj l (crossSlab [e] (!p) y (V, d) ((V, !d) :: r)) ≫
        listWhiskerLeft signedObj l (couponSlab [] [e, (V, d)] b (y :: (V, !d) :: r) f) := by
  have h := congrArg (listWhiskerLeft signedObj l) (cupSlab_crossSlab θ [e] p d V y r)
  rw [listWhiskerLeft_comp, listWhiskerLeft_comp] at h
  exact (congrArg (_ ≫ ·) (couponSlab_crossSlab l p (V, !d) y r _ b f)).trans
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)).trans (Category.assoc _ _ _))

/-- A strand slides past a cap whose left leg leaves a coupon. -/
theorem crossSlab_couponSlab_capSlab (a : List (D × Bool))
    (f : RibbonGraphB.tensorList (a.map signedObj) ⟶
      RibbonGraphB.tensorList ([e, (V, !d)].map signedObj)) :
    listWhiskerLeft signedObj l (crossSlab a p y (V, d) r) ≫
        listWhiskerLeft signedObj l (couponSlab [] a [e, (V, !d)] ((V, d) :: y :: r) f) ≫
        listWhiskerLeft signedObj l (capSlab θ [e] V d (y :: r)) =
      listWhiskerLeft signedObj l (couponSlab [] a [e, (V, !d)] (y :: (V, d) :: r) f) ≫
        listWhiskerLeft signedObj l (crossSlab [e] (!p) (V, !d) y ((V, d) :: r)) ≫
        listWhiskerLeft signedObj l (capSlab θ [e, y] V d r) := by
  have h := congrArg (listWhiskerLeft signedObj l) (crossSlab_capSlab θ [e] p d V y r)
  rw [listWhiskerLeft_comp, listWhiskerLeft_comp] at h
  exact (((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (couponSlab_crossSlab l p y (V, d) r a _ f).symm)).trans
      (Category.assoc _ _ _)).trans (congrArg (_ ≫ ·) h)

end DefectTQFT.SurgeryHQFT

end
