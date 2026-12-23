/-
The disc in the truncation of a theory and in the theory.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.DoubleArrow
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.LiftedTarget
import Canon.Lemmas.HigherCat.LoopComparisonCell

/-!
# From the loops of a lifted theory to the theory

The value of the truncation of a theory at the disc is a 1-morphism of loops, so a 2-morphism of the
target of the lifted theory, with the component of the lift of the value of the theory.  The
categories of 2-morphisms around both are equivalent, and the values correspond.

## Main statements

* `FurtherProofs.TVRT.exists_equivalence_loops`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherCat.Bridge
  HigherBord HigherFusion
open CobordismLurie (liftGamma)
open TensorCat.TCPresentation (homSpaceArrow doubleArrowMap)

noncomputable section

namespace FurtherProofs.TVRT

universe v

/-- Maps commute with taking the 2-morphisms underneath. -/
theorem objMap_doubleArrowMap_map {X Y : NUpleSimplicialSpace.{1} 3} (φ : X ⟶ Y) {a b : X.Obj}
    {f g : (X.homSpace a b).Obj} (d : ((X.homSpace a b).homSpace f g).Obj) :
    objMap (doubleArrowMap Y (objMap (homSpaceMap φ a b) f) (objMap (homSpaceMap φ a b) g))
        (objMap (homSpaceMap (homSpaceMap φ a b) f g) d) =
      objMap ((curryMap ((curryMap φ).app (op ⦋1⦌))).app (op ⦋1⦌))
        (objMap (doubleArrowMap X f g) d) := by
  have h := objMap_homSpaceArrow_map (homSpaceMap φ a b) d
  have e : homSpaceMap φ a b ≫ homSpaceArrow Y (objMap φ a) (objMap φ b) =
      homSpaceArrow X a b ≫ (curryMap φ).app (op ⦋1⦌) :=
    NatTrans.ext (funext fun k => homSpaceMap_app_comp_fst φ a b k)
  refine (congrArg (objMap ((curryMap (homSpaceArrow Y _ _)).app (op ⦋1⦌))) h).trans ?_
  exact congrArg (fun t => objMap ((curryMap t).app (op ⦋1⦌)) (objMap (homSpaceArrow _ f g) d)) e

/-- A levelwise equivalence of complete 3-fold Segal spaces is an equivalence on categories of
2-morphisms. -/
theorem isEquivalence_map_homSpaceMap₂ {X Y : NUpleSimplicialSpace.{v} 3}
    (hX : IsCompleteNFoldSegal X) (hY : IsCompleteNFoldSegal Y) (φ : X ⟶ Y)
    (hφ : ∀ k, IsWeakEquivalence (φ.app k)) {a b : X.Obj} (f g : (X.homSpace a b).Obj) :
    (hoCat.map (homSpaceMap (homSpaceMap φ a b) f g)).IsEquivalence := by
  have hV := isCompleteNFoldSegal_homSpace hX a b
  have hW := isCompleteNFoldSegal_homSpace hY (objMap φ a) (objMap φ b)
  have hP := isCompleteNFoldSegal_homSpace hV f g
  have hQ := isCompleteNFoldSegal_homSpace hW (objMap (homSpaceMap φ a b) f)
    (objMap (homSpaceMap φ a b) g)
  exact (isEquivalence_hoCat_map_of_levelwise (homSpaceMap (homSpaceMap φ a b) f g)
    (fun L => hP.2.1 L.unop) (fun L => hQ.2.1 L.unop)
    (isWeakEquivalence_homSpaceMapOfEq_app _ rfl rfl (fun L => hV.2.1 L.unop)
      (fun L => hW.2.1 L.unop) (isWeakEquivalence_homSpaceMapOfEq_app φ rfl rfl
        (fun L => hX.2.1 L.unop) (fun L => hY.2.1 L.unop) hφ))).2 hQ.1.isSegalSpace_zeroSlice

/-- The categories of 2-morphisms of a small 3-category are those of every 3-category equivalent to
its lift, around 2-morphisms in one component. -/
theorem exists_equivalence_of_lift {X : NUpleSimplicialSpace.{0} 3} (hX : IsCompleteNFoldSegal X)
    {Y : NUpleSimplicialSpace.{1} 3} (hY : IsCompleteNFoldSegal Y) (φ : liftedUple X ⟶ Y)
    (hφ : ∀ k, IsWeakEquivalence (φ.app k)) {a b : X.Obj} {f g : (X.homSpace a b).Obj}
    (d : ((X.homSpace a b).homSpace f g).Obj) {r s : Y.Obj} {x y : (Y.homSpace r s).Obj}
    (l : ((Y.homSpace r s).homSpace x y).Obj)
    (h : SSet.π₀.mk (objMap (doubleArrowMap Y x y) l) =
      SSet.π₀.mk (objMap ((curryMap ((curryMap φ).app (op ⦋1⦌))).app (op ⦋1⦌))
        (ULift.up (objMap (doubleArrowMap X f g) d)))) :
    ∃ F : hoCat ((Y.homSpace r s).homSpace x y) ⥤ hoCat ((X.homSpace a b).homSpace f g),
      F.IsEquivalence ∧ Nonempty (F.obj (hoCat.mk l) ≅ hoCat.mk d) := by
  obtain ⟨a', b', f', g', d', hd', F, hF, ⟨i⟩⟩ := exists_equivalence_liftedUple hX d
  have hL := CobordismLurie.AnyUniverse.isCompleteNFoldSegal_uliftFunctor.{1} hX
  obtain ⟨P, hP, ⟨j⟩⟩ := exists_equivalence_of_doubleArrow hY l
    (objMap (homSpaceMap (homSpaceMap φ a' b') f' g') d')
    (h.trans (congrArg SSet.π₀.mk ((objMap_doubleArrowMap_map φ d').trans (congrArg _ hd')).symm))
  let G := hoCat.map (homSpaceMap (homSpaceMap φ a' b') f' g')
  have hG : G.IsEquivalence := isEquivalence_map_homSpaceMap₂ hL hY φ hφ f' g'
  exact ⟨P ⋙ G.inv ⋙ F, inferInstance,
    ⟨F.mapIso (G.inv.mapIso j ≪≫ (G.asEquivalence.unitIso.app (hoCat.mk d')).symm) ≪≫ i⟩⟩

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The value of the truncation at the disc is the value of the strict model at the disc. -/
theorem toCell_liftedTruncation (Z : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj) :
    ((iteratedLooping.toCell 1 ((symmMonoidalFun.resolution (liftGamma.{1} A)).obj (1 : ℕ))
        (gammaBase (symmMonoidalFun.resolution (liftGamma.{1} A))
          (objMap ((symmMonoidalFun.strictify (liftedTheory Z)).app (0 : ℕ)) emptyBordBase) (1 : ℕ))
        loopArrowLevel).app (op ⦋0⦌)
      ((symmMonoidalFun.evalAt (truncationTarget emptyBordBase (liftedTheory Z)) (op _)
        boundingDiscLoop.{1}).app (op ⦋0⦌) (liftedTruncation Z))) =
    (((symmMonoidalFun.strictify (liftedTheory Z)).app (1 : ℕ)).app
      (op ((consFunctor 2).obj (⦋1⦌, loopArrowLevel)))).app (op ⦋0⦌) (ULift.up discVertex) := by
  let S := symmMonoidalFun.strictify (liftedTheory Z)
  have h₁ := symmMonoidalFun.evalAt_ofNatTrans (loopGammaMap 1 S (e := emptyBordBase) rfl) (op _)
    boundingDiscLoop.{1}
  have h₂ := congrArg (fun t => t.app (op ⦋0⦌) boundingDiscLoop.{1})
    (iteratedLoopingMap_comp_toCell 1 (S.app (1 : ℕ))
      (objMap_app_gammaBase_of_eq S (e := emptyBordBase) rfl (1 : ℕ)) loopArrowLevel)
  exact (congrArg _ h₁).trans (h₂.trans (congrArg ((S.app (1 : ℕ)).app _ |>.app (op ⦋0⦌))
    (toCell_loopCellOfEmptyEnds discVertex hasEmptyEndsAt_discVertex)))

/-- `exists_equivalence_of_lift` for the 2-morphisms between loops at the unit. -/
theorem exists_equivalence_of_loop {X : NUpleSimplicialSpace.{0} 3} (hX : IsCompleteNFoldSegal X)
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{1} (2 + 1)} (hD : IsCompleteNFoldSegal (D.obj (1 : ℕ)))
    (e : (D.obj (0 : ℕ)).Obj) (φ : liftedUple X ⟶ D.obj (1 : ℕ))
    (hφ : ∀ k, IsWeakEquivalence (φ.app k)) {a b : X.Obj} {f g : (X.homSpace a b).Obj}
    (d : ((X.homSpace a b).homSpace f g).Obj) {x y : ((loopGamma 1 D e).obj (1 : ℕ)).Obj}
    (l : (((loopGamma 1 D e).obj (1 : ℕ)).homSpace x y).Obj)
    (h : SSet.π₀.mk ((iteratedLooping.toCell 1 (D.obj (1 : ℕ)) (gammaBase D e (1 : ℕ))
        loopArrowLevel).app (op ⦋0⦌) (objMap (homSpaceArrow _ x y) l)) =
      SSet.π₀.mk ((φ.app (op ((consFunctor 2).obj (⦋1⦌, loopArrowLevel)))).app (op ⦋0⦌)
        (ULift.up (objMap (doubleArrowMap X f g) d)))) :
    ∃ F : hoCat (((loopGamma 1 D e).obj (1 : ℕ)).homSpace x y) ⥤
        hoCat ((X.homSpace a b).homSpace f g),
      F.IsEquivalence ∧ Nonempty (F.obj (hoCat.mk l) ≅ hoCat.mk d) :=
  exists_equivalence_of_lift hX hD φ hφ d (r := gammaBase D e (1 : ℕ)) (s := gammaBase D e (1 : ℕ))
    (x := x) (y := y) l h

/-- The 1-morphisms of loops around the value of the truncation at the disc are the 2-morphisms
around the value of the theory. -/
theorem exists_equivalence_loops (hA : IsCompleteNFoldSegal (A.obj (1 : ℕ)))
    (Z : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj) {a b : (A.obj (1 : ℕ)).Obj}
    {f g : ((A.obj (1 : ℕ)).homSpace a b).Obj}
    (d : (((A.obj (1 : ℕ)).homSpace a b).homSpace f g).Obj)
    (hd : SSet.π₀.mk (objMap (doubleArrowMap (A.obj (1 : ℕ)) f g) d) =
      SSet.π₀.mk ((symmMonoidalFun.evalAt A (op _) discVertex).app (op ⦋0⦌) Z))
    {x y : ((truncationTarget emptyBordBase (liftedTheory Z)).obj (1 : ℕ)).Obj}
    (l : (((truncationTarget emptyBordBase (liftedTheory Z)).obj (1 : ℕ)).homSpace x y).Obj)
    (hl : objMap (homSpaceArrow _ x y) l =
      (symmMonoidalFun.evalAt _ (op _) boundingDiscLoop.{1}).app (op ⦋0⦌) (liftedTruncation Z)) :
    ∃ F : hoCat (((truncationTarget emptyBordBase (liftedTheory Z)).obj (1 : ℕ)).homSpace x y) ⥤
        hoCat (((A.obj (1 : ℕ)).homSpace a b).homSpace f g),
      F.IsEquivalence ∧ Nonempty (F.obj (hoCat.mk l) ≅ hoCat.mk d) := by
  let r := symmMonoidalFun.resolutionUnit (liftGamma.{1} A)
  refine exists_equivalence_of_loop hA (isCompleteNFoldSegal_liftedTarget hA) _ (r.app (1 : ℕ))
    (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app _ (1 : ℕ)) d l ?_
  rw [hl]
  refine (congrArg SSet.π₀.mk (toCell_liftedTruncation Z)).trans
    ((π₀_mk_strictify_liftedTheory Z _ discVertex).trans ?_)
  exact congrArg (fun t => SSet.mapπ₀ ((r.app (1 : ℕ)).app _)
    (CobordismLurie.AnyUniverse.uliftπ₀.{1} t)) hd.symm

end FurtherProofs.TVRT
