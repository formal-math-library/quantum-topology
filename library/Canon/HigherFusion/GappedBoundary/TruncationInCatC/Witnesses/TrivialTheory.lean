import Canon.HigherCat.LoopGamma.Sanity
import Canon.HigherCat.TrivialTheory.Sanity
import Canon.HigherFusion.GappedBoundary.CircleTheory.Sanity

/-!
# Trivial theories on the bordisms of dimensions one to three

* `HigherFusion.isTrivialTheory_loopGammaMap`: the looping of a map that factors through a functor
  with one-point levels gives a trivial theory.
* `HigherFusion.isPointedCircleValue_of_isTrivialTheory`: in a presented `Cat_ℂ` the value of a
  trivial theory at the bounding circle is the category of vector spaces, with the line.
-/

noncomputable section

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace TensorCat

open TensorCat.TCPresentation (homSpaceArrow)

/-- A natural transformation that factors through a functor with one-point levels gives a trivial
theory. -/
theorem isTrivialTheory_ofNatTrans_comp {n : ℕ} {F Q K : SegalGamma ⥤ NUpleSimplicialSpace.{1} n}
    (hQ : ∀ m k, Nonempty (IsTerminal ((Q.obj m).obj k))) (f : F ⟶ Q) (g : Q ⟶ K) :
    symmMonoidalFun.IsTrivialTheory (symmMonoidalFun.ofNatTrans (f ≫ g)) := by
  let s : pointGamma n ⟶ Q :=
    { app := fun m =>
        { app := fun k => (hQ m k).some.from _
          naturality := fun _ k _ => (hQ m k).some.hom_ext _ _ }
      naturality := fun _ m _ => by
        ext k : 2
        exact (hQ m k).some.hom_ext _ _ }
  have h : f = toPointGamma F ≫ s := by
    ext m k : 4
    exact (hQ m k).some.hom_ext _ _
  rw [h, Category.assoc]
  exact ⟨s ≫ g, IsEquivalentObj.refl _ _⟩

/-- So does the looping of such a transformation of `Γ`-objects. -/
theorem isTrivialTheory_loopGammaMap {n : ℕ} {F Q R : SegalGamma ⥤ NUpleSimplicialSpace.{1} (n + 1)}
    {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} n}
    (hQ : ∀ m k, Nonempty (IsTerminal ((Q.obj m).obj k))) (f : F ⟶ Q) (g : Q ⟶ R)
    (e : (F.obj (0 : ℕ)).Obj) (L : loopGamma 1 R (objMap ((f ≫ g).app (0 : ℕ)) e) ⟶ K) :
    symmMonoidalFun.IsTrivialTheory
      (symmMonoidalFun.ofNatTrans (loopGammaMap 1 (f ≫ g) (e := e) rfl ≫ L)) := by
  have h := LoopGammaSanity.loopGammaMap_comp (k := 1) f g (e := e) rfl rfl rfl
  refine (congrArg (fun t => symmMonoidalFun.IsTrivialTheory (symmMonoidalFun.ofNatTrans t))
    ((congrArg (· ≫ L) h).trans (Category.assoc _ _ _))).mpr ?_
  exact isTrivialTheory_ofNatTrans_comp
    (fun m => nonempty_isTerminal_homSpace_obj (Q.obj m) (hQ m) _ _) _ _

variable {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} (P : CatCPresentation K)
  {F : (symmMonoidalFun framedBordLoop.{1} K).Obj}

open CatCPresentationSanity (isEquivalentObj_of_homMk_eq) in
/-- In a presented `Cat_ℂ` the value of a trivial theory at the bounding circle is the category of
vector spaces, with the line. -/
theorem isPointedCircleValue_of_isTrivialTheory (hF : symmMonoidalFun.IsTrivialTheory F) :
    P.IsPointedCircleValue F (FGModuleCat.{0} ℂ) (𝟙_ (FGModuleCat.{0} ℂ)) := by
  obtain ⟨-, e, he⟩ := P.isCatC.product.2.1
  have hK := P.monoidal.2 (1 : ℕ)
  have hc := isCompleteNFoldSegal_arrows hK
  refine CircleTheorySanity.isPointedCircleValue_of_π₀_mk_eq P
    (TrivialTheorySanity.π₀_mk_eq_of_isTrivialTheory P.monoidal
      (TrivialTheorySanity.isTrivialTheory_unitObj _ K e) hF)
    (CircleTheorySanity.isPointedCircleValue_vect P
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).2 ?_))
  have h₁ := congrArg (SSet.mapπ₀ ((homSpaceArrow _ (P.obj catCVect) (P.obj catCVect)).app
    (op (zeroIndex 1)))) ((isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_homSpace hK _ _) _ _).1 (isEquivalentObj_of_homMk_eq hK
        ((P.isCatC.one_id catCVect).trans (hoCat.homMk_idHom _).symm)))
  have h₂ := congrArg (SSet.mapπ₀ ((K.obj (1 : ℕ)).map
    (toZero ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))).op))
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal hK _ _).1 he)
  have hd : (K.obj (1 : ℕ)).idArrow (P.obj catCVect) = ((K.obj (1 : ℕ)).map
      (toZero ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))).op).app (op ⦋0⦌) (P.obj catCVect) := by
    refine (SSet.yonedaEquiv_comp _ _).trans ((congrArg _ (SSet.yonedaEquiv_const _)).trans ?_)
    refine (congrArg (fun t : (K.obj (1 : ℕ)).obj _ ⟶ _ => t.app (op ⦋0⦌) (P.obj catCVect))
      ((K.obj (1 : ℕ)).map_comp _ _).symm).trans ?_
    exact congrArg (fun f => ((K.obj (1 : ℕ)).map f).app (op ⦋0⦌) (P.obj catCVect))
      (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h₁ h₂
  refine h₁.trans ((congrArg SSet.π₀.mk ((objMap_homSpaceArrow_idHom _ _).trans hd)).trans
    (h₂.symm.trans (congrArg SSet.π₀.mk ?_)))
  exact ((symmMonoidalFun.evalAt_unitObj _ K e _ _).trans ((unitCell_eq_map_toZero K e _ _).trans
    (congrArg _ (unitCell_zeroIndex K e (1 : ℕ))))).symm

end HigherFusion

end
