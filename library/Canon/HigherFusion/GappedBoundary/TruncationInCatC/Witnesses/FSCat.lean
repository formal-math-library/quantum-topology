import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanSegal
import Canon.Lemmas.HigherFusion.GappedBoundary.FSCat
import Canon.Lemmas.HigherFusion.GappedBoundary.FiniteEssentiallySmall
import Canon.Lemmas.HigherFusion.GappedBoundary.SemisimpleKelly
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.DeligneSemisimple
import Canon.PrTensor.Presentation.Sanity

/-!
# The 2-category of finite semisimple categories

The finite semisimple categories contain vector spaces and are closed under Deligne–Kelly products,
so that they form a symmetric monoidal sub-2-category of `Cat_ℂ`.

* `Supplements.exists_catCProduct_of_isSemisimple`
* `Supplements.isSymmetricMonoidal_fsCat`
* `Supplements.isDwyerKanEquivalence_homSpaceMap_toCatC`
-/

open CategoryTheory CategoryTheory.Limits Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion TensorCat

noncomputable section

namespace Supplements

/-- Two finite semisimple categories have a finite semisimple Deligne–Kelly product. -/
theorem exists_catCProduct_of_isSemisimple (A B : CatCObj) [IsFiniteAbelian ℂ A] [IsSemisimple A]
    [IsFiniteAbelian ℂ B] [IsSemisimple B] :
    ∃ E : CatCObj, IsFiniteAbelian ℂ E ∧ IsSemisimple E ∧ Nonempty (CatCProduct A B E) := by
  have hT := DeligneSum.isDeligneProduct_box ℂ A.carrier B.carrier
  obtain ⟨_, hS⟩ := isLocallyFinite_and_isSemisimple_deligneSum (k := ℂ) (C := A.carrier)
    (D := B.carrier)
  have hF := FurtherTheorems.CentreMonoidality.isFiniteAbelian_of_isDeligneProduct hT
  have hK := isDeligneKellyProduct_of_isDeligneProduct hT
  have := hK.hasFiniteColimits
  have := essentiallySmall_of_isFiniteAbelian ℂ (DeligneSum ℂ A.carrier B.carrier)
  exact ⟨⟨⟨DeligneSum ℂ A.carrier B.carrier⟩⟩, hF, hS, ⟨⟨_, hK⟩⟩⟩

variable {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} (P : CatCPresentation K)

/-- Vector spaces are a finite semisimple category. -/
theorem isFiniteAbelian_and_isSemisimple_catCVect :
    IsFiniteAbelian ℂ catCVect ∧ IsSemisimple catCVect :=
  ⟨FiniteModules.isFiniteAbelian ℂ ℂ, fgModuleCat_isSemisimple⟩

/-- The unit objects belong to `FSCat`. -/
theorem mem_fsCatObjects_of_isUnitObj {x : (K.obj (1 : ℕ)).Obj} (h : IsUnitObj K x) :
    x ∈ fsCatObjects P.obj :=
  ⟨catCVect, isFiniteAbelian_and_isSemisimple_catCVect.1,
    isFiniteAbelian_and_isSemisimple_catCVect.2,
    isEquivalentObj_of_isUnitObj P.monoidal.1 (P.monoidal.2 (1 : ℕ)) P.isCatC.product.2.1 h⟩

/-- The products of objects of `FSCat` belong to `FSCat`. -/
theorem mem_fsCatObjects_of_isTensorObj {x y z : (K.obj (1 : ℕ)).Obj} (hx : x ∈ fsCatObjects P.obj)
    (hy : y ∈ fsCatObjects P.obj) (h : IsTensorObj K x y z) : z ∈ fsCatObjects P.obj := by
  obtain ⟨A, _, _, hA⟩ := hx
  obtain ⟨B, _, _, hB⟩ := hy
  obtain ⟨E, hE, hE', ⟨T⟩⟩ := exists_catCProduct_of_isSemisimple A B
  have hK := P.monoidal.2 (1 : ℕ)
  obtain ⟨t, h₁, h₂, h₃⟩ := IsSymmetricTensorFamily.isTensorObj P.isCatC.product.2.2.1
    (P.monoidal.2 _) ⟨A, B, E, T⟩
  exact ⟨E, hE, hE', isEquivalentObj_of_isTensorObj P.monoidal.1 hK
    ⟨t, isEquivalentObj_trans_of_isCompleteNFoldSegal hK h₁ hA,
      isEquivalentObj_trans_of_isCompleteNFoldSegal hK h₂ hB, h₃⟩ h⟩

/-- The images of the unit part of `Cat_ℂ` belong to `FSCat`. -/
theorem objMap_unitHom_mem_fsCatObjects (e : (K.obj (0 : ℕ)).Obj) :
    objMap (K.map (SegalGamma.unitHom (1 : ℕ))) e ∈ fsCatObjects P.obj :=
  mem_fsCatObjects_of_isUnitObj P ⟨P.monoidal.1, e, IsEquivalentObj.refl _ _⟩

/-- The fold of a pair of objects of `FSCat` belongs to `FSCat`. -/
theorem objMap_gammaFold_mem_fsCatObjects (t : (K.obj (2 : ℕ)).Obj)
    (h₀ : objMap (K.map (SegalGamma.segalMorphism 2 0)) t ∈ fsCatObjects P.obj)
    (h₁ : objMap (K.map (SegalGamma.segalMorphism 2 1)) t ∈ fsCatObjects P.obj) :
    objMap (K.map gammaFold) t ∈ fsCatObjects P.obj :=
  mem_fsCatObjects_of_isTensorObj P h₀ h₁
    ⟨t, IsEquivalentObj.refl _ _, IsEquivalentObj.refl _ _, by
      rw [show foldMorphism = gammaFold from SegalGamma.hom_ext (by decide)]
      exact IsEquivalentObj.refl _ _⟩

/-- `FSCat` is a symmetric monoidal 2-category. -/
theorem isSymmetricMonoidal_fsCat : IsSymmetricMonoidal (fsCat P) :=
  ObjectSub.isSymmetricMonoidal K _ (mem_fsCatObjects_of_π₀_mk_eq P) P.monoidal.1
    (fun m k => (P.monoidal.2 m).2.1 k.unop) (objMap_unitHom_mem_fsCatObjects P)
    (objMap_gammaFold_mem_fsCatObjects P)

/-- Every finite semisimple category in `Cat_ℂ` is an object of `FSCat`. -/
theorem exists_obj_of_mem_fsCatObjects {x : (K.obj (1 : ℕ)).Obj} (hx : x ∈ fsCatObjects P.obj) :
    ∃ y, objMap ((fsCat.ι P).app (1 : ℕ)) y = x :=
  ObjectSub.exists_objMap_ι_eq K _ (objMap_unitHom_mem_fsCatObjects P)
    (objMap_gammaFold_mem_fsCatObjects P) hx

/-- The endomorphisms of the unit of `Fus` form a full sub-2-category of `Cat_ℂ`. -/
theorem isDwyerKanEquivalence_homSpaceMap_toCatC {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    {E : FusEmbedding C} {T : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) E.model).Obj}
    (J : FullyFaithfulLoopMap T)
    (x y : ((truncationTarget emptyBordBase (liftedTheory T)).obj (1 : ℕ)).Obj) :
    IsDwyerKanEquivalence (homSpaceMap (J.toCatC.app (1 : ℕ)) x y) := by
  rw [NatTrans.comp_app, homSpaceMap_comp]
  exact (J.toFSCat.2.2 x y).comp_of_isNFoldSegal
    (isDwyerKanEquivalence_homSpaceMap_fsCatι J.catC _ _)
    ((J.catC.monoidal.1.1 (1 : ℕ)).homSpace _ _)

end Supplements
