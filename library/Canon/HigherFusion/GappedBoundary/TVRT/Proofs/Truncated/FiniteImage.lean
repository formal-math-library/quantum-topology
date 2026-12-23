/-
The endomorphisms of the unit of Fus are the finite semisimple categories.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Full
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.ModelDuals
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.FullyFaithful
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CentredLoops.VectBimodule
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.AdjointRegular
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.Inclusion
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.Linear.Relabel
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.ModelArrows
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.ModelValues
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.SameArrows
import Canon.Lemmas.HigherFusion.GappedBoundary.FSCat
import Canon.Lemmas.Links2.GrouplikeGamma.LevelwiseObjects

/-!
# The endomorphisms of the unit of `Fus` are `FSCat`

Along a fully faithful map to `Cat_ℂ` the endomorphisms of the unit of `Fus` go to the finite
semisimple categories, and every finite semisimple category is reached. So they are equivalent to
the full sub-2-category `FSCat`.

* `Supplements.nonempty_fullyFaithfulLoopMap`: the equivalence exists.
-/

open CategoryTheory CategoryTheory.Limits Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace TensorCat HigherFusion HigherBord FurtherProofs.TVRT
  CobordismLow.DualLink

noncomputable section

namespace Supplements

section Part

variable {n : ℕ} {L K : SegalGamma ⥤ NUpleSimplicialSpace.{1} (n + 1)}

/-- A fully faithful map to a complete higher category is an equivalence onto the part on the
objects that it reaches. -/
theorem exists_equivalence_subGamma (hL : IsNFoldSegal (L.obj (1 : ℕ)))
    (hK : ∀ m, IsCompleteNFoldSegal (K.obj m)) (J : L ⟶ K)
    (hJ : ∀ x y, IsDwyerKanEquivalence (homSpaceMap (J.app (1 : ℕ)) x y))
    {p : Set (K.obj (1 : ℕ)).Obj} (hp : ∀ a b, SSet.π₀.mk a = SSet.π₀.mk b → a ∈ p → b ∈ p)
    (hJp : ∀ y, objMap (J.app (1 : ℕ)) y ∈ p)
    (hpJ : ∀ z ∈ p, ∃ y, IsEquivalentObj _ (objMap (J.app (1 : ℕ)) y) z) :
    ∃ F : L ⟶ subGamma K p Set.univ, F ≫ subGamma.ι K p Set.univ = J ∧
      IsDwyerKanEquivalence (F.app (1 : ℕ)) := by
  have hι := ObjectSub.isComponentInclusion_ι K p hp
  have kK : ∀ m M, SSet.KanComplex ((K.obj m).obj M) := fun m M => (hK m).2.1 M.unop
  have kS : ∀ m M, SSet.KanComplex (((subGamma K p Set.univ).obj m).obj M) := fun m M =>
    have := kK m M
    (hι m M).kanComplex
  obtain ⟨F, rfl⟩ := exists_hom_lift hι J fun m M b =>
    (ObjectSub.mem_range_ι_iff K p m M _).2 fun v g => by
      have h := hJp (objMap (L.map g) (((L.obj m).map v.op).app (op ⦋0⦌) b))
      have e₁ : objMap (J.app (1 : ℕ)) (objMap (L.map g) (((L.obj m).map v.op).app (op ⦋0⦌) b)) =
          objMap (K.map g) (objMap (J.app m) (((L.obj m).map v.op).app (op ⦋0⦌) b)) :=
        congrArg (fun t => objMap t (((L.obj m).map v.op).app (op ⦋0⦌) b)) (J.naturality g)
      have e₂ : objMap (J.app m) (((L.obj m).map v.op).app (op ⦋0⦌) b) =
          ((K.obj m).map v.op).app (op ⦋0⦌) (((J.app m).app M).app (op ⦋0⦌) b) :=
        congrArg (fun t => t.app (op ⦋0⦌) b) ((J.app m).naturality v.op)
      rwa [e₁, e₂] at h
  refine ⟨F, rfl, fun z => ?_, fun x y => ?_⟩
  · obtain ⟨y, hy⟩ := hpJ _ (ObjectSub.objMap_ι_mem K p z)
    have := kK (1 : ℕ) (op (zeroIndex (n + 1)))
    refine ⟨y, Published2.NUpleSegal.isEquivalentObj_of_π₀_mk_eq (kS (1 : ℕ))
      (CobordismLow.DimensionTwo.DualPart.injective_mapπ₀_of_componentInclusion
        (hι (1 : ℕ) (op (zeroIndex (n + 1)))) ?_)⟩
    exact (SSet.mapπ₀_mk _ _).trans
      (((isEquivalentObj_iff_of_isCompleteNFoldSegal (hK (1 : ℕ)) _ _).1 hy).trans
        (SSet.mapπ₀_mk _ _).symm)
  · have e := hJ x y
    let ι := (subGamma.ι K p Set.univ).app (1 : ℕ)
    let x' := objMap (F.app (1 : ℕ)) x
    let y' := objMap (F.app (1 : ℕ)) y
    have hw : ∀ M, IsWeakEquivalence ((homSpaceMap ι x' y').app M) := fun M =>
      FullSub.isWeakEquivalence_homSpaceMapOfEq ι rfl rfl (hι (1 : ℕ)) M
        (ObjectSub.mem_range_ι_of_ends K p (1 : ℕ) M)
    have k₁ := kanComplex_homSpace_obj (kS (1 : ℕ)) x' y'
    have k₂ := kanComplex_homSpace_obj (kK (1 : ℕ)) (objMap ι x') (objMap ι y')
    have s₂ := (hK (1 : ℕ)).1.homSpace (objMap ι x') (objMap ι y')
    exact (isDwyerKanEquivalence_iff_of_levelwise (f := homSpaceMap (F.app (1 : ℕ)) x y)
      (a := 𝟙 _) (b := homSpaceMap ι x' y')
      ((homSpaceMap_comp (F.app (1 : ℕ)) ι x y).symm.trans (Category.id_comp _).symm)
      (hL.homSpace _ _) ((isNFoldSegal_iff_of_levelwise _ k₁ k₂ hw).2 s₂) (hL.homSpace _ _) s₂
      (fun _ => isWeakEquivalence_of_isIso _) hw
      (kanComplex_homSpace_obj hL.kanComplex_level _ _) k₁
      (kanComplex_homSpace_obj hL.kanComplex_level _ _) k₂).2 e

end Part

/-- Linearly equivalent categories are equivalent in `Cat_ℂ`. -/
theorem nonempty_equivalence_catCObj {A B : CatCObj} {F : A.carrier ⥤ B.carrier}
    (_ : F.IsEquivalence) (_ : F.Additive) (_ : F.Linear ℂ) :
    Nonempty (Bicategory.Equivalence A B) := by
  let e := F.asEquivalence
  have : e.functor.Additive := ‹F.Additive›
  have : e.functor.Linear ℂ := ‹F.Linear ℂ›
  have : e.inverse.Additive := e.inverse_additive
  have : e.inverse.Linear ℂ := Equivalence.inverseLinear (R := ℂ) e
  let f : A ⟶ B := { functor := F }
  let g : B ⟶ A := { functor := e.inverse }
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    (⟨e.unit, e.unitInv, e.unitIso.hom_inv_id, e.unitIso.inv_hom_id⟩ : 𝟙 A ≅ f ≫ g)
    (⟨e.counit, e.counitInv, e.counitIso.hom_inv_id, e.counitIso.inv_hom_id⟩ : g ≫ f ≅ 𝟙 B)⟩

section Loops

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {E : FusEmbedding C}
  (T : (symmMonoidalFun (PBordFrGamma 3 3) E.model).Obj)

/-- The endomorphisms of the unit have a unit whose categories of arrows are those of 2-morphisms
out of the identity of a unit of the model of `Fus`. -/
theorem exists_sameArrows :
    ∃ (x : ((truncationTarget emptyBordBase (liftedTheory T)).obj (1 : ℕ)).Obj)
      (v : (E.model.obj (1 : ℕ)).Obj),
      IsUnitObj (truncationTarget emptyBordBase (liftedTheory T)) x ∧ IsUnitObj E.model v ∧
        SameArrows ((E.model.obj (1 : ℕ)).idHom v) x := by
  obtain ⟨a⟩ := HigherBord.nonempty_obj_zero E.model_complete.1
  exact ⟨_, gammaBase E.model a (1 : ℕ), isUnitObj_loopUnit (isSymmetricMonoidal_resolution
    (CobordismLurie.AnyUniverse.isSymmetricMonoidal_liftGamma.{1} E.model_complete.1)) _,
    ⟨E.model_complete.1, a, IsEquivalentObj.refl _ _⟩,
    sameArrows_truncationTarget E.model_complete T a⟩

variable {T} {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} (P : CatCPresentation K)
  {J : truncationTarget emptyBordBase (liftedTheory T) ⟶ K}
  (hJ : ∀ x y, IsDwyerKanEquivalence (homSpaceMap (J.app (1 : ℕ)) x y))
include hJ

/-- An endomorphism of the unit whose category of points is semisimple is labelled by that
category. -/
theorem exists_label {x y : ((truncationTarget emptyBordBase (liftedTheory T)).obj (1 : ℕ)).Obj}
    (hx : IsUnitObj (truncationTarget emptyBordBase (liftedTheory T)) x)
    (N : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ)) (hN : IsSemisimple N.carrier)
    (e : hoCat (((truncationTarget emptyBordBase (liftedTheory T)).obj (1 : ℕ)).homSpace x y) ≌
      N.carrier) :
    ∃ (A : CatCObj) (F : A.carrier ⥤ N.carrier), F.IsEquivalence ∧ F.Additive ∧ F.Linear ℂ ∧
      IsEquivalentObj _ (P.obj A) (objMap (J.app (1 : ℕ)) y) := by
  have hL := isCompleteNFoldSegal_truncationTarget (E.model_complete.2 (1 : ℕ)) T
  obtain ⟨hr, H, _, -⟩ := exists_reading_of_map hL (P.monoidal.2 (1 : ℕ)) (J.app (1 : ℕ)) x y
    (hJ x y) (fun g => isRegularArrow_of_admitsAdjoints hL (admitsAdjoints_truncationTarget
      (E.model_complete.2 (1 : ℕ)) E.hasDuals_model.2 T) g) e.functor
  obtain ⟨a, -⟩ := IsLocallyFinite.abelian (k := ℂ) (C := N.carrier)
  obtain ⟨o, -⟩ := (Abelian.hasZeroObject : HasZeroObject N.carrier).zero
  obtain ⟨A, -, F, h₁, h₂, h₃, -, -, hA⟩ := exists_label_of_isRegularArrow P
    (isUnitObj_map J P.monoidal.1 hx) (H.objPreimage o).as hr H
  exact ⟨A, F, h₁, h₂, h₃, hA⟩

/-- The endomorphisms of the unit go to finite semisimple categories. -/
theorem objMap_mem_fsCatObjects
    (y : ((truncationTarget emptyBordBase (liftedTheory T)).obj (1 : ℕ)).Obj) :
    objMap (J.app (1 : ℕ)) y ∈ fsCatObjects P.obj := by
  obtain ⟨x, v, hx, hv, h⟩ := exists_sameArrows T
  obtain ⟨k, ⟨e⟩⟩ := h.2 y
  obtain ⟨N, hN, ⟨e'⟩⟩ := (arrows_model E hv).1 k
  obtain ⟨A, F, _, _, _, hA⟩ := exists_label P hJ hx N hN (e.symm.trans e')
  have : F.asEquivalence.functor.Additive := ‹F.Additive›
  have : F.asEquivalence.functor.Linear ℂ := ‹F.Linear ℂ›
  exact ⟨A, (isFiniteAbelian_congr ℂ F.asEquivalence).2 inferInstance,
    IsSemisimple.of_isEquivalence F.inv, hA⟩

/-- Every finite semisimple category is reached by an endomorphism of the unit. -/
theorem exists_objMap_of_mem_fsCatObjects {z : (K.obj (1 : ℕ)).Obj} (hz : z ∈ fsCatObjects P.obj) :
    ∃ y, IsEquivalentObj _ (objMap (J.app (1 : ℕ)) y) z := by
  obtain ⟨A, _, hA, hz⟩ := hz
  obtain ⟨x, v, hx, hv, h⟩ := exists_sameArrows T
  obtain ⟨k, ⟨e⟩⟩ := (arrows_model E hv).2 (FurtherNotions.CentredLoops.vectBimodule ℂ A.carrier) hA
  obtain ⟨y, ⟨e'⟩⟩ := h.1 k
  obtain ⟨B, F, h₁, h₂, h₃, hB⟩ := exists_label P hJ hx
    (FurtherNotions.CentredLoops.vectBimodule ℂ A.carrier) hA (e'.symm.trans e)
  have hK := P.monoidal.2 (1 : ℕ)
  exact ⟨y, isEquivalentObj_trans_of_isCompleteNFoldSegal hK (isEquivalentObj_symm hB)
    (isEquivalentObj_trans_of_isCompleteNFoldSegal hK
      (P.isCatC.obj_equiv_iff.2 (nonempty_equivalence_catCObj h₁ h₂ h₃)) hz)⟩

omit hJ in
variable (T) in
/-- **The endomorphisms of the unit of `Fus` are the finite semisimple categories**, by a ℂ-linear
equivalence. -/
theorem nonempty_fullyFaithfulLoopMap : Nonempty (FullyFaithfulLoopMap T) := by
  obtain ⟨K, P, J, hJ⟩ := FurtherProofs.CatC.exists_fullyFaithful_truncationTarget
    (FurtherNotions.hasVectorLoops_model E) (isNCategory_model E) (liftedTheory T)
  obtain ⟨σ, hσ⟩ := exists_isLinearAlong_relabel
    (isSymmetricMonoidal_resolution
      (CobordismLurie.AnyUniverse.isSymmetricMonoidal_liftGamma.{1} E.model_complete.1))
    (isCompleteNFoldSegal_liftedTarget (E.model_complete.2 (1 : ℕ)))
    (symmMonoidalFun.resolutionUnit _)
    (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app _ (1 : ℕ)) (emptyValue T) P J hJ
  let P' := AdditionalLemmas.ConjugateLabels.relabel σ P
  obtain ⟨F, rfl, hF⟩ := exists_equivalence_subGamma
    (isCompleteNFoldSegal_truncationTarget (E.model_complete.2 (1 : ℕ)) T).1 P.monoidal.2 J hJ
    (mem_fsCatObjects_of_π₀_mk_eq P') (objMap_mem_fsCatObjects P' hJ) fun _ hz =>
      exists_objMap_of_mem_fsCatObjects P' hJ hz
  exact ⟨⟨K, P', ⟨F, hF⟩, hσ⟩⟩

end Loops

end Supplements

end
