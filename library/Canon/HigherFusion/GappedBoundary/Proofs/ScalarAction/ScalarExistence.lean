/-
Every number is a scalar of the fully dualizable part.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.UnitArrowModel
import Canon.Lemmas.HigherFusion.GappedBoundary.UnitTransport

/-!
# Existence of scalars

In a presentation of the 3-category of finite tensor categories every endomorphism of the identity
2-morphism of vector spaces is a product with an endomorphism of the unit. Such an endomorphism
comes from a model of `Fus`, where all 3-morphisms between its 2-morphisms are present, and goes
on to the fully dualizable part. So every number is a scalar there.

* `HigherFusion.FusEmbedding.exists_isScalar`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat

noncomputable section

namespace HigherFusion

section Transport

variable {X Y : NUpleSimplicialSpace.{0} 3} {a : X.Obj} {k : (X.homSpace a a).Obj}

/-- The map on 2-morphisms between named images of one end, in the form with the ends unnamed. -/
theorem hoCatMap_twoHomMap_id_iff {D : Type} [Category.{0} D]
    {S : D ⥤ hoCat ((X.homSpace a a).homSpace k k)} {Z : NUpleSimplicialSpace.{0} 3} (r : X ⟶ Y)
    (q : X ⟶ Z) {a' : Y.Obj} (hr : objMap r a = a') {k' : (Y.homSpace a' a').Obj}
    (hk' : objMap (homSpaceMapOfEq r hr hr) k = k') {a'' : Z.Obj} (hq : objMap q a = a'')
    {k'' : (Z.homSpace a'' a'').Obj} (hk'' : objMap (homSpaceMapOfEq q hq hq) k = k'') {g : D} :
    UnitTransport.HasLifts S (hoCat.map (homSpaceMap (homSpaceMap r a a) k k))
        (hoCat.map (homSpaceMap (homSpaceMap q a a) k k)) g ↔
      UnitTransport.HasLifts S (hoCat.map (twoHomMap r hr hr hk' hk'))
        (hoCat.map (twoHomMap q hq hq hk'' hk'')) g := by
  subst hr hq hk' hk''
  simp only [twoHomMap, ← homSpaceMapOfEq_rfl]
  rfl

end Transport

/-- A morphism is its conjugate by identifications, times an identity. -/
theorem eq_unit_conj {K L : Type*} [Category K] [Category L] (F : K ⥤ L) {k : K} {X : L}
    (h : X = F.obj k) (t : X ⟶ X) :
    t = eqToHom h ≫
      ((Iso.refl _).hom ≫ (eqToHom h.symm ≫ t ≫ eqToHom h) ≫ (Iso.refl _).inv) ≫
        F.map (𝟙 k) ≫ eqToHom h.symm := by
  subst h
  simp

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- In a presentation every number is the product of the identity of vector spaces with an
endomorphism of the unit at an identity. -/
theorem exists_isUnitMultiple_vectScalar (P : TCPresentation ℂ A) (z : ℂ) :
    ∃ (c : hoCat (closedTwoZero (A.obj (0 : ℕ))))
      (φ : (hoCat.map (closedTwoUnit (A.map (SegalGamma.unitHom (1 : ℕ))))).obj c ⟶
        (hoCat.map (closedTwoUnit (A.map (SegalGamma.unitHom (1 : ℕ))))).obj c),
      IsUnitMultiple φ (vectScalar P 1) (vectScalar P z) := by
  obtain ⟨-, e, he⟩ := P.obj_vect
  let R := FinBimodCat.regular (FinTensorCat.vect ℂ)
  let h₁ := map_inclSecond_comp A inclSecond_comp_segalMorphism_one
  let h₂ := map_inclSecond_comp A inclSecond_comp_foldMorphism
  obtain ⟨i⟩ := HoCatSanity.nonempty_hoCat_iso_of_isEquivalentObj (P.two_id R)
  have hL := (hoCatMap_twoHomMap_id_iff (S := hoCat.map (twoHomImage (A.map inclSecond) _ _))
    (A.map (SegalGamma.segalMorphism 2 1)) (A.map foldMorphism) (objMap_retract h₁ _)
    (objMap_homSpaceMap_retract h₁ (P.one R)) (objMap_retract h₂ _)
    (objMap_homSpaceMap_retract h₂ (P.one R))).1 (by
      have H := UnitTransport.hasLifts_unit_cell P.monoidal.1
        ((isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).1 he)
        ((isEquivalentObj_iff_of_isCompleteNFoldSegal
          (isCompleteNFoldSegal_homSpace P.complete _ _) _ _).1 (P.one_regular _)).symm i.symm
      simp only [twoHomImage, twoHomMap, ← homSpaceMapOfEq_rfl] at H ⊢
      exact H)
  obtain ⟨t, ⟨hr, hq⟩, -⟩ := hL (eqToHom (twoHomRetract_obj h₂ _) ≫ vectScalar P z ≫
    eqToHom (twoHomRetract_obj h₂ _).symm)
  have h1 : vectScalar P 1 = 𝟙 _ := by
    unfold vectScalar scalarLabel
    rw [one_smul]
    exact (hoCat.homMk_eq_of_isEquivalentObj (P.three_id _)).trans (hoCat.homMk_idHom _)
  refine ⟨_, eqToHom (sideFactor_obj _ _).symm ≫
      (hoCat.map (sideFactor (map_inclSecond_comp_segalMorphism_zero A))).map t ≫
        eqToHom (sideFactor_obj _ _), t, hr.trans ?_, hq, 𝟙 _, Iso.refl _, ?_⟩
  · rw [h1]
    simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]
    rfl
  · exact eq_unit_conj _ _ _

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- A map carries closed 2-morphisms that come from the unit to such ones. -/
theorem exists_closedTwoUnit_eq {M D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (β : M ⟶ D)
    (o : hoCat (closedTwoZero (M.obj (0 : ℕ)))) :
    ∃ c, (hoCat.map (closedTwoMap (β.app (0 : ℕ)) (β.app (1 : ℕ))
        (β.naturality (SegalGamma.unitHom (1 : ℕ))))).obj
      ((hoCat.map (closedTwoUnit (M.map (SegalGamma.unitHom (1 : ℕ))))).obj o) =
      (hoCat.map (closedTwoUnit (D.map (SegalGamma.unitHom (1 : ℕ))))).obj c :=
  ⟨_, Functor.congr_obj ((hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map
    (closedTwoUnit_comp_closedTwoMap _ _ (β.naturality _))).trans (hoCat.map_comp _ _))) o⟩

/-- **Every number is a scalar of the fully dualizable part.** -/
theorem exists_isScalar (z : ℂ) :
    ∃ (c : hoCat (closedTwoZero (E.part.obj (0 : ℕ))))
      (φ : (hoCat.map (closedTwoUnit (E.part.map (SegalGamma.unitHom (1 : ℕ))))).obj c ⟶
        (hoCat.map (closedTwoUnit (E.part.map (SegalGamma.unitHom (1 : ℕ))))).obj c),
      E.IsUnitScalar z φ := by
  obtain ⟨c₀, φ, H⟩ := exists_isUnitMultiple_vectScalar E.pres z
  obtain ⟨e⟩ := nonempty_obj_zero E.model_complete
  let α := E.toFus ≫ fusGamma.ι E.pres
  have hnat := α.naturality (SegalGamma.unitHom (1 : ℕ))
  let g := (E.model.obj (0 : ℕ)).idHom e
  let τ := hoCat.map (toClosedTwo (E.model.map (SegalGamma.unitHom (1 : ℕ))) g g)
  let gA := objMap (homSpaceMap (α.app (0 : ℕ)) e e) g
  let σ := hoCat.map (twoHomMap (α.app (1 : ℕ)) (congrArg (fun t => objMap t e) hnat)
    (congrArg (fun t => objMap t e) hnat) (objMap_homSpaceMap_square hnat g)
    (objMap_homSpaceMap_square hnat g))
  have : σ.IsEquivalence := E.isEquivalence_twoHomMap_tc _ _ _ _
  let τA := hoCat.map (toClosedTwo (E.tc.map (SegalGamma.unitHom (1 : ℕ))) gA gA)
  have hτA := (full_and_faithful_toClosedTwo (E.tc.map (SegalGamma.unitHom (1 : ℕ)))
    (E.pres.monoidal.2 (0 : ℕ)).1 E.pres.monoidal.1.isWeakEquivalence_toUnit_obj_zero
    (E.pres.monoidal.2 (1 : ℕ)).1 gA gA).1
  let o := (hoCat.map (twoHomImage (E.model.map (SegalGamma.unitHom (1 : ℕ))) g g)).obj
    (hoCat.mk (((E.model.obj (0 : ℕ)).homSpace e e).idHom g))
  have hF : τ ⋙ hoCat.map (closedTwoMap (α.app (0 : ℕ)) (α.app (1 : ℕ)) hnat) = σ ⋙ τA :=
    ((hoCat.map_comp _ _).symm.trans (congrArg hoCat.map
      (twoHomMap_comp_toClosedTwo (α.app (0 : ℕ)) (α.app (1 : ℕ)) hnat g g).symm)).trans
        (hoCat.map_comp _ _)
  let o₀ : hoCat (closedTwoZero (E.model.obj (0 : ℕ))) :=
      (hoCat.map (toRelId ((E.model.obj (0 : ℕ)).homSpace e e) g g ≫
    relHomMap (toRelId (E.model.obj (0 : ℕ)) e e) (toRelId (E.model.obj (0 : ℕ)) e e)
      (by simp))).obj (hoCat.mk (((E.model.obj (0 : ℕ)).homSpace e e).idHom g))
  have ho : τ.obj o =
      (hoCat.map (closedTwoUnit (E.model.map (SegalGamma.unitHom (1 : ℕ))))).obj o₀ :=
    Functor.congr_obj ((hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map
      (twoHomImage_comp_toClosedTwo _ g g)).trans (hoCat.map_comp _ _))) _
  obtain ⟨c', hc'⟩ := exists_closedTwoUnit_eq α o₀
  obtain ⟨j⟩ := nonempty_iso_closedTwoZero (E.pres.monoidal.2 (0 : ℕ)).1
    E.pres.monoidal.1.isWeakEquivalence_toUnit_obj_zero c₀ c'
  let i := (hoCat.map (closedTwoUnit (E.tc.map (SegalGamma.unitHom (1 : ℕ))))).mapIso j ≪≫
    eqToIso ((hc'.symm.trans (congrArg _ ho.symm)).trans (Functor.congr_obj hF o))
  obtain ⟨t₁, ht₁⟩ := hτA.map_surjective (i.inv ≫ φ ≫ i.hom)
  obtain ⟨t, ht⟩ := σ.map_surjective t₁
  obtain ⟨c, hc⟩ := exists_closedTwoUnit_eq E.incl o₀
  refine ⟨c, _, τ.obj o, τ.map t, ?_, eqToIso (hc.symm.trans (congrArg _ ho.symm)), rfl⟩
  have e₃ := Functor.congr_hom hF t
  refine (congrArg (fun v => IsUnitMultiple v (vectScalar E.pres 1) (vectScalar E.pres z))
    e₃).mpr ?_
  rw [show (σ ⋙ τA).map t = i.inv ≫ φ ≫ i.hom from (congrArg τA.map ht).trans ht₁]
  have h := H.conj (eqToIso (Functor.congr_obj hF o) ≪≫ i.symm)
  simpa using h

end FusEmbedding

end HigherFusion

end
