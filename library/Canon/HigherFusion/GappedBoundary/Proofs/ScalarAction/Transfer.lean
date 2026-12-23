/-
Multiples by scalars carried between the fully dualizable part, a model of `Fus` and the
3-category of finite tensor categories.
-/
import Canon.FusionFieldTheory.Proofs.Extension.ComponentHoms
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.LoopTransport
import Canon.HigherFusion.GappedBoundary.Proofs.FusDuals.Main
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.Calculus

/-!
# Linearity read in a model of `Fus`

A map of symmetric monoidal complete 3-fold Segal spaces that is fully faithful on 1-morphisms
reflects products with endomorphisms of the unit. So between images of cells of the model of
`Fus` a comparison of 3-morphisms of the fully dualizable part is linear as soon as it agrees with
one among finite tensor categories that carries products with the scalars to multiples.

## Main results

* `HigherFusion.IsUnitMultiple.conj`: conjugates act alike.
* `HigherFusion.full_and_faithful_closedTwoMap`, `HigherFusion.IsUnitMultiple.exists_of_map`:
  fully faithful maps on the endomorphisms of the unit and on products.
* `HigherFusion.FusEmbedding.exists_of_isScalarMultiple`: multiples between images of the model.
* `HigherFusion.FusEmbedding.preservesScalarMultiples_of_model`: linearity read in the model.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat

noncomputable section

namespace HigherFusion

section Maps

variable {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {x y : (C.obj (1 : ℕ)).Obj}
  {f f' : ((C.obj (1 : ℕ)).homSpace x y).Obj}
  {g h : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f')}

/-- Conjugate endomorphisms of the unit have the same products. -/
theorem IsUnitMultiple.conj {a b : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))}
    {φ : a ⟶ a} {η θ : g ⟶ h} (H : IsUnitMultiple φ η θ) (j : b ≅ a) :
    IsUnitMultiple (j.hom ≫ φ ≫ j.inv) η θ := by
  obtain ⟨t, h₁, h₂, ρ, i, h₃⟩ := H
  exact ⟨t, h₁, h₂, ρ, i ≪≫ j.symm, by simpa using h₃⟩

/-- A map that is fully faithful on the arrows between two objects is an equivalence on the
3-morphisms between given 1-morphisms between them. -/
theorem isEquivalence_map_twoHomMap {X Y : NUpleSimplicialSpace.{0} 3} (k : X ⟶ Y)
    (sX : IsNFoldSegal X) (sY : IsNFoldSegal Y) {a b : X.Obj}
    (hk : IsDwyerKanEquivalence (homSpaceMap k a b)) {a' b' : Y.Obj} (ha : objMap k a = a')
    (hb : objMap k b = b') {l l' : (X.homSpace a b).Obj} {m m' : (Y.homSpace a' b').Obj}
    (hl : objMap (homSpaceMapOfEq k ha hb) l = m) (hl' : objMap (homSpaceMapOfEq k ha hb) l' = m') :
    (hoCat.map (twoHomMap k ha hb hl hl')).IsEquivalence := by
  subst ha hb hl hl'
  exact HoCatSanity.hoCat.map_isEquivalence_of_isNFoldSegal ((sX.homSpace a b).homSpace l l')
    ((sY.homSpace _ _).homSpace _ _) _ (hk.2 l l')

/-- Two maps that are equivalences on the 3-morphisms between given 1-morphisms compose to one. -/
theorem isEquivalence_map_twoHomImage_comp {X Y W : NUpleSimplicialSpace.{0} 3} (k : X ⟶ Y)
    (k' : Y ⟶ W) {a b : X.Obj} (l l' : (X.homSpace a b).Obj)
    [(hoCat.map (twoHomImage k l l')).IsEquivalence]
    (h : ∀ {a' b' : W.Obj} (ha : objMap k' (objMap k a) = a') (hb : objMap k' (objMap k b) = b')
      {m m' : (W.homSpace a' b').Obj}
      (hm : objMap (homSpaceMapOfEq k' ha hb) (objMap (homSpaceMap k a b) l) = m)
      (hm' : objMap (homSpaceMapOfEq k' ha hb) (objMap (homSpaceMap k a b) l') = m'),
      (hoCat.map (twoHomMap k' ha hb hm hm')).IsEquivalence) :
    (hoCat.map (twoHomImage (k ≫ k') l l')).IsEquivalence := by
  have e₀ := fun t : (X.homSpace a b).Obj => congrArg (fun v => objMap v t)
    (homSpaceMapOfEq_comp k k' (x := a) (y := b) rfl rfl (rfl : _ = objMap (k ≫ k') a)
      (rfl : _ = objMap (k ≫ k') b) rfl rfl)
  have e : twoHomImage (k ≫ k') l l' =
      twoHomImage k l l' ≫ twoHomMap k' rfl rfl (e₀ l).symm (e₀ l').symm :=
    (twoHomMap_comp (a' := objMap k a) (b' := objMap k b) (a'' := objMap (k ≫ k') a)
      (b'' := objMap (k ≫ k') b) k k' rfl rfl rfl rfl (h := objMap (homSpaceMap k a b) l)
      (h' := objMap (homSpaceMap k a b) l') rfl rfl (e₀ l).symm (e₀ l').symm).symm
  have hk' := h rfl rfl (e₀ l).symm (e₀ l').symm
  exact (congrArg Functor.IsEquivalence ((congrArg hoCat.map e).trans (hoCat.map_comp _ _))).mpr
    (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ ‹_› hk')

variable (hC : IsSymmetricMonoidalComplete C) (hD : IsSymmetricMonoidalComplete D) (Z : C ⟶ D)
  (hZ : ∀ a b : (C.obj (1 : ℕ)).Obj, IsDwyerKanEquivalence (homSpaceMap (Z.app (1 : ℕ)) a b))

include hC hD hZ

/-- A map that is fully faithful on 1-morphisms is fully faithful on the closed 2-morphisms at the
unit. -/
theorem full_and_faithful_closedTwoMap :
    (hoCat.map (closedTwoMap (Z.app (0 : ℕ)) (Z.app (1 : ℕ))
      (Z.naturality (SegalGamma.unitHom (1 : ℕ))))).Full ∧
    (hoCat.map (closedTwoMap (Z.app (0 : ℕ)) (Z.app (1 : ℕ))
      (Z.naturality (SegalGamma.unitHom (1 : ℕ))))).Faithful := by
  obtain ⟨e⟩ := nonempty_obj_zero hC
  let g₀ := (C.obj (0 : ℕ)).idHom e
  have hn := Z.naturality (SegalGamma.unitHom (1 : ℕ))
  have s₀ := (hC.2 (0 : ℕ)).1
  have s₁ := (hC.2 (1 : ℕ)).1
  let τ := hoCat.map (toClosedTwo (C.map (SegalGamma.unitHom (1 : ℕ))) g₀ g₀)
  have hτ : τ.IsEquivalence := by
    have sS := (s₁.homSpace (objMap (C.map (SegalGamma.unitHom (1 : ℕ))) e)
      (objMap (C.map (SegalGamma.unitHom (1 : ℕ))) e)).homSpace
        (objMap (homSpaceMap (C.map (SegalGamma.unitHom (1 : ℕ))) e e) g₀)
        (objMap (homSpaceMap (C.map (SegalGamma.unitHom (1 : ℕ))) e e) g₀)
    have sT := CellSeparation.isNFoldSegal_relHom (endsRel (C.map (SegalGamma.unitHom (1 : ℕ))))
      (CellSeparation.isNFoldSegal_relHom _ s₀ s₀) (CellSeparation.isNFoldSegal_relHom _ s₀ s₁)
    exact HoCatSanity.hoCat.map_isEquivalence_of_isNFoldSegal sS sT _
      (isDwyerKanEquivalence_of_forall_isWeakEquivalence _ sS.kanComplex_level sT.kanComplex_level
        (isWeakEquivalence_toClosedTwo _ s₀ hC.1.isWeakEquivalence_toUnit_obj_zero s₁ g₀ g₀))
  obtain ⟨hfull, hfaith⟩ := full_and_faithful_toClosedTwo (D.map (SegalGamma.unitHom (1 : ℕ)))
    (hD.2 (0 : ℕ)).1 hD.1.isWeakEquivalence_toUnit_obj_zero (hD.2 (1 : ℕ)).1
    (objMap (homSpaceMap (Z.app (0 : ℕ)) e e) g₀) (objMap (homSpaceMap (Z.app (0 : ℕ)) e e) g₀)
  have hσ := isEquivalence_map_twoHomMap (Z.app (1 : ℕ)) s₁ (hD.2 (1 : ℕ)).1 (hZ _ _)
    (congrArg (fun t => objMap t e) hn) (congrArg (fun t => objMap t e) hn)
    (objMap_homSpaceMap_square hn g₀) (objMap_homSpaceMap_square hn g₀)
  have hF : τ ⋙ hoCat.map (closedTwoMap (Z.app (0 : ℕ)) (Z.app (1 : ℕ)) hn) = _ :=
    (hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map
      (twoHomMap_comp_toClosedTwo (Z.app (0 : ℕ)) (Z.app (1 : ℕ)) hn g₀ g₀).symm).trans
        (hoCat.map_comp _ _))
  let CM := hoCat.map (closedTwoMap (Z.app (0 : ℕ)) (Z.app (1 : ℕ)) hn)
  let i : τ.inv ⋙ τ ⋙ CM ≅ CM := (Functor.associator τ.inv τ CM).symm ≪≫
    Functor.isoWhiskerRight τ.asEquivalence.counitIso CM ≪≫ Functor.leftUnitor CM
  have hi : τ.inv.IsEquivalence := τ.asEquivalence.isEquivalence_inverse
  have hc := @Functor.Full.comp _ _ _ _ _ _ _ _ hσ.full hfull
  have hc' := @Functor.Faithful.comp _ _ _ _ _ _ _ _ hσ.faithful hfaith
  exact ⟨@Functor.Full.of_iso _ _ _ _ _ _ (@Functor.Full.comp _ _ _ _ _ _ _ _ hi.full hc)
      (Functor.isoWhiskerLeft τ.inv (eqToIso hF.symm) ≪≫ i),
    @Functor.Faithful.of_iso _ _ _ _ _ _ (@Functor.Faithful.comp _ _ _ _ _ _ _ _ hi.faithful hc')
      (Functor.isoWhiskerLeft τ.inv (eqToIso hF.symm) ≪≫ i)⟩

/-- A map that is fully faithful on 1-morphisms reflects products with endomorphisms of the
unit. -/
theorem IsUnitMultiple.exists_of_map
    {m : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} {ψ : m ⟶ m} {η : g ⟶ h}
    {θ : (hoCat.map (twoHomImage (Z.app (1 : ℕ)) f f')).obj g ⟶
      (hoCat.map (twoHomImage (Z.app (1 : ℕ)) f f')).obj h}
    (H : IsUnitMultiple ((hoCat.map (closedTwoMap (Z.app (0 : ℕ)) (Z.app (1 : ℕ))
        (Z.naturality _))).map ψ) ((hoCat.map (twoHomImage (Z.app (1 : ℕ)) f f')).map η) θ) :
    ∃ θ₀ : g ⟶ h, IsUnitMultiple ψ η θ₀ ∧
      θ = (hoCat.map (twoHomImage (Z.app (1 : ℕ)) f f')).map θ₀ := by
  obtain ⟨-, -, -, -, i, -⟩ := id H
  obtain ⟨_, _⟩ := full_and_faithful_closedTwoMap hC hD Z hZ
  have e₁ : hoCat.map (closedTwoUnit (C.map (SegalGamma.unitHom (1 : ℕ)))) ⋙
      hoCat.map (closedTwoMap (Z.app (0 : ℕ)) (Z.app (1 : ℕ)) (Z.naturality _)) =
      hoCat.map (closedTwoZeroMap (Z.app (0 : ℕ))) ⋙
        hoCat.map (closedTwoUnit (D.map (SegalGamma.unitHom (1 : ℕ)))) :=
    (hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map
      (closedTwoUnit_comp_closedTwoMap _ _ (Z.naturality _))).trans (hoCat.map_comp _ _))
  have e₂ : hoCat.map (zeroFactor (C.map toZeroHom) f f') ⋙
      hoCat.map (closedTwoZeroMap (Z.app (0 : ℕ))) =
      hoCat.map (twoHomImage (Z.app (1 : ℕ)) f f') ⋙ hoCat.map (zeroFactor (D.map toZeroHom) _ _) :=
    (hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map (twoHomImage_comp_zeroFactor
      (C.map toZeroHom) (D.map toZeroHom) (Z.app (1 : ℕ)) (Z.app (0 : ℕ))
      (Z.naturality toZeroHom) f f').symm).trans (hoCat.map_comp _ _))
  obtain ⟨θ₀, hθ⟩ := exists_isUnitMultiple hC ψ η
    ((hoCat.map (closedTwoMap (Z.app (0 : ℕ)) (Z.app (1 : ℕ)) (Z.naturality _))).preimageIso
      (eqToIso ((Functor.congr_obj e₁ _).trans
        (congrArg (hoCat.map (closedTwoUnit (D.map (SegalGamma.unitHom (1 : ℕ))))).obj
          (Functor.congr_obj e₂ g))) ≪≫ i))
  exact ⟨θ₀, hθ, H.unique hD (hθ.map Z)⟩

end Maps

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- The fully dualizable part is a symmetric monoidal 3-category. -/
theorem part_complete : IsSymmetricMonoidalComplete E.part :=
  E.isPart.2.1.2.1

variable {x y : (E.model.obj (1 : ℕ)).Obj} {f f' : ((E.model.obj (1 : ℕ)).homSpace x y).Obj}

/-- The 3-morphisms of the part between images from the model are those of the model. -/
theorem isEquivalence_twoHomImage_incl :
    (hoCat.map (twoHomImage (E.incl.app (1 : ℕ)) f f')).IsEquivalence :=
  isEquivalence_map_twoHomMap _ (E.model_complete.2 (1 : ℕ)).1 (E.part_complete.2 (1 : ℕ)).1
    (E.fullyFaithful x y) rfl rfl rfl rfl

/-- The 3-morphisms of finite tensor categories between images from the model are those of the
model. -/
theorem isEquivalence_twoHomImage_tc :
    (hoCat.map (twoHomImage ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) f f')).IsEquivalence := by
  have kM := (E.model_complete.2 (1 : ℕ)).1.kanComplex_level
  have kF := ((isFullyDualizableCategory_fusGamma E.pres).1.2 (1 : ℕ)).1.kanComplex_level
  have h₁ : (hoCat.map (twoHomImage (E.toFus.app (1 : ℕ)) f f')).IsEquivalence :=
    isEquivalence_map_twoHomMap _ (E.model_complete.2 (1 : ℕ)).1
      ((isFullyDualizableCategory_fusGamma E.pres).1.2 (1 : ℕ)).1
      ((isDwyerKanEquivalence_of_forall_isWeakEquivalence _ kM kF
        (E.toFus_weakEquivalence _)).2 x y) rfl rfl rfl rfl
  exact isEquivalence_map_twoHomImage_comp (E.toFus.app (1 : ℕ)) ((fusGamma.ι E.pres).app (1 : ℕ))
    f f' fun {_ _} ha hb {_ _} hm hm' =>
      haveI : IsIso (twoHomMap ((fusGamma.ι E.pres).app (1 : ℕ)) ha hb hm hm') :=
        FusionFieldTheory.isIso_twoHom_part (fusGamma_part E.pres) ha hb hm hm'
      isEquivalence_map_of_isIso _

variable {g h : hoCat (((E.model.obj (1 : ℕ)).homSpace x y).homSpace f f')}

/-- A multiple of the image of a 3-morphism of the model is the image of a 3-morphism whose image
among finite tensor categories is the product with an endomorphism of the unit that multiplies
the scalar `1` to `z`. -/
theorem exists_of_isScalarMultiple {z : ℂ} {η : g ⟶ h}
    {θ : (hoCat.map (twoHomImage (E.incl.app (1 : ℕ)) f f')).obj g ⟶
      (hoCat.map (twoHomImage (E.incl.app (1 : ℕ)) f f')).obj h}
    (H : E.IsScalarMultiple z ((hoCat.map (twoHomImage (E.incl.app (1 : ℕ)) f f')).map η) θ) :
    ∃ θ₀ : g ⟶ h, θ = (hoCat.map (twoHomImage (E.incl.app (1 : ℕ)) f f')).map θ₀ ∧
      IsMultipleBy (fun {_} φ => IsUnitMultiple φ (vectScalar E.pres 1) (vectScalar E.pres z))
        ((hoCat.map (twoHomImage ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) f f')).map η)
        ((hoCat.map (twoHomImage ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) f f')).map θ₀) := by
  obtain ⟨a, φ, ⟨m, ψ, hψ, i, rfl⟩, hθ⟩ := H
  have hθ' := hθ.conj i.symm
  simp only [Iso.symm_hom, Iso.symm_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id_assoc] at hθ'
  obtain ⟨θ₀, h₀, rfl⟩ := hθ'.exists_of_map E.model_complete E.part_complete E.incl E.fullyFaithful
  exact ⟨θ₀, rfl, _, _, hψ, h₀.map (E.toFus ≫ fusGamma.ι E.pres)⟩

universe v w

variable {B : Type w} [Category.{v} B] [Preadditive B] [Linear ℂ B]

/-- `preservesScalarMultiples_of_model` for the images themselves. -/
theorem preservesScalarMultiples_of_model_image
    (G : hoCat (((E.part.obj (1 : ℕ)).homSpace (objMap (E.incl.app (1 : ℕ)) x)
      (objMap (E.incl.app (1 : ℕ)) y)).homSpace (objMap (homSpaceMap (E.incl.app (1 : ℕ)) x y) f)
        (objMap (homSpaceMap (E.incl.app (1 : ℕ)) x y) f')) ⥤ B)
    (L : hoCat (((E.tc.obj (1 : ℕ)).homSpace
      (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) x)
      (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) y)).homSpace
        (objMap (homSpaceMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) x y) f)
        (objMap (homSpaceMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) x y) f')) ⥤ B)
    (hL : IsLinearFor (fun z {_ _} η θ => IsMultipleBy (fun {_} φ =>
      IsUnitMultiple φ (vectScalar E.pres 1) (vectScalar E.pres z)) η θ) L)
    (e : hoCat.map (twoHomImage (E.incl.app (1 : ℕ)) f f') ⋙ G ≅
      hoCat.map (twoHomImage ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) f f') ⋙ L) :
    E.PreservesScalarMultiples G := by
  intro z p q η θ hθ
  have := E.isEquivalence_twoHomImage_incl (f := f) (f' := f')
  let I := hoCat.map (twoHomImage (E.incl.app (1 : ℕ)) f f')
  let ip := I.objObjPreimageIso p
  let iq := I.objObjPreimageIso q
  obtain ⟨η₀, hη₀⟩ := I.map_surjective (ip.hom ≫ η ≫ iq.inv)
  obtain ⟨a, φ, hφ, hm⟩ := hθ
  have hm' : E.IsScalarMultiple z (I.map η₀) (ip.hom ≫ θ ≫ iq.inv) :=
    ⟨a, φ, hφ, by rw [hη₀]; exact hm.comp E.part_complete ip.hom iq.inv⟩
  obtain ⟨θ₀, h₀, h₁⟩ := E.exists_of_isScalarMultiple hm'
  have key : G.map (I.map θ₀) = z • G.map (I.map η₀) := by
    have n₁ := NatIso.naturality_1 e.symm η₀
    have n₂ := NatIso.naturality_1 e.symm θ₀
    simp only [Functor.comp_map] at n₁ n₂
    rw [← n₁, ← n₂, hL z _ _ h₁, Linear.smul_comp, Linear.comp_smul]
  rw [← h₀, hη₀] at key
  rw [G.map_comp, G.map_comp, G.map_comp, G.map_comp, ← Linear.comp_smul, ← Linear.smul_comp] at key
  exact (cancel_mono (G.map iq.inv)).1 ((cancel_epi (G.map ip.hom)).1 key)

/-- A comparison of 3-morphisms of the part between images from the model is linear if it agrees
with one among finite tensor categories that carries the products with the scalars to
multiples. -/
theorem preservesScalarMultiples_of_model {x' y' : (E.part.obj (1 : ℕ)).Obj}
    {k k' : ((E.part.obj (1 : ℕ)).homSpace x' y').Obj} (hx : objMap (E.incl.app (1 : ℕ)) x = x')
    (hy : objMap (E.incl.app (1 : ℕ)) y = y')
    (hk : objMap (homSpaceMapOfEq (E.incl.app (1 : ℕ)) hx hy) f = k)
    (hk' : objMap (homSpaceMapOfEq (E.incl.app (1 : ℕ)) hx hy) f' = k')
    {x'' y'' : (E.tc.obj (1 : ℕ)).Obj} {l l' : ((E.tc.obj (1 : ℕ)).homSpace x'' y'').Obj}
    (hx' : objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) x = x'')
    (hy' : objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) y = y'')
    (hl : objMap (homSpaceMapOfEq ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) hx' hy') f = l)
    (hl' : objMap (homSpaceMapOfEq ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) hx' hy') f' = l')
    (G : hoCat (((E.part.obj (1 : ℕ)).homSpace x' y').homSpace k k') ⥤ B)
    (L : hoCat (((E.tc.obj (1 : ℕ)).homSpace x'' y'').homSpace l l') ⥤ B)
    (hL : IsLinearFor (fun z {_ _} η θ => IsMultipleBy (fun {_} φ =>
      IsUnitMultiple φ (vectScalar E.pres 1) (vectScalar E.pres z)) η θ) L)
    (e : hoCat.map (twoHomMap (E.incl.app (1 : ℕ)) hx hy hk hk') ⋙ G ≅
      hoCat.map (twoHomMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) hx' hy' hl hl') ⋙ L) :
    E.PreservesScalarMultiples G := by
  subst hx hy hk hk' hx' hy' hl hl'
  exact E.preservesScalarMultiples_of_model_image G L hL e

end FusEmbedding

end HigherFusion
