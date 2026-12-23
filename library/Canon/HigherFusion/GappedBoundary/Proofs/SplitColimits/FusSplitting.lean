/-
Classes of retracts of identities split on the arrows between images of fusion categories.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.SplitRetractClass
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.RetractClasses
import Canon.Lemmas.HigherFusion.GappedBoundary.IdentityRetracts

/-!
# Retracts of identities split in `Fus`

A bimodule functor from a semisimple bimodule category to itself that is a retract of the identity
splits through a semisimple one. So classes of retracts of identities split at every arrow of the
fully dualizable part between images of fusion categories, through arrows between them.

* `HigherFusion.SplitsRetractsAt`: splitting at one arrow, with a condition on the summand.
* `HigherFusion.SplitsRetractsAt.map`, `HigherFusion.SplitsRetractsAt.of_map`: along maps that are
  equivalences on the categories of arrows.
* `HigherFusion.FusEmbedding.splitsRetractsAt_part`: the splitting in the part.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open BraidedDualizability.Reading
open FusionFieldTheory FusionFieldTheory.Dualizable
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion

variable {Y Z : NUpleSimplicialSpace.{0} 2}

/-- The classes of retracts of the identity of `l` split through objects with the property `S`. -/
def SplitsRetractsAt (S : Y.Obj → Prop) (l : Y.Obj) : Prop :=
  ∀ φ : hoCat.mk l ⟶ hoCat.mk l, IsIdRetractClass φ →
    ∃ (k : Y.Obj) (π : hoCat.mk l ⟶ hoCat.mk k) (j : hoCat.mk k ⟶ hoCat.mk l),
      S k ∧ j ≫ π = 𝟙 _ ∧ π ≫ j = φ

/-- Splitting passes along an isomorphism. -/
theorem SplitsRetractsAt.of_iso (hY : IsCompleteNFoldSegal Y) {S : Y.Obj → Prop} {l l' : Y.Obj}
    (i : hoCat.mk l ≅ hoCat.mk l') (h : SplitsRetractsAt S l) : SplitsRetractsAt S l' := by
  intro φ hφ
  obtain ⟨k, π, j, hk, h₁, h₂⟩ := h _ (hφ.conj hY i.symm)
  refine ⟨k, i.inv ≫ π, j ≫ i.hom, hk, ?_, ?_⟩
  · rw [Category.assoc, Iso.hom_inv_id_assoc, h₁]
  · rw [Category.assoc, reassoc_of% h₂]
    simp

variable (hY : IsCompleteNFoldSegal Y) (hZ : IsCompleteNFoldSegal Z) (f : Y ⟶ Z)
  (hf : ∀ a b, (hoCat.map (homSpaceMap f a b)).IsEquivalence)
  {S : Y.Obj → Prop} {S' : Z.Obj → Prop} {l : Y.Obj}

include hZ hf in
/-- Splitting passes to the image along a map that is an equivalence on categories of arrows. -/
theorem SplitsRetractsAt.map (hS : ∀ k, S k → S' (objMap f k)) (h : SplitsRetractsAt S l) :
    SplitsRetractsAt S' (objMap f l) := by
  rintro φ ⟨e, rfl, ⟨R⟩⟩
  have := hf l l
  let F := hoCat.map (homSpaceMap f l l)
  obtain ⟨e₀, he₀⟩ := hoCat.mk_bijective.2 (F.objPreimage (hoCat.mk e))
  let i : F.obj (hoCat.mk e₀) ≅ hoCat.mk e :=
    eqToIso (congrArg F.obj he₀) ≪≫ F.objObjPreimageIso _
  obtain ⟨R₀⟩ := nonempty_retract_of_map F (b := hoCat.mk (Y.idHom l)) i
    (eqToIso (congrArg hoCat.mk (objMap_homSpaceMap_idHom f l))) R
  obtain ⟨k, π, j, hk, h₁, h₂⟩ := h (hoCat.homMk e₀) ⟨e₀, rfl, ⟨R₀⟩⟩
  refine ⟨objMap f k, (hoCat.map f).map π, (hoCat.map f).map j, hS k hk, ?_, ?_⟩
  · exact ((hoCat.map f).map_comp j π).symm.trans
      ((congrArg _ h₁).trans ((hoCat.map f).map_id _))
  · exact ((hoCat.map f).map_comp π j).symm.trans ((congrArg _ h₂).trans
      ((hoCat.map_map_homMk f e₀).trans (homMk_eq_of_iso hZ i)))

include hY hZ hf in
/-- Splitting at an image passes back when the summands are images. -/
theorem SplitsRetractsAt.of_map
    (hS : ∀ k', S' k' → ∃ k, S k ∧ Nonempty (hoCat.mk (objMap f k) ≅ hoCat.mk k'))
    (h : SplitsRetractsAt S' (objMap f l)) : SplitsRetractsAt S l := by
  intro φ hφ
  obtain ⟨k', π', j', hk', h₁, h₂⟩ :=
    h ((hoCat.map f).map φ) (keepsIdRetracts_map f (hoCat.mk l) φ hφ)
  obtain ⟨k, hk, ⟨i⟩⟩ := hS k' hk'
  obtain ⟨_, _⟩ := full_faithful_map_of_homSpaceMap hY hZ f hf
  obtain ⟨π, hπ⟩ := (hoCat.map f).map_surjective (X := hoCat.mk l) (Y := hoCat.mk k) (π' ≫ i.inv)
  obtain ⟨j, hj⟩ := (hoCat.map f).map_surjective (X := hoCat.mk k) (Y := hoCat.mk l) (i.hom ≫ j')
  refine ⟨k, π, j, hk, (hoCat.map f).map_injective ?_, (hoCat.map f).map_injective ?_⟩
  · refine ((hoCat.map f).map_comp j π).trans (((congrArg₂ (· ≫ ·) hj hπ)).trans ?_)
    refine Eq.trans ?_ ((hoCat.map f).map_id _).symm
    exact (Category.assoc _ _ _).trans ((congrArg (i.hom ≫ ·)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ i.inv) h₁).trans
        (Category.id_comp _)))).trans i.hom_inv_id)
  · refine ((hoCat.map f).map_comp π j).trans (((congrArg₂ (· ≫ ·) hπ hj)).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (π' ≫ ·) (i.inv_hom_id_assoc j')).trans h₂)

section Moved

variable {X : NUpleSimplicialSpace.{0} 3}

/-- A levelwise weak equivalence is an equivalence on all categories of arrows between arrows. -/
theorem isEquivalence_map_homs_of_levelwise (hY : IsCompleteNFoldSegal Y)
    (hZ : IsCompleteNFoldSegal Z) (f : Y ⟶ Z) (hf : ∀ K, IsWeakEquivalence (f.app K))
    (a b : Y.Obj) : (hoCat.map (homSpaceMap f a b)).IsEquivalence := by
  rw [← homSpaceMapOfEq_rfl f a b]
  exact Core.isEquivalence_map_homSpaceMapOfEq (n := 0) hY hZ hf rfl rfl

/-- **Moving ends.** Splitting at the arrows in the component of `l` between equivalent ends gives
splitting at `l`. -/
theorem SplitsRetractsAt.of_moved (hX : IsCompleteNFoldSegal X) {p u p' u' : X.Obj}
    (hp : IsEquivalentObj X p p') (hu : IsEquivalentObj X u u')
    {S₀ : (X.homSpace p u).Obj → Prop} {S₁ : (X.homSpace p' u').Obj → Prop}
    (hS : ∀ (k' : (X.homSpace p' u').Obj) (k : (X.homSpace p u).Obj),
      SSet.π₀.mk (objMap (homSpaceArrow X p u) k) =
        SSet.π₀.mk (objMap (homSpaceArrow X p' u') k') → S₁ k' → S₀ k)
    (l : (X.homSpace p u).Obj)
    (h : ∀ l' : (X.homSpace p' u').Obj, SSet.π₀.mk (objMap (homSpaceArrow X p' u') l') =
      SSet.π₀.mk (objMap (homSpaceArrow X p u) l) → SplitsRetractsAt S₁ l') :
    SplitsRetractsAt S₀ l := by
  obtain ⟨γ, hγ₀, hγ₁⟩ := Core.exists_pathUple_obj hX hp
  obtain ⟨δ, hδ₀, hδ₁⟩ := Core.exists_pathUple_obj hX hu
  have hP := isCompleteNFoldSegal_homSpace (Core.isCompleteNFoldSegal_pathUple hX) γ δ
  have hH := isCompleteNFoldSegal_homSpace hX p u
  have hH' := isCompleteNFoldSegal_homSpace hX p' u'
  let m₀ := homSpaceMapOfEq (pathUple.ev X 0) hγ₀ hδ₀
  let m₁ := homSpaceMapOfEq (pathUple.ev X 1) hγ₁ hδ₁
  have h₀ : ∀ K, IsWeakEquivalence (m₀.app K) :=
    Core.isWeakEquivalence_homSpaceMapOfEq_ev hX 0 hγ₀ hδ₀
  have h₁ : ∀ K, IsWeakEquivalence (m₁.app K) :=
    Core.isWeakEquivalence_homSpaceMapOfEq_ev hX 1 hγ₁ hδ₁
  have move : ∀ k, SSet.π₀.mk (objMap (homSpaceArrow X p' u') (objMap m₁ k)) =
      SSet.π₀.mk (objMap (homSpaceArrow X p u) (objMap m₀ k)) := fun k =>
    ((congrArg SSet.π₀.mk (homSpaceArrow_app_homSpaceMapOfEq _ hγ₁ hδ₁ (op (zeroIndex 2)) k)).trans
      ((π₀_mk_pathSpace_ev _ _).symm.trans (congrArg SSet.π₀.mk
        (homSpaceArrow_app_homSpaceMapOfEq _ hγ₀ hδ₀ (op (zeroIndex 2)) k)).symm))
  have hb₀ := Core.objMap_bijective_of_isWeakEquivalence hP hH m₀ (h₀ _)
  have hb₁ := Core.objMap_bijective_of_isWeakEquivalence hP hH' m₁ (h₁ _)
  obtain ⟨k, hk⟩ := hb₀.2 l
  obtain ⟨i⟩ := hoCat.nonempty_iso_of_isEquivalentObj hk
  have hl := HigherCat.Bridge.π₀_mk_app_eq ((homSpaceArrow X p u).app (op (zeroIndex 2)))
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal hH _ _).1 hk)
  refine SplitsRetractsAt.of_iso hH i ((SplitsRetractsAt.of_map hP hH' m₁
    (isEquivalence_map_homs_of_levelwise hP hH' m₁ h₁) (S := fun t => S₁ (objMap m₁ t) ∨
      ∃ k', S₁ k' ∧ IsEquivalentObj (X.homSpace p' u') (objMap m₁ t) k')
    (fun k' hk' => ?_) (h _ ((move k).trans hl))).map hH m₀
      (isEquivalence_map_homs_of_levelwise hP hH m₀ h₀) fun t ht => ?_)
  · obtain ⟨t, ht⟩ := hb₁.2 k'
    obtain ⟨j⟩ := hoCat.nonempty_iso_of_isEquivalentObj ht
    exact ⟨t, Or.inr ⟨k', hk', ht⟩, ⟨j⟩⟩
  · obtain ht | ⟨k', hk', he⟩ := ht
    · exact hS _ _ (move t).symm ht
    · exact hS k' _ ((move t).symm.trans (HigherCat.Bridge.π₀_mk_app_eq
        ((homSpaceArrow X p' u').app (op (zeroIndex 2)))
        ((isEquivalentObj_iff_of_isCompleteNFoldSegal hH' _ _).1 he))) hk'

end Moved

/-- Splitting read through an equivalence with the category of endomorphisms of `l`. -/
theorem splitsRetractsAt_of_equivalence {W : NUpleSimplicialSpace.{0} 2}
    (hW : IsCompleteNFoldSegal W) {l : W.Obj} {K : Type*} [Category K]
    (T : K ⥤ hoCat (W.homSpace l l)) [T.IsEquivalence] (u : K)
    (hu : Nonempty (T.obj u ≅ hoCat.mk (W.idHom l))) {S : W.Obj → Prop}
    (h : ∀ a, Retract a u → ∃ (k : W.Obj) (π : hoCat.mk l ⟶ hoCat.mk k)
      (j : hoCat.mk k ⟶ hoCat.mk l), S k ∧ j ≫ π = 𝟙 _ ∧ π ≫ j = hoCat.homMk (T.obj a).as) :
    SplitsRetractsAt S l := by
  rintro φ ⟨e, rfl, ⟨R⟩⟩
  obtain ⟨i₀⟩ := hu
  obtain ⟨R₀⟩ := nonempty_retract_of_map T (T.objObjPreimageIso (hoCat.mk e)) i₀ R
  obtain ⟨k, π, j, hk, h₁, h₂⟩ := h _ R₀
  exact ⟨k, π, j, hk, h₁, h₂.trans (homMk_eq_of_iso hW (T.objObjPreimageIso (hoCat.mk e)))⟩

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)

/-- **Retracts of identities split between labels.** -/
theorem splitsRetractsAt_one {Φ Ψ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ)
    (hΨ : IsFusionCat Ψ) (M : FinBimodCat ℂ Φ Ψ) [IsSemisimple M.carrier] :
    SplitsRetractsAt (fun k => objMap (homSpaceArrow _ (P.obj Φ) (P.obj Ψ)) k ∈ fusArrows P)
      (P.one M) := by
  have := isEquivalence_threeFunctor P M M
  refine splitsRetractsAt_of_equivalence (isCompleteNFoldSegal_oneHom P Φ Ψ)
    (threeFunctor P M M) (𝟙 M) (hoCat.nonempty_iso_of_isEquivalentObj (P.two_id M)) fun a R => ?_
  obtain ⟨N, hN, i, q, ⟨hiq⟩, ⟨hqi⟩⟩ := exists_split_of_retract_id (R := R)
  exact ⟨P.one N, twoClass P q, twoClass P i,
    ⟨Φ, Ψ, N, hΦ, hΨ, hN, IsEquivalentObj.refl _ _⟩,
    (twoClass_comp P i q).symm.trans (((twoClass_eq_iff P).2 ⟨hiq⟩).trans (twoClass_id P N)),
    (twoClass_comp P q i).symm.trans ((twoClass_eq_iff P).2 ⟨hqi⟩)⟩

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- An arrow among finite tensor categories between images from the model that is one of `Fus` is
equivalent to the image of an arrow of the model. -/
theorem exists_model_of_mem_fusArrows {x y : (E.model.obj (1 : ℕ)).Obj}
    (k : ((E.tc.obj (1 : ℕ)).homSpace (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) x)
      (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) y)).Obj)
    (hk : objMap (homSpaceArrow _ _ _) k ∈ fusArrows E.pres) :
    ∃ k₀ : ((E.model.obj (1 : ℕ)).homSpace x y).Obj,
      Nonempty (hoCat.mk (objMap (homSpaceMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) x y) k₀)
        ≅ hoCat.mk k) := by
  let P := E.pres
  let τ' := (fusGamma.ι P).app (1 : ℕ)
  obtain ⟨Φ, Ψ, M, hΦ, hΨ, hM, he⟩ := hk
  obtain ⟨z, hz⟩ := (mem_range_fusGamma_iff P (1 : ℕ) (op (CobordismProgram.arrowIndex 2))
    (objMap (homSpaceArrow _ _ _) k)).2 fun g e =>
      (edgeClass_congr g e ((isEquivalentObj_iff_of_isCompleteNFoldSegal
        (isCompleteNFoldSegal_firstArrows P.complete) _ _).1 he)) ▸
        (mem_range_fusGamma_iff P (1 : ℕ) _ _).1
          ⟨⟨labelPoint P M, labelPoint_mem_fusGamma P hΦ hΨ M hM⟩, rfl⟩ g e
  obtain ⟨w, hw⟩ := mem_range_homSpaceMapOfEq (f := τ')
    (fun K => isComponentInclusion_fusGamma P _ K)
    (x := objMap (E.toFus.app (1 : ℕ)) x) (y := objMap (E.toFus.app (1 : ℕ)) y) rfl rfl
    (op (zeroIndex 2)) k ⟨z, hz⟩
  have hD := (isDwyerKanEquivalence_of_forall_isWeakEquivalence (E.toFus.app (1 : ℕ))
    (E.model_complete.2 (1 : ℕ)).1.kanComplex_level
    ((isFullyDualizableCategory_fusGamma P).1.2 (1 : ℕ)).1.kanComplex_level
    (E.toFus_weakEquivalence _)).2 x y
  obtain ⟨k₀, hk₀⟩ := hD.1 w
  refine ⟨k₀, hoCat.nonempty_iso_of_isEquivalentObj ?_⟩
  have h := IsEquivalentObj.map (homSpaceMapOfEq τ' rfl rfl) hk₀
  rw [show objMap (homSpaceMapOfEq τ' rfl rfl) w = k from hw] at h
  rw [homSpaceMapOfEq_rfl] at h
  exact cast (congrArg (fun v : _ ⟶ _ => IsEquivalentObj _ (objMap v k₀) k)
    (homSpaceMap_comp (E.toFus.app (1 : ℕ)) τ' x y).symm) h

/-- Classes of retracts of identities split at the arrows of the part between images of fusion
categories. -/
theorem splitsRetractsAt_image {x y : (E.model.obj (1 : ℕ)).Obj}
    (l : ((E.part.obj (1 : ℕ)).homSpace (objMap (E.incl.app (1 : ℕ)) x)
      (objMap (E.incl.app (1 : ℕ)) y)).Obj) : SplitsRetractsAt (fun _ => True) l := by
  let P := E.pres
  let τ := (E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)
  have hpart := isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ))
    (objMap (E.incl.app (1 : ℕ)) x) (objMap (E.incl.app (1 : ℕ)) y)
  have hM := isCompleteNFoldSegal_homSpace (E.model_complete.2 (1 : ℕ)) x y
  obtain ⟨k, hk⟩ := (E.fullyFaithful x y).1 l
  obtain ⟨i⟩ := hoCat.nonempty_iso_of_isEquivalentObj hk
  refine SplitsRetractsAt.of_iso hpart i (SplitsRetractsAt.map hpart _ (fun a b => ?_)
    (S := fun _ => True) (fun _ _ => trivial) ?_)
  · exact HoCatSanity.hoCat.map_isEquivalence_of_isNFoldSegal (hM.1.homSpace a b)
      (hpart.1.homSpace _ _) _ ((E.fullyFaithful x y).2 a b)
  obtain ⟨Φ, hΦ, hx⟩ := E.exists_isFusionCat_toTC x
  obtain ⟨Ψ, hΨ, hy⟩ := E.exists_isFusionCat_toTC y
  have hT := isCompleteNFoldSegal_homSpace P.complete (objMap τ x) (objMap τ y)
  refine SplitsRetractsAt.of_map hM hT (homSpaceMap τ x y) (fun a b => ?_)
    (S' := fun t => objMap (homSpaceArrow _ _ _) t ∈ fusArrows P)
    (fun t ht => ?_) (SplitsRetractsAt.of_moved P.complete (isEquivalentObj_symm hx)
      (isEquivalentObj_symm hy) (fun k' t e hk' => mem_fusArrows_of_π₀_mk_eq P hk' e.symm) _
      fun l' hl' => ?_)
  · exact E.isEquivalence_twoHomImage_tc (f := a) (f' := b)
  · obtain ⟨k₀, hk₀⟩ := E.exists_model_of_mem_fusArrows t ht
    exact ⟨k₀, trivial, hk₀⟩
  obtain ⟨M, hMl⟩ := P.one_essSurj l'
  obtain ⟨j⟩ := hoCat.nonempty_iso_of_isEquivalentObj hMl
  have : IsSemisimple M.carrier := isSemisimple_of_labelPoint_mem P hΦ hΨ M
    (mem_fusArrows_of_π₀_mk_eq P (E.homSpaceArrow_toTC_mem k) (hl'.symm.trans
      (HigherCat.Bridge.π₀_mk_app_eq ((homSpaceArrow _ _ _).app (op (zeroIndex 2)))
        ((isEquivalentObj_iff_of_isCompleteNFoldSegal
          (isCompleteNFoldSegal_oneHom P _ _) _ _).1 hMl).symm)))
  exact (splitsRetractsAt_one P hΦ hΨ M).of_iso (isCompleteNFoldSegal_oneHom P _ _) j

/-- **Retracts of identities split in the part** at the arrows between objects equivalent to
images of fusion categories. -/
theorem splitsRetractsAt_part {p u : (E.part.obj (1 : ℕ)).Obj}
    {x y : (E.model.obj (1 : ℕ)).Obj}
    (hp : IsEquivalentObj (E.part.obj (1 : ℕ)) (objMap (E.incl.app (1 : ℕ)) x) p)
    (hu : IsEquivalentObj (E.part.obj (1 : ℕ)) (objMap (E.incl.app (1 : ℕ)) y) u)
    (l : ((E.part.obj (1 : ℕ)).homSpace p u).Obj) : SplitsRetractsAt (fun _ => True) l :=
  SplitsRetractsAt.of_moved (E.part_complete.2 (1 : ℕ)) (isEquivalentObj_symm hp)
    (isEquivalentObj_symm hu) (S₁ := fun _ => True) (fun _ _ _ _ => trivial) l
    fun l' _ => E.splitsRetractsAt_image l'

end FusEmbedding

end HigherFusion

end
