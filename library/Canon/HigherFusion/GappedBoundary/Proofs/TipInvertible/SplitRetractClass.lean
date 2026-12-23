/-
Classes of retracts of identities split on 1-morphisms out of a unit to an image.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Labels
import Canon.FusionFieldTheory.Proofs.Extension.ComponentHoms
import Canon.HigherFusion.GappedBoundary.Proofs.FusDuals.Main
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.ModelIdempotents
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.RetractClasses
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.HigherFusion.GappedBoundary.IdentityRetracts

/-!
# Splitting classes of retracts of identities

A bimodule endofunctor of a semisimple bimodule category that is a retract of the identity splits
through a semisimple bimodule category. So classes of retracts of identities split on 1-morphisms
of `Fus`, hence between images of fusion categories in the fully dualizable part and on
1-morphisms from a unit to such an image.

* `HigherFusion.exists_split_label`: at a semisimple label.
* `HigherFusion.FusEmbedding.splitsIdRetracts_model`: in the model of `Fus`.
* `HigherFusion.FusEmbedding.exists_split_idRetractClass`: from a unit to an image.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open FusionFieldTheory FusionFieldTheory.Dualizable BraidedDualizability.Reading
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion

variable {Y Z : NUpleSimplicialSpace.{0} 2}

/-- All classes of retracts of identities split. -/
def SplitsIdRetracts (Y : NUpleSimplicialSpace.{0} 2) : Prop :=
  ∀ ⦃w : Y.Obj⦄ ⦃φ : hoCat.mk w ⟶ hoCat.mk w⦄, IsIdRetractClass φ →
    ∃ (W : Y.Obj) (inc : hoCat.mk W ⟶ hoCat.mk w) (prj : hoCat.mk w ⟶ hoCat.mk W),
      inc ≫ prj = 𝟙 _ ∧ prj ≫ inc = φ

section Category

variable {K L : Type*} [Category K] [Category L]

/-- A splitting is carried along an isomorphism of the object. -/
theorem split_of_conj {W a b : K} (j : a ≅ b) {φ : b ⟶ b} {inc : W ⟶ a} {prj : a ⟶ W}
    (h₁ : inc ≫ prj = 𝟙 W) (h₂ : prj ≫ inc = j.hom ≫ φ ≫ j.inv) :
    (inc ≫ j.hom) ≫ (j.inv ≫ prj) = 𝟙 W ∧ (j.inv ≫ prj) ≫ (inc ≫ j.hom) = φ :=
  ⟨by simp [h₁], by simp [reassoc_of% h₂]⟩

/-- The image of a splitting, carried along an isomorphism of the object, splits. -/
theorem split_of_map (F : K ⥤ L) {W a : K} {b : L} (i : F.obj a ≅ b) {ψ : a ⟶ a} {φ : b ⟶ b}
    (e : F.map ψ = i.hom ≫ φ ≫ i.inv) {inc : W ⟶ a} {prj : a ⟶ W} (h₁ : inc ≫ prj = 𝟙 W)
    (h₂ : prj ≫ inc = ψ) :
    (F.map inc ≫ i.hom) ≫ (i.inv ≫ F.map prj) = 𝟙 (F.obj W) ∧
      (i.inv ≫ F.map prj) ≫ (F.map inc ≫ i.hom) = φ :=
  split_of_conj i (by rw [← F.map_comp, h₁, F.map_id]) (by rw [← F.map_comp, h₂, e])

/-- A splitting of the image by an image gives a splitting, for a fully faithful functor. -/
theorem exists_split_preimage (F : K ⥤ L) [F.Full] [F.Faithful] {w W : K} {φ : w ⟶ w} {W' : L}
    (i : F.obj W ≅ W') (inc' : W' ⟶ F.obj w) (prj' : F.obj w ⟶ W') (h₁ : inc' ≫ prj' = 𝟙 W')
    (h₂ : prj' ≫ inc' = F.map φ) :
    ∃ (inc : W ⟶ w) (prj : w ⟶ W), inc ≫ prj = 𝟙 W ∧ prj ≫ inc = φ :=
  ⟨F.preimage (i.hom ≫ inc'), F.preimage (prj' ≫ i.inv),
    F.map_injective (by simp [reassoc_of% h₁]), F.map_injective (by simp [h₂])⟩

end Category

/-- Maps keep classes of retracts of identities, in dimension two. -/
theorem IsIdRetractClass.map_two (f : Y ⟶ Z) {w : Y.Obj} {φ : hoCat.mk w ⟶ hoCat.mk w}
    (h : IsIdRetractClass φ) : IsIdRetractClass (a := objMap f w) ((hoCat.map f).map φ) :=
  keepsIdRetracts_map f _ φ h

/-- Conjugation keeps classes of retracts of identities, in dimension two. -/
theorem IsIdRetractClass.conj_two (hY : IsCompleteNFoldSegal Y) {a b : Y.Obj}
    {φ : hoCat.mk a ⟶ hoCat.mk a} (h : IsIdRetractClass φ) (i : hoCat.mk b ≅ hoCat.mk a) :
    IsIdRetractClass (i.hom ≫ φ ≫ i.inv) :=
  h.conj hY i.symm

section Transfer

variable (hY : IsCompleteNFoldSegal Y) (hZ : IsCompleteNFoldSegal Z) (f : Y ⟶ Z)
  (hh : ∀ a b, (hoCat.map (homSpaceMap f a b)).IsEquivalence)

omit hh in
include hY hZ in
/-- A levelwise weak equivalence is an equivalence on arrows and reaches every object. -/
theorem equivalence_on_arrows_of_isWeakEquivalence (hf : ∀ K, IsWeakEquivalence (f.app K)) :
    (∀ a b, (hoCat.map (homSpaceMap f a b)).IsEquivalence) ∧
      ∀ b, ∃ a, IsEquivalentObj Z (objMap f a) b :=
  ⟨fun _ _ => Core.isEquivalence_map_homSpaceMapOfEq hY hZ hf rfl rfl,
    (Core.objMap_bijective_of_isWeakEquivalence hY hZ f (hf _)).2⟩

include hY hZ hh in
/-- A map that is an equivalence on arrows is fully faithful on classes. -/
theorem full_faithful_map_of_homSpaceMap : (hoCat.map f).Full ∧ (hoCat.map f).Faithful := by
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · rintro ⟨a⟩ ⟨b⟩ ψ
    obtain ⟨p, rfl⟩ := hoCat.exists_homMk_eq hZ.1.isSegalSpace_zeroSlice ψ
    have := hh a b
    let Φ := hoCat.map (homSpaceMap f a b)
    exact ⟨hoCat.homMk (Φ.objPreimage (hoCat.mk p)).as, (hoCat.map_map_homMk f _).trans
      (homMk_eq_of_iso hZ (Φ.objObjPreimageIso (hoCat.mk p)))⟩
  · rintro ⟨a⟩ ⟨b⟩ ψ ψ' h
    obtain ⟨p, rfl⟩ := hoCat.exists_homMk_eq hY.1.isSegalSpace_zeroSlice ψ
    obtain ⟨q, rfl⟩ := hoCat.exists_homMk_eq hY.1.isSegalSpace_zeroSlice ψ'
    have := hh a b
    let Φ := hoCat.map (homSpaceMap f a b)
    obtain ⟨i⟩ := nonempty_iso_of_homMk_eq hZ
      (((hoCat.map_map_homMk f p).symm.trans h).trans (hoCat.map_map_homMk f q))
    exact homMk_eq_of_iso hY (Φ.preimageIso (X := hoCat.mk p) (Y := hoCat.mk q) i)

include hZ hh in
/-- A class of a retract of an identity comes from one, up to an isomorphism of its ends. -/
theorem exists_idRetractClass_preimage (hs : ∀ b, ∃ a, IsEquivalentObj Z (objMap f a) b)
    {b : Z.Obj} {φ : hoCat.mk b ⟶ hoCat.mk b} (hφ : IsIdRetractClass φ) :
    ∃ (a : Y.Obj) (i : hoCat.mk (objMap f a) ≅ hoCat.mk b) (ψ : hoCat.mk a ⟶ hoCat.mk a),
      IsIdRetractClass ψ ∧ (hoCat.map f).map ψ = i.hom ≫ φ ≫ i.inv := by
  obtain ⟨a, ha⟩ := hs b
  obtain ⟨i⟩ := hoCat.nonempty_iso_of_isEquivalentObj ha
  obtain ⟨e', he', ⟨R'⟩⟩ := hφ.conj_two hZ i
  have := hh a a
  let Φ := hoCat.map (homSpaceMap f a a)
  let κ := Φ.objObjPreimageIso (hoCat.mk e')
  exact ⟨a, i, _, ⟨(Φ.objPreimage (hoCat.mk e')).as, rfl, nonempty_retract_of_map Φ
    (Iso.refl _) (Iso.refl _) ((Retract.ofIso κ).trans (R'.trans (Retract.ofIso
      (eqToIso (congrArg hoCat.mk (objMap_homSpaceMap_idHom f a)).symm))))⟩,
    (hoCat.map_map_homMk f _).trans ((homMk_eq_of_iso hZ κ).trans he')⟩

include hZ hh in
/-- Splittings pass forward along equivalences. -/
theorem SplitsIdRetracts.map (hs : ∀ b, ∃ a, IsEquivalentObj Z (objMap f a) b)
    (h : SplitsIdRetracts Y) : SplitsIdRetracts Z := by
  intro b φ hφ
  obtain ⟨a, i, ψ, hψ, eψ⟩ := exists_idRetractClass_preimage hZ f hh hs hφ
  obtain ⟨W, inc, prj, h₁, h₂⟩ := h hψ
  exact ⟨objMap f W, _, _, split_of_map (hoCat.map f) i eψ h₁ h₂⟩

include hY hZ hh in
/-- Splittings pass backward along equivalences. -/
theorem SplitsIdRetracts.comap (hs : ∀ b, ∃ a, IsEquivalentObj Z (objMap f a) b)
    (h : SplitsIdRetracts Z) : SplitsIdRetracts Y := by
  intro w φ hφ
  obtain ⟨W', inc, prj, h₁, h₂⟩ := h (hφ.map_two f)
  obtain ⟨W, hW⟩ := hs W'
  obtain ⟨i⟩ := hoCat.nonempty_iso_of_isEquivalentObj hW
  obtain ⟨_, _⟩ := full_faithful_map_of_homSpaceMap hY hZ f hh
  exact ⟨W, exists_split_preimage (hoCat.map f) (W := hoCat.mk W) i inc prj h₁ h₂⟩

end Transfer

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)

/-- Classes of retracts of identities, read among the arrows of a space of dimension two. -/
theorem IsIdRetractClass.exists_retract {Y : NUpleSimplicialSpace.{0} 2} {a : Y.Obj}
    {φ : hoCat.mk a ⟶ hoCat.mk a} (h : IsIdRetractClass φ) :
    ∃ e : (Y.homSpace a a).Obj, hoCat.homMk e = φ ∧
      Nonempty (Retract (hoCat.mk e) (hoCat.mk (Y.idHom a))) :=
  h

/-- Isomorphic arrows of a space of dimension two have one class. -/
theorem homMk_eq_of_two_iso {Y : NUpleSimplicialSpace.{0} 2} (hY : IsCompleteNFoldSegal Y)
    {a b : Y.Obj} {p q : (Y.homSpace a b).Obj} (i : hoCat.mk p ≅ hoCat.mk q) :
    hoCat.homMk p = hoCat.homMk q :=
  homMk_eq_of_iso hY i

/-- A retract of the identity of a label is the label of a retract of the identity functor. -/
theorem exists_functor_of_retract {C D : FinTensorCat.{0, 0, 1} ℂ} (M : FinBimodCat ℂ C D)
    {e : (twoHom (A.obj (1 : ℕ)) (P.one M) (P.one M)).Obj}
    (R : Retract (hoCat.mk e)
      (hoCat.mk ((oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).idHom (P.one M)))) :
    ∃ f : M ⟶ M, Nonempty (Retract f (𝟙 M)) ∧ Nonempty (hoCat.mk (P.two f) ≅ hoCat.mk e) := by
  obtain ⟨i₁⟩ := hoCat.nonempty_iso_of_isEquivalentObj (P.two_id M)
  have := isEquivalence_threeFunctor P M M
  have κ : (threeFunctor P M M).obj ((threeFunctor P M M).objPreimage (hoCat.mk e)) ≅ hoCat.mk e :=
    (threeFunctor P M M).objObjPreimageIso (hoCat.mk e)
  have h : ∀ f : M ⟶ M, (threeFunctor P M M).obj f = hoCat.mk (P.two f) := fun _ => rfl
  exact ⟨_, nonempty_retract_of_map (threeFunctor P M M) (Iso.refl _) (Iso.refl _)
    ((Retract.ofIso κ).trans
    (R.trans (Retract.ofIso (i₁.symm.trans (eqToIso (h (𝟙 M)).symm))))),
    ⟨(eqToIso (h _).symm).trans κ⟩⟩

/-- **Classes of retracts of identities split at semisimple labels.** -/
theorem exists_split_label {C D : FinTensorCat.{0, 0, 1} ℂ} (M : FinBimodCat ℂ C D)
    [IsSemisimple M.carrier] {φ : (hoCat.mk (P.one M) :
      hoCat (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D))) ⟶ hoCat.mk (P.one M)}
    (hφ : IsIdRetractClass φ) :
    ∃ (N : FinBimodCat ℂ C D) (_ : IsSemisimple N.carrier)
      (inc : hoCat.mk (P.one N) ⟶ hoCat.mk (P.one M))
      (prj : hoCat.mk (P.one M) ⟶ hoCat.mk (P.one N)), inc ≫ prj = 𝟙 _ ∧ prj ≫ inc = φ := by
  obtain ⟨e, rfl, ⟨R⟩⟩ := hφ.exists_retract
  obtain ⟨f, ⟨R₀⟩, ⟨κ⟩⟩ := exists_functor_of_retract P M R
  obtain ⟨N, hN, i, q, ⟨u⟩, ⟨v⟩⟩ := exists_split_of_retract_id R₀
  have h₁ : twoClass P i ≫ twoClass P q = 𝟙 _ := by
    rw [← twoClass_comp, (twoClass_eq_iff P).2 ⟨u⟩, twoClass_id]
  have h₂ : twoClass P q ≫ twoClass P i = hoCat.homMk e :=
    ((twoClass_comp P q i).symm.trans ((twoClass_eq_iff P).2 ⟨v⟩)).trans
      (homMk_eq_of_two_iso (isCompleteNFoldSegal_oneHom P C D) κ)
  exact ⟨N, hN, twoClass P i, twoClass P q, h₁, h₂⟩

/-- Equivalent arrows have their points in one component of all arrows. -/
theorem π₀_mk_homSpaceArrow_eq {X : NUpleSimplicialSpace.{0} 3} (hX : IsCompleteNFoldSegal X)
    {a b : X.Obj} {f g : (X.homSpace a b).Obj} (h : IsEquivalentObj (X.homSpace a b) f g) :
    SSet.π₀.mk (objMap (homSpaceArrow X a b) f) = SSet.π₀.mk (objMap (homSpaceArrow X a b) g) :=
  Bridge.π₀_mk_app_eq ((homSpaceArrow X a b).app (op (zeroIndex 2)))
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hX a b) _ _).1 h)

/-- Arrows at the two ends of an arrow of paths have their points in one component. -/
theorem π₀_mk_homSpaceArrow_ev {X : NUpleSimplicialSpace.{0} 3} {γ δ : (pathUple X).Obj}
    {a b a' b' : X.Obj} (ha : objMap (pathUple.ev X 0) γ = a)
    (hb : objMap (pathUple.ev X 0) δ = b) (ha' : objMap (pathUple.ev X 1) γ = a')
    (hb' : objMap (pathUple.ev X 1) δ = b') (k : ((pathUple X).homSpace γ δ).Obj) :
    SSet.π₀.mk (objMap (homSpaceArrow X a b)
        (objMap (homSpaceMapOfEq (pathUple.ev X 0) ha hb) k)) =
      SSet.π₀.mk (objMap (homSpaceArrow X a' b')
        (objMap (homSpaceMapOfEq (pathUple.ev X 1) ha' hb') k)) :=
  (congrArg SSet.π₀.mk (homSpaceArrow_app_homSpaceMapOfEq _ ha hb (op (zeroIndex 2)) k)).trans
    ((π₀_mk_pathSpace_ev _ _).trans (congrArg SSet.π₀.mk
      (homSpaceArrow_app_homSpaceMapOfEq _ ha' hb' (op (zeroIndex 2)) k)).symm)

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- An arrow among finite tensor categories between images of the model that lies in the
component of a 1-morphism of `Fus` is, up to equivalence, the image of an arrow of the model. -/
theorem exists_isEquivalentObj_toTC {x y : (E.model.obj (1 : ℕ)).Obj}
    (z : ((E.tc.obj (1 : ℕ)).homSpace (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) x)
      (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) y)).Obj)
    {Φ Ψ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ) (hΨ : IsFusionCat Ψ)
    (N : FinBimodCat ℂ Φ Ψ) (hN : IsSemisimple N.carrier)
    (h : SSet.π₀.mk (objMap (homSpaceArrow _ _ _) z) = SSet.π₀.mk (labelPoint E.pres N)) :
    ∃ k, IsEquivalentObj _
      (objMap (homSpaceMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) x y) k) z := by
  let t := E.toFus.app (1 : ℕ)
  let ι := (fusGamma.ι E.pres).app (1 : ℕ)
  obtain ⟨s, hs⟩ := mem_range_homSpaceMapOfEq (f := ι)
    (fun K => (fusGamma_part E.pres (1 : ℕ) K).1) (x := objMap t x) (y := objMap t y) rfl rfl
    (op (zeroIndex 2)) z
    (((fusGamma_part E.pres (1 : ℕ) _).1.mem_range_of_π₀_eq h.symm).1
      ⟨⟨_, labelPoint_mem_fusGamma E.pres hΦ hΨ N hN⟩, rfl⟩)
  have hF := (isFullyDualizableCategory_fusGamma E.pres).1.2 (1 : ℕ)
  have kF : ∀ M, SSet.KanComplex (((fusGamma E.pres).obj (1 : ℕ)).obj M) := fun M => hF.2.1 M.unop
  have hM := E.model_complete.2 (1 : ℕ)
  obtain ⟨k, hk⟩ := (Core.objMap_bijective_of_isWeakEquivalence
    (isCompleteNFoldSegal_homSpace hM x y) (isCompleteNFoldSegal_homSpace hF _ _)
    (homSpaceMapOfEq t rfl rfl) (isWeakEquivalence_homSpaceMapOfEq_app t rfl rfl
      (fun M => hM.2.1 M.unop) kF (E.toFus_weakEquivalence _) _)).2 s
  refine ⟨k, ?_⟩
  subst hs
  exact (congrArg (fun o => IsEquivalentObj _ o _)
    (congrArg (fun g => objMap g k) (homSpaceMap_comp t ι x y))).mpr
      (hk.map (homSpaceMapOfEq ι rfl rfl))

/-- An image of a class of a retract of an identity splits among finite tensor categories,
through an arrow in the component of a semisimple label. -/
theorem exists_split_toTC {x y : (E.model.obj (1 : ℕ)).Obj}
    {w : ((E.model.obj (1 : ℕ)).homSpace x y).Obj} {φ : hoCat.mk w ⟶ hoCat.mk w}
    (hφ : IsIdRetractClass φ) :
    ∃ (W : ((E.tc.obj (1 : ℕ)).homSpace (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) x)
        (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) y)).Obj)
      (Φ : FinTensorCat.{0, 0, 1} ℂ) (Ψ : FinTensorCat.{0, 0, 1} ℂ) (N : FinBimodCat ℂ Φ Ψ)
      (_ : IsFusionCat Φ) (_ : IsFusionCat Ψ) (_ : IsSemisimple N.carrier),
      SSet.π₀.mk (objMap (homSpaceArrow _ _ _) W) = SSet.π₀.mk (labelPoint E.pres N) ∧
        ∃ (inc : hoCat.mk W ⟶ (hoCat.map (homSpaceMap
            ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) x y)).obj (hoCat.mk w))
          (prj : (hoCat.map (homSpaceMap
            ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) x y)).obj (hoCat.mk w) ⟶ hoCat.mk W),
          inc ≫ prj = 𝟙 _ ∧ prj ≫ inc =
            (hoCat.map (homSpaceMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) x y)).map φ := by
  let P := E.pres
  let τ := (E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)
  have hX : IsCompleteNFoldSegal (E.tc.obj (1 : ℕ)) := P.complete
  obtain ⟨Φ, hΦ, hx⟩ := E.exists_isFusionCat_toTC x
  obtain ⟨Ψ, hΨ, hy⟩ := E.exists_isFusionCat_toTC y
  obtain ⟨γ, g₀, g₁⟩ := Core.exists_pathUple_obj hX (isEquivalentObj_symm hx)
  obtain ⟨δ, d₀, d₁⟩ := Core.exists_pathUple_obj hX (isEquivalentObj_symm hy)
  let p₀ := homSpaceMapOfEq (pathUple.ev _ 0) g₀ d₀
  let p₁ := homSpaceMapOfEq (pathUple.ev _ 1) g₁ d₁
  have w₀ := Core.isWeakEquivalence_homSpaceMapOfEq_ev hX 0 g₀ d₀
  have w₁ := Core.isWeakEquivalence_homSpaceMapOfEq_ev hX 1 g₁ d₁
  have hB := isCompleteNFoldSegal_homSpace (Core.isCompleteNFoldSegal_pathUple hX) γ δ
  have h₀ := isCompleteNFoldSegal_homSpace hX (objMap τ x) (objMap τ y)
  have h₁ := isCompleteNFoldSegal_oneHom P Φ Ψ
  obtain ⟨a, i₀, ψ, hψ, eψ⟩ := exists_idRetractClass_preimage h₀ p₀
    (equivalence_on_arrows_of_isWeakEquivalence hB h₀ p₀ w₀).1
    (equivalence_on_arrows_of_isWeakEquivalence hB h₀ p₀ w₀).2
    (hφ.map_two (homSpaceMap τ x y))
  obtain ⟨M, hM⟩ := P.one_essSurj (objMap p₁ a)
  obtain ⟨j⟩ := hoCat.nonempty_iso_of_isEquivalentObj hM
  have : IsSemisimple M.carrier := isSemisimple_of_labelPoint_mem P hΦ hΨ M
    (mem_fusArrows_of_π₀_mk_eq P (E.homSpaceArrow_toTC_mem w)
      ((π₀_mk_homSpaceArrow_eq hX (isEquivalentObj_of_hoCat_iso h₀ i₀.symm)).trans
        ((π₀_mk_homSpaceArrow_ev g₀ d₀ g₁ d₁ a).trans (π₀_mk_homSpaceArrow_eq hX hM).symm)))
  obtain ⟨N, hN, inc, prj, hip, hpi⟩ := exists_split_label P M
    ((hψ.map_two p₁).conj_two h₁ j)
  obtain ⟨b, hb⟩ := (Core.objMap_bijective_of_isWeakEquivalence hB h₁ p₁ (w₁ _)).2 (P.one N)
  obtain ⟨l⟩ := hoCat.nonempty_iso_of_isEquivalentObj hb
  obtain ⟨_, _⟩ := full_faithful_map_of_homSpaceMap hB h₁ p₁
    (equivalence_on_arrows_of_isWeakEquivalence hB h₁ p₁ w₁).1
  obtain ⟨hip', hpi'⟩ := split_of_conj j hip hpi
  obtain ⟨inc₁, prj₁, hip₁, hpi₁⟩ := exists_split_preimage (hoCat.map p₁) (W := hoCat.mk b) l
    _ _ hip' hpi'
  exact ⟨objMap p₀ b, Φ, Ψ, N, hΦ, hΨ, hN,
    (π₀_mk_homSpaceArrow_ev g₀ d₀ g₁ d₁ b).trans (π₀_mk_homSpaceArrow_eq hX hb),
    _, _, split_of_map (hoCat.map p₀) i₀ eψ hip₁ hpi₁⟩

/-- **Classes of retracts of identities split in the model of `Fus`.** -/
theorem splitsIdRetracts_model (x y : (E.model.obj (1 : ℕ)).Obj) :
    SplitsIdRetracts ((E.model.obj (1 : ℕ)).homSpace x y) := by
  intro w φ hφ
  let τ := (E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)
  obtain ⟨W, Φ, Ψ, N, hΦ, hΨ, hN, hW, inc, prj, h₁, h₂⟩ :=
    E.exists_split_toTC hφ
  obtain ⟨k, hk⟩ := E.exists_isEquivalentObj_toTC W hΦ hΨ N hN hW
  obtain ⟨i⟩ := hoCat.nonempty_iso_of_isEquivalentObj hk
  obtain ⟨_, _⟩ := full_faithful_map_of_homSpaceMap
    (isCompleteNFoldSegal_homSpace (E.model_complete.2 (1 : ℕ)) x y)
    (isCompleteNFoldSegal_homSpace E.pres.complete _ _) (homSpaceMap τ x y)
    fun a b => E.isEquivalence_twoHomImage_tc (f := a) (f' := b)
  exact ⟨k, exists_split_preimage (hoCat.map (homSpaceMap τ x y)) (W := hoCat.mk k) i inc prj h₁ h₂⟩

/-- Classes of retracts of identities split between images in the part, and between objects
equivalent to such images. -/
theorem splitsIdRetracts_part {u u' : (E.part.obj (1 : ℕ)).Obj}
    {x y : (E.model.obj (1 : ℕ)).Obj}
    (hu : IsEquivalentObj (E.part.obj (1 : ℕ)) u (objMap (E.incl.app (1 : ℕ)) x))
    (hu' : IsEquivalentObj (E.part.obj (1 : ℕ)) u' (objMap (E.incl.app (1 : ℕ)) y)) :
    SplitsIdRetracts ((E.part.obj (1 : ℕ)).homSpace u u') := by
  have hX := E.part_complete.2 (1 : ℕ)
  have hm := isCompleteNFoldSegal_homSpace (E.model_complete.2 (1 : ℕ)) x y
  have hi := isCompleteNFoldSegal_homSpace hX (objMap (E.incl.app (1 : ℕ)) x)
    (objMap (E.incl.app (1 : ℕ)) y)
  obtain ⟨γ, g₀, g₁⟩ := Core.exists_pathUple_obj hX hu
  obtain ⟨δ, d₀, d₁⟩ := Core.exists_pathUple_obj hX hu'
  have w₀ := Core.isWeakEquivalence_homSpaceMapOfEq_ev hX 0 g₀ d₀
  have w₁ := Core.isWeakEquivalence_homSpaceMapOfEq_ev hX 1 g₁ d₁
  have hB := isCompleteNFoldSegal_homSpace (Core.isCompleteNFoldSegal_pathUple hX) γ δ
  have h₀ := isCompleteNFoldSegal_homSpace hX u u'
  have e₀ := equivalence_on_arrows_of_isWeakEquivalence hB h₀ _ w₀
  have e₁ := equivalence_on_arrows_of_isWeakEquivalence hB hi _ w₁
  refine SplitsIdRetracts.map h₀ _ e₀.1 e₀.2 (SplitsIdRetracts.comap hB hi _ e₁.1 e₁.2
    (SplitsIdRetracts.map hi (homSpaceMap (E.incl.app (1 : ℕ)) x y) (fun a b => ?_)
      (E.fullyFaithful x y).1 (E.splitsIdRetracts_model x y)))
  exact HoCatSanity.hoCat.map_isEquivalence_of_isNFoldSegal (hm.1.homSpace a b)
    (hi.1.homSpace _ _) _ ((E.fullyFaithful x y).2 a b)

/-- **Splitting on 1-morphisms from a unit to an image.** A class of a retract of an identity on
a 1-morphism from a unit to the image of a fusion category splits. -/
theorem exists_split_idRetractClass {u : (E.part.obj (1 : ℕ)).Obj} (hu : IsUnitObj E.part u)
    (m : (E.model.obj (1 : ℕ)).Obj)
    {w : ((E.part.obj (1 : ℕ)).homSpace u (objMap (E.incl.app (1 : ℕ)) m)).Obj}
    {φ : hoCat.mk w ⟶ hoCat.mk w} (hφ : IsIdRetractClass φ) :
    ∃ (W : ((E.part.obj (1 : ℕ)).homSpace u (objMap (E.incl.app (1 : ℕ)) m)).Obj)
      (inc : hoCat.mk W ⟶ hoCat.mk w) (prj : hoCat.mk w ⟶ hoCat.mk W),
      inc ≫ prj = 𝟙 _ ∧ prj ≫ inc = φ := by
  obtain ⟨-, e', he'⟩ := hu
  obtain ⟨e⟩ := nonempty_obj_zero E.model_complete
  refine E.splitsIdRetracts_part (x := objMap (E.model.map (SegalGamma.unitHom (1 : ℕ))) e)
    ?_ (IsEquivalentObj.refl _ _) hφ
  refine isEquivalentObj_trans_of_isCompleteNFoldSegal (E.part_complete.2 (1 : ℕ))
    (isEquivalentObj_symm he') ?_
  exact (congrArg (fun t => objMap t e) (E.incl.naturality (SegalGamma.unitHom (1 : ℕ)))).symm ▸
    isEquivalentObj_unit_image E.part_complete e' _

end FusEmbedding

end HigherFusion

end
