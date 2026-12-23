/-
Fully faithful multiplicative images among endomorphisms of the part, factored through regular
arrows.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.RegularArrowModel
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.ImageFactor
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.FusSplitting
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.ModelIdempotents
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.PartTransfer
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.SplitRetractClass
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.WhiskerReading
import Canon.Lemmas.FurtherNotions.EndAlgebra.Category

/-!
# Images among endomorphisms factor through regular arrows

In the fully dualizable part let `W` be an arrow from a unit to an image of the model of `Fus`. A
fully faithful functor to the endomorphisms of `W`, multiplicative on classes, from those of an
arrow exhibited by a fusion category, has the same classes as whiskering the endomorphisms of an
arrow of regular value.

* `HigherFusion.FusEmbedding.exists_label_transfer`: to endomorphisms at a label, factors back.
* `HigherFusion.FusEmbedding.exists_regularFactor_of_image`: the factorisation.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open BraidedDualizability.Reading FusionFieldTheory FusionFieldTheory.Dualizable
open scoped Bicategory
open CobordismProgram
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion

/-- The components of the images of an arrow along a composite, the first image moved. -/
theorem π₀_mk_homSpaceArrow_comp {n : ℕ} {X Y Z : NUpleSimplicialSpace.{0} (n + 3)}
    (hY : IsCompleteNFoldSegal Y)
    (hZ : IsCompleteNFoldSegal Z) (g : X ⟶ Y) (h : Y ⟶ Z) {a b : X.Obj}
    (k : (X.homSpace a b).Obj) {u p : Y.Obj} {r : (Y.homSpace u p).Obj}
    (hr : SSet.π₀.mk (objMap (homSpaceArrow Y u p) r) =
      SSet.π₀.mk (objMap (homSpaceArrow Y _ _) (objMap (homSpaceMap g a b) k))) :
    SSet.π₀.mk (objMap ((curryMap (g ≫ h)).app (op ⦋1⦌)) (objMap (homSpaceArrow X a b) k)) =
      SSet.π₀.mk (objMap (homSpaceArrow Z _ _) (objMap (homSpaceMap h u p) r)) :=
  (congrArg (SSet.mapπ₀ (((curryMap h).app (op ⦋1⦌)).app (op (zeroIndex (n + 2)))))
    ((π₀_mk_homSpaceArrow_map hY g k (Iso.refl _)).trans hr.symm)).trans
    (π₀_mk_homSpaceArrow_map hZ h r (Iso.refl _))

/-- An equivalence on 2-morphisms between images, read on arrows of arrows. -/
theorem isEquivalence_map_homSpaceMap_of_twoHomImage {X Y : NUpleSimplicialSpace.{0} 3}
    (g : X ⟶ Y) {a b : X.Obj} (k k' : (X.homSpace a b).Obj)
    (h : (hoCat.map (twoHomImage g k k')).IsEquivalence) :
    (hoCat.map (homSpaceMap (homSpaceMap g a b) k k')).IsEquivalence := by
  rwa [twoHomImage_eq, homSpaceMapOfEq_rfl] at h

/-- A whiskering factor of a fully faithful family with the image of another gives a functor
reading whiskering with the classes of the other. -/
theorem exists_readsWhiskering_of_factor {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)}
    (hX : IsCompleteNFoldSegal X) {x y z : X.Obj} {W : (X.homSpace x z).Obj}
    {r : (X.homSpace x y).Obj} {π : (X.homSpace y z).Obj} {R S S' : Type*} [Category R]
    [Category S] [Category S'] (T : hoCat ((X.homSpace x z).homSpace W W) ⥤ S') [T.IsEquivalence]
    (G : R ⥤ hoCat ((X.homSpace x z).homSpace W W)) (G' : S ⥤ S') [G'.Full] [G'.Faithful]
    (hG : ∀ t, ∃ s, Nonempty (G'.obj s ≅ T.obj (G.obj t)))
    (hG' : ∀ s, ∃ t, Nonempty (G'.obj s ≅ T.obj (G.obj t)))
    (h : HasWhiskerFactor hX (G' ⋙ T.inv) r π) :
    ∃ (φ : (arrowHom hX x y).obj (hoCat.mk r) ≫ (arrowHom hX y z).obj (hoCat.mk π) ≅
        (arrowHom hX x z).obj (hoCat.mk W))
      (H : hoCat ((X.homSpace x y).homSpace r r) ⥤ hoCat ((X.homSpace x z).homSpace W W)),
      H.Full ∧ H.Faithful ∧ ReadsWhiskering hX φ H ∧
        (∀ t, ∃ s, hoCat.homMk (H.obj s).as = hoCat.homMk (G.obj t).as) ∧
        (∀ s, ∃ t, hoCat.homMk (H.obj s).as = hoCat.homMk (G.obj t).as) := by
  obtain ⟨φ, Λ, _, hΛ⟩ := h
  let H := Λ.inv ⋙ G' ⋙ T.inv
  have hS := isCompleteNFoldSegal_homSpace hX x z
  have hH : ∀ {s t}, (G'.obj s ≅ T.obj (G.obj t)) →
      hoCat.homMk (H.obj (Λ.obj s)).as = hoCat.homMk (G.obj t).as := fun {s t} i =>
    homMk_eq_of_iso hS ((G' ⋙ T.inv).mapIso (Λ.asEquivalence.unitIso.app s).symm ≪≫
      T.inv.mapIso i ≪≫ (T.asEquivalence.unitIso.app (G.obj t)).symm)
  refine ⟨φ, H, inferInstance, inferInstance, fun w => ?_, fun t => ?_, fun w => ?_⟩
  · refine (hΛ (Λ.inv.obj w)).trans ?_
    exact congrArg (fun q => φ.inv ≫ (arrowHom hX x y).map q ▷ _ ≫ φ.hom)
      (homMk_eq_of_iso (isCompleteNFoldSegal_homSpace hX x y)
        (Λ.asEquivalence.counitIso.app w))
  · obtain ⟨s, ⟨i⟩⟩ := hG t
    exact ⟨Λ.obj s, hH i⟩
  · obtain ⟨t, ⟨i⟩⟩ := hG' (Λ.inv.obj w)
    exact ⟨t, (homMk_eq_of_iso hS (H.mapIso (Λ.asEquivalence.counitIso.app w))).symm.trans (hH i)⟩

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- A fusion category is the image of an object of the model. -/
theorem exists_model_obj {Φ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ) :
    ∃ y : (E.model.obj (1 : ℕ)).Obj, IsEquivalentObj (E.tc.obj (1 : ℕ))
      (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) y) (E.pres.obj Φ) := by
  obtain ⟨-, a, -, ha, -⟩ := exists_regularArrow_model E hΦ
  refine ⟨((E.model.obj (1 : ℕ)).map (HalfInterval.targetHom 2).op).app (op ⦋0⦌) a,
    (isEquivalentObj_iff_of_isCompleteNFoldSegal E.pres.complete _ _).2 ?_⟩
  refine (congrArg SSet.π₀.mk (hom_app_map_apply (HalfInterval.targetHom 2).op a)).trans ?_
  exact (congrArg (SSet.mapπ₀ ((E.tc.obj (1 : ℕ)).map (HalfInterval.targetHom 2).op)) ha).trans
    (π₀_mk_targetMap_labelPoint E.pres _)

/-- The functor from the model to the part is an equivalence on categories of arrows. -/
theorem isEquivalence_map_homSpaceMap_incl (a b : (E.model.obj (1 : ℕ)).Obj) :
    (hoCat.map (homSpaceMap (E.incl.app (1 : ℕ)) a b)).IsEquivalence :=
  have hP := isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ))
    (objMap (E.incl.app (1 : ℕ)) a) (objMap (E.incl.app (1 : ℕ)) b)
  have h := full_faithful_map_of_homSpaceMap
    (isCompleteNFoldSegal_homSpace (E.model_complete.2 (1 : ℕ)) a b) hP
    (homSpaceMap (E.incl.app (1 : ℕ)) a b) fun k k' =>
      isEquivalence_map_homSpaceMap_of_twoHomImage _ k k' E.isEquivalence_twoHomImage_incl
  { full := h.1
    faithful := h.2
    essSurj := ⟨fun q => by
      obtain ⟨l, rfl⟩ := hoCat.mk_bijective.2 q
      obtain ⟨k, hk⟩ := (E.fullyFaithful a b).1 l
      exact ⟨hoCat.mk k, hoCat.nonempty_iso_of_isEquivalentObj hk⟩⟩ }

/-- The functor from the model to finite tensor categories is fully faithful on categories of
arrows. -/
theorem full_faithful_map_homSpaceMap_tc (a b : (E.model.obj (1 : ℕ)).Obj) :
    (hoCat.map (homSpaceMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) a b)).Full ∧
      (hoCat.map (homSpaceMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) a b)).Faithful :=
  full_faithful_map_of_homSpaceMap (isCompleteNFoldSegal_homSpace (E.model_complete.2 (1 : ℕ)) a b)
    (isCompleteNFoldSegal_homSpace E.pres.complete _ _)
    (homSpaceMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) a b)
    fun k k' => isEquivalence_map_homSpaceMap_of_twoHomImage _ k k' E.isEquivalence_twoHomImage_tc

set_option maxHeartbeats 800000 in
-- The components of arrows unfold at literal dimensions.
/-- The image of an arrow of the model is the value of its label. -/
theorem isArrowValue_of_π₀_mk_eq {Φ Ψ : FinTensorCat.{0, 0, 1} ℂ} {M : FinBimodCat ℂ Φ Ψ}
    {v y : (E.model.obj (1 : ℕ)).Obj} (r₀ : ((E.model.obj (1 : ℕ)).homSpace v y).Obj)
    {l : ((E.tc.obj (1 : ℕ)).homSpace (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) v)
      (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) y)).Obj}
    (i : hoCat.mk (objMap (homSpaceMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) v y) r₀) ≅
      hoCat.mk l)
    (hl : SSet.π₀.mk (objMap (homSpaceArrow _ _ _) l) = SSet.π₀.mk (labelPoint E.pres M))
    {u p : (E.part.obj (1 : ℕ)).Obj} {r : ((E.part.obj (1 : ℕ)).homSpace u p).Obj}
    (hr : SSet.π₀.mk (objMap (homSpaceArrow _ u p) r) = SSet.π₀.mk (objMap (homSpaceArrow _ _ _)
      (objMap (homSpaceMap (E.incl.app (1 : ℕ)) v y) r₀))) :
    E.IsArrowValue M (objMap (homSpaceArrow _ _ _)
      (objMap (homSpaceMap (E.partι.app (1 : ℕ)) u p) r)) :=
  ⟨objMap (homSpaceArrow _ v y) r₀,
    isEquivalentObj_arrows_of_π₀_mk_eq E.pres.monoidal
      ((π₀_mk_homSpaceArrow_map (n := 0) E.pres.complete _ r₀ i).trans hl),
    isEquivalentObj_arrows_of_π₀_mk_eq E.isPart.1
      (π₀_mk_homSpaceArrow_comp (n := 0) (E.part_complete.2 (1 : ℕ)) (E.isPart.1.2 (1 : ℕ))
        (E.incl.app (1 : ℕ)) (E.partι.app (1 : ℕ)) r₀ hr)⟩

set_option maxHeartbeats 1600000 in
-- The terms unfold to the homotopy categories of the part at literal dimensions.
/-- **To arrows of `Fus`.** The endomorphisms of an arrow between images in the part are those
of an arrow of `Fus`, factors moving back. -/
theorem exists_model_transfer {v m : (E.model.obj (1 : ℕ)).Obj}
    (W : ((E.part.obj (1 : ℕ)).homSpace (objMap (E.incl.app (1 : ℕ)) v)
      (objMap (E.incl.app (1 : ℕ)) m)).Obj) :
    ∃ (W' : ((E.tc.obj (1 : ℕ)).homSpace (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) v)
        (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) m)).Obj)
      (T : hoCat (((E.part.obj (1 : ℕ)).homSpace (objMap (E.incl.app (1 : ℕ)) v)
          (objMap (E.incl.app (1 : ℕ)) m)).homSpace W W) ⥤
        hoCat (((E.tc.obj (1 : ℕ)).homSpace (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) v)
          (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) m)).homSpace W' W')),
      objMap (homSpaceArrow _ _ _) W' ∈ fusArrows E.pres ∧ T.IsEquivalence ∧
        KeepsClasses (n := 0) T ∧
        ∀ {S : Type 1} [Category.{0} S] {y : (E.model.obj (1 : ℕ)).Obj}
          (r' : ((E.tc.obj (1 : ℕ)).homSpace (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) v)
            (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) y)).Obj)
          (π' : ((E.tc.obj (1 : ℕ)).homSpace (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) y)
            (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) m)).Obj),
          objMap (homSpaceArrow _ _ _) r' ∈ fusArrows E.pres →
          objMap (homSpaceArrow _ _ _) π' ∈ fusArrows E.pres →
          ∃ (r₀ : ((E.model.obj (1 : ℕ)).homSpace v y).Obj)
            (π : ((E.part.obj (1 : ℕ)).homSpace (objMap (E.incl.app (1 : ℕ)) y)
              (objMap (E.incl.app (1 : ℕ)) m)).Obj),
            Nonempty (hoCat.mk (objMap
              (homSpaceMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) v y) r₀) ≅ hoCat.mk r') ∧
              ∀ (G : S ⥤ hoCat (((E.part.obj (1 : ℕ)).homSpace (objMap (E.incl.app (1 : ℕ)) v)
                  (objMap (E.incl.app (1 : ℕ)) m)).homSpace W W))
                (G' : S ⥤ hoCat (((E.tc.obj (1 : ℕ)).homSpace
                  (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) v)
                  (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) m)).homSpace W' W')),
                (∀ s, Nonempty (T.obj (G.obj s) ≅ G'.obj s)) →
                  HasWhiskerFactor (n := 0) E.pres.complete G' r' π' →
                    HasWhiskerFactor (n := 0) (E.part_complete.2 (1 : ℕ)) G
                      (objMap (homSpaceMap (E.incl.app (1 : ℕ)) v y) r₀) π :=
  exists_fullSub_transfer.{1, 0} (n := 0) (E.model_complete.2 (1 : ℕ))
    (E.part_complete.2 (1 : ℕ)) E.pres.complete (E.incl.app (1 : ℕ))
    ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ))
    (fun a b l => objMap (homSpaceArrow (E.tc.obj (1 : ℕ)) a b) l ∈ fusArrows E.pres)
    E.isEquivalence_map_homSpaceMap_incl E.full_faithful_map_homSpaceMap_tc
    (fun _ _ k => isEquivalence_map_homSpaceMap_of_twoHomImage (E.incl.app (1 : ℕ)) k k
      E.isEquivalence_twoHomImage_incl)
    (fun _ _ k => isEquivalence_map_homSpaceMap_of_twoHomImage
      ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) k k E.isEquivalence_twoHomImage_tc)
    (fun _ _ k => E.homSpaceArrow_toTC_mem k) (fun _ _ l hl => E.exists_model_of_mem_fusArrows l hl)
    W

set_option maxHeartbeats 1600000 in
-- The terms unfold to the homotopy categories of the part at literal dimensions.
/-- **To endomorphisms at a label.** -/
theorem exists_label_transfer {u : (E.part.obj (1 : ℕ)).Obj} (hu : IsUnitObj E.part u)
    (m : (E.model.obj (1 : ℕ)).Obj)
    (W : ((E.part.obj (1 : ℕ)).homSpace u (objMap (E.incl.app (1 : ℕ)) m)).Obj) :
    ∃ (Ξ : FinTensorCat.{0, 0, 1} ℂ) (N : FinBimodCat ℂ (FinTensorCat.vect ℂ) Ξ)
      (T : hoCat (((E.part.obj (1 : ℕ)).homSpace u (objMap (E.incl.app (1 : ℕ)) m)).homSpace W W) ⥤
        hoCat (twoHom (E.tc.obj (1 : ℕ)) (E.pres.one N) (E.pres.one N))),
      IsSemisimple Ξ.carrier ∧ IsSemisimple N.carrier ∧ T.IsEquivalence ∧
        KeepsClasses (n := 0) T ∧
        ∀ {Ψ : FinTensorCat.{0, 0, 1} ℂ} (M : FinBimodCat ℂ Ψ Ξ), IsFusionCat Ψ →
          IsSemisimple M.carrier →
          ∀ {S : Type 1} [Category.{0} S]
            (G' : S ⥤ hoCat (twoHom (E.tc.obj (1 : ℕ)) (E.pres.one N) (E.pres.one N))),
            HasWhiskerFactor (n := 0) E.pres.complete G' (E.pres.one (vectRegular Ψ))
              (E.pres.one M) →
            ∃ (p : (E.part.obj (1 : ℕ)).Obj) (r : ((E.part.obj (1 : ℕ)).homSpace u p).Obj)
              (π : ((E.part.obj (1 : ℕ)).homSpace p (objMap (E.incl.app (1 : ℕ)) m)).Obj),
              E.IsArrowValue (regularFromVect Ψ) (objMap (homSpaceArrow _ _ _)
                (objMap (homSpaceMap (E.partι.app (1 : ℕ)) u p) r)) ∧
                ∀ G₀ : S ⥤ hoCat (((E.part.obj (1 : ℕ)).homSpace u
                    (objMap (E.incl.app (1 : ℕ)) m)).homSpace W W),
                  (∀ s, Nonempty (T.obj (G₀.obj s) ≅ G'.obj s)) →
                    HasWhiskerFactor (n := 0) (E.part_complete.2 (1 : ℕ)) G₀ r π := by
  let P := E.pres
  let τ := (E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)
  let ι := E.incl.app (1 : ℕ)
  have hX := E.part_complete.2 (1 : ℕ)
  obtain ⟨-, e', he'⟩ := hu
  obtain ⟨e⟩ := nonempty_obj_zero E.model_complete
  let v := objMap (E.model.map (SegalGamma.unitHom (1 : ℕ))) e
  have hv : IsEquivalentObj (E.part.obj (1 : ℕ)) u (objMap ι v) := by
    refine isEquivalentObj_trans_of_isCompleteNFoldSegal hX (isEquivalentObj_symm he') ?_
    exact (congrArg (fun t => objMap t e) (E.incl.naturality (SegalGamma.unitHom (1 : ℕ)))).symm ▸
      isEquivalentObj_unit_image E.part_complete e' _
  obtain ⟨-, e₁, he₁⟩ := P.obj_vect
  have hτv : IsEquivalentObj (E.tc.obj (1 : ℕ)) (objMap τ v) (P.obj (FinTensorCat.vect ℂ)) :=
    isEquivalentObj_trans_of_isCompleteNFoldSegal P.complete
      (congrArg (fun t => objMap t e) ((E.toFus ≫ fusGamma.ι E.pres).naturality
        (SegalGamma.unitHom (1 : ℕ))) ▸ isEquivalentObj_unit_image P.monoidal _ e₁) he₁
  obtain ⟨Ξ, hΞ, hm⟩ := E.exists_isFusionCat_toTC m
  obtain ⟨W₁, T₁, -, hT₁, hk₁, hb₁⟩ :=
    exists_path_transfer.{1, 0} (n := 0) hX hv (IsEquivalentObj.refl _ (objMap ι m)) W
  obtain ⟨W₂, T₂, hQ₂, hT₂, hk₂, hb₂⟩ := E.exists_model_transfer W₁
  obtain ⟨W₃, T₃, he₃, hT₃, hk₃, hb₃⟩ :=
    exists_path_transfer.{1, 0} (n := 0) P.complete hτv (isEquivalentObj_symm hm) W₂
  obtain ⟨N, hN⟩ := P.one_essSurj W₃
  have hN' := HigherCat.Bridge.π₀_mk_app_eq ((homSpaceArrow _ _ _).app (op (zeroIndex 2)))
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_oneHom P _ _) _ _).1 hN).symm
  have hNs : IsSemisimple N.carrier := isSemisimple_of_labelPoint_mem P isFusionCat_vectCat hΞ N
    (mem_fusArrows_of_π₀_mk_eq P hQ₂ (he₃.symm.trans hN'))
  obtain ⟨j⟩ := hoCat.nonempty_iso_of_isEquivalentObj hN
  obtain ⟨T₄, hT₄, hk₄, hb₄⟩ := exists_iso_transfer.{1, 0} (n := 0) P.complete j.symm
  refine ⟨Ξ, N, ((T₁ ⋙ T₂) ⋙ T₃) ⋙ T₄, hΞ.1.toIsSemisimple, hNs, inferInstance,
    ((hk₁.comp hk₂).comp hk₃).comp hk₄, fun {Ψ} M hΨ hM {S} _ G' hG => ?_⟩
  obtain ⟨y, hy⟩ := E.exists_model_obj hΨ
  obtain ⟨r₂, π₂, hr₂, hπ₂, hf₂⟩ := hb₃ (S := S) hy (P.one (vectRegular Ψ)) (P.one M)
  have hreg : IsSemisimple (regularFromVect Ψ).carrier := by
    have := hΨ.1.toIsSemisimple
    exact (isSemisimple_regular Ψ).1
  obtain ⟨r₀, π₁, ⟨i⟩, hf₁⟩ := hb₂ (S := S) r₂ π₂
    (mem_fusArrows_of_π₀_mk_eq P
      (⟨_, _, regularFromVect Ψ, isFusionCat_vectCat, hΨ, hreg, IsEquivalentObj.refl _ _⟩ :
        labelPoint P (regularFromVect Ψ) ∈ fusArrows P) hr₂.symm)
    (mem_fusArrows_of_π₀_mk_eq P
      (⟨Ψ, Ξ, M, hΨ, hΞ, hM, IsEquivalentObj.refl _ _⟩ : labelPoint P M ∈ fusArrows P) hπ₂.symm)
  obtain ⟨r, π, hr, -, hf⟩ := hb₁ (S := S) (IsEquivalentObj.refl _ (objMap ι y))
    (objMap (homSpaceMap ι v y) r₀) π₁
  exact ⟨_, r, π, E.isArrowValue_of_π₀_mk_eq r₀ i hr₂ hr, fun G₀ h₀ =>
    hf G₀ (G₀ ⋙ T₁) (fun _ => ⟨Iso.refl _⟩) (hf₁ _ ((G₀ ⋙ T₁) ⋙ T₂) (fun _ => ⟨Iso.refl _⟩)
      (hf₂ _ (((G₀ ⋙ T₁) ⋙ T₂) ⋙ T₃) (fun _ => ⟨Iso.refl _⟩) (hb₄ h₀ hG)))⟩

set_option maxHeartbeats 1600000 in
-- The terms unfold to the homotopy categories of the part at literal dimensions.
/-- **Images among endomorphisms factor through regular arrows.** -/
theorem exists_regularFactor_of_image {u x : (E.part.obj (1 : ℕ)).Obj} (hu : IsUnitObj E.part u)
    (m : (E.model.obj (1 : ℕ)).Obj) {f : ((E.part.obj (1 : ℕ)).homSpace u x).Obj}
    {Φ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ) (hf : E.IsEndCategory Φ.carrier f)
    {W : ((E.part.obj (1 : ℕ)).homSpace u (objMap (E.incl.app (1 : ℕ)) m)).Obj}
    (G : hoCat (((E.part.obj (1 : ℕ)).homSpace u x).homSpace f f) ⥤
      hoCat (((E.part.obj (1 : ℕ)).homSpace u (objMap (E.incl.app (1 : ℕ)) m)).homSpace W W))
    [G.Full] [G.Faithful]
    (hmul : ∀ t t', hoCat.homMk (G.obj ((compFunctor
        (isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) u x) f f f).obj (t, t'))).as =
      hoCat.homMk (G.obj t).as ≫ hoCat.homMk (G.obj t').as)
    (hone : hoCat.homMk (G.obj (hoCat.mk (((E.part.obj (1 : ℕ)).homSpace u x).idHom f))).as = 𝟙 _) :
    ∃ (Ψ : FinTensorCat.{0, 0, 1} ℂ) (p : (E.part.obj (1 : ℕ)).Obj)
      (r : ((E.part.obj (1 : ℕ)).homSpace u p).Obj)
      (π : ((E.part.obj (1 : ℕ)).homSpace p (objMap (E.incl.app (1 : ℕ)) m)).Obj)
      (φ : (arrowHom (n := 0) (E.part_complete.2 (1 : ℕ)) u p).obj (hoCat.mk r) ≫
          (arrowHom (n := 0) (E.part_complete.2 (1 : ℕ)) p _).obj (hoCat.mk π) ≅
        (arrowHom (n := 0) (E.part_complete.2 (1 : ℕ)) u _).obj (hoCat.mk W))
      (H : hoCat (((E.part.obj (1 : ℕ)).homSpace u p).homSpace r r) ⥤
        hoCat (((E.part.obj (1 : ℕ)).homSpace u (objMap (E.incl.app (1 : ℕ)) m)).homSpace W W)),
      IsFusionCat Ψ ∧ E.IsArrowValue (regularFromVect Ψ) (objMap (homSpaceArrow _ _ _)
          (objMap (homSpaceMap (E.partι.app (1 : ℕ)) u p) r)) ∧
        H.Full ∧ H.Faithful ∧ ReadsWhiskering (n := 0) (E.part_complete.2 (1 : ℕ)) φ H ∧
        (∀ t, ∃ y, hoCat.homMk (H.obj y).as = hoCat.homMk (G.obj t).as) ∧
        (∀ y, ∃ t, hoCat.homMk (H.obj y).as = hoCat.homMk (G.obj t).as) := by
  obtain ⟨EC, -⟩ := (FurtherNotions.EndAlgebra.isEndCategory_iff E).1 hf
  obtain ⟨Ξ, N, T, _, _, _, hT, hback⟩ := E.exists_label_transfer hu m W
  obtain ⟨Ψ, M, G', hΨ, hM, _, _, himg, himg', hfac⟩ := exists_regularWhiskerFactor E.pres
    (E.part_complete.2 (1 : ℕ)) hΦ EC (G ⋙ T) (fun t t' => (hT.1 _ _ _ (hmul t t').symm).symm)
    (hT.2 _ hone)
  obtain ⟨p, r, π, hr, hG₀⟩ := hback M hΨ hM G' hfac
  obtain ⟨φ, H, h⟩ := exists_readsWhiskering_of_factor (n := 0) (E.part_complete.2 (1 : ℕ)) T G
    G' himg himg' (hG₀ (G' ⋙ T.inv) fun s => ⟨T.asEquivalence.counitIso.app (G'.obj s)⟩)
  exact ⟨Ψ, p, r, π, φ, H, hΨ, hr, h⟩

end FusEmbedding

end HigherFusion

end
