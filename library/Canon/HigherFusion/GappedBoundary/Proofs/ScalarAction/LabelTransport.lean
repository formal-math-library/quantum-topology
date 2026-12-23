/-
Endomorphisms of arrows of the part at labels, monoidally and linearly.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.FactorTransport
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.LabelScalars
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.PresentationLinear
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.RegularImageFactor

/-!
# Endomorphisms of arrows of the part at labels

The endomorphisms of an arrow of the fully dualizable part from a unit to an image of the model of
`Fus` are, monoidally and linearly for the scalars of `Fus`, those of a semisimple bimodule
category out of vector spaces as a label, whiskering factors through regular modules moving back
to factors through arrows of regular value.

* `HigherFusion.FusEmbedding.exists_label_transport`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open BraidedDualizability.Reading FusionFieldTheory FusionFieldTheory.Dualizable
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion

/-- Isomorphic arrows lie in one component of all arrows. -/
theorem π₀_mk_homSpaceArrow_of_iso {X : NUpleSimplicialSpace.{0} 3} (hX : IsCompleteNFoldSegal X)
    {a b : X.Obj} {f g : (X.homSpace a b).Obj} (i : hoCat.mk f ≅ hoCat.mk g) :
    SSet.π₀.mk (objMap (homSpaceArrow X a b) f) = SSet.π₀.mk (objMap (homSpaceArrow X a b) g) :=
  HigherCat.Bridge.π₀_mk_app_eq ((homSpaceArrow X a b).app (op (zeroIndex 2)))
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hX a b) _ _).1
      (isEquivalentObj_of_hoCat_iso (isCompleteNFoldSegal_homSpace hX a b) i))

/-- A map on endomorphisms of arrows lifts monoidally. -/
theorem liftsMonoidally_map_homSpaceMap {X X' : NUpleSimplicialSpace.{0} 3} (g : X ⟶ X')
    {x z : X.Obj}
    (h : IsCompleteNFoldSegal (X.homSpace x z))
    (h' : IsCompleteNFoldSegal (X'.homSpace (objMap g x) (objMap g z)))
    (W : (X.homSpace x z).Obj) :
    LiftsMonoidally h h' (hoCat.map (homSpaceMap (homSpaceMap g x z) W W)) := by
  rw [← homSpaceMapOfEq_rfl (homSpaceMap g x z) W W]
  exact liftsMonoidally_map h h' (homSpaceMap g x z) rfl

/-- Along a span a factor at the second end gives one at the first. -/
theorem HasWhiskerFactor.of_span {n : ℕ} {Y X₁ X₂ : NUpleSimplicialSpace.{0} (n + 3)}
    (hY : IsCompleteNFoldSegal Y) (hX₁ : IsCompleteNFoldSegal X₁) (hX₂ : IsCompleteNFoldSegal X₂)
    (g : Y ⟶ X₁) (h : Y ⟶ X₂) {x y z : Y.Obj} [(hoCat.map (homSpaceMap h x z)).Full]
    [(hoCat.map (homSpaceMap h x z)).Faithful] {W : (Y.homSpace x z).Obj}
    [(endImage g W).IsEquivalence] {r : (Y.homSpace x y).Obj} {π : (Y.homSpace y z).Obj}
    [(endImage g r).IsEquivalence] [(endImage h r).IsEquivalence]
    {r' : (X₂.homSpace (objMap h x) (objMap h y)).Obj}
    (i : hoCat.mk (objMap (homSpaceMap h x y) r) ≅ hoCat.mk r')
    {π' : (X₂.homSpace (objMap h y) (objMap h z)).Obj}
    (k : hoCat.mk (objMap (homSpaceMap h y z) π) ≅ hoCat.mk π') {S : Type} [Category.{0} S]
    {G : S ⥤ hoCat ((X₁.homSpace (objMap g x) (objMap g z)).homSpace (objMap (homSpaceMap g x z) W)
      (objMap (homSpaceMap g x z) W))}
    (hG : HasWhiskerFactor hX₂ (G ⋙ (endImage g W).inv ⋙ endImage h W) r' π') :
    HasWhiskerFactor hX₁ G (objMap (homSpaceMap g x y) r) (objMap (homSpaceMap g y z) π) := by
  refine ((HasWhiskerFactor.of_map (hX := hY) hX₂ h (G := G ⋙ (endImage g W).inv)
    (hG.congr i.symm k.symm (Iso.refl _) fun s => by simp)).map hX₁ g).precomp (𝟭 S) fun s => ?_
  exact homMk_eq_of_iso (isCompleteNFoldSegal_homSpace hX₁ _ _)
    ((endImage g W).asEquivalence.counitIso.app (G.obj s)).symm

/-- Along a span, in dimension three. -/
theorem HasWhiskerFactor.of_span_three {Y X₁ X₂ : NUpleSimplicialSpace.{0} 3}
    (hY : IsCompleteNFoldSegal Y) (hX₁ : IsCompleteNFoldSegal X₁) (hX₂ : IsCompleteNFoldSegal X₂)
    (g : Y ⟶ X₁) (h : Y ⟶ X₂) {x y z : Y.Obj} [(hoCat.map (homSpaceMap h x z)).Full]
    [(hoCat.map (homSpaceMap h x z)).Faithful] {W : (Y.homSpace x z).Obj}
    [(hoCat.map (homSpaceMap (homSpaceMap g x z) W W)).IsEquivalence] {r : (Y.homSpace x y).Obj}
    {π : (Y.homSpace y z).Obj} [(hoCat.map (homSpaceMap (homSpaceMap g x y) r r)).IsEquivalence]
    [(hoCat.map (homSpaceMap (homSpaceMap h x y) r r)).IsEquivalence]
    {r' : (X₂.homSpace (objMap h x) (objMap h y)).Obj}
    (i : hoCat.mk (objMap (homSpaceMap h x y) r) ≅ hoCat.mk r')
    {π' : (X₂.homSpace (objMap h y) (objMap h z)).Obj}
    (k : hoCat.mk (objMap (homSpaceMap h y z) π) ≅ hoCat.mk π') {S : Type} [Category.{0} S]
    {G : S ⥤ hoCat ((X₁.homSpace (objMap g x) (objMap g z)).homSpace (objMap (homSpaceMap g x z) W)
      (objMap (homSpaceMap g x z) W))}
    (hG : HasWhiskerFactor (n := 0) hX₂ (G ⋙ (hoCat.map (homSpaceMap (homSpaceMap g x z) W W)).inv ⋙
      hoCat.map (homSpaceMap (homSpaceMap h x z) W W)) r' π') :
    HasWhiskerFactor (n := 0) hX₁ G (objMap (homSpaceMap g x y) r)
      (objMap (homSpaceMap g y z) π) := by
  with_reducible
    exact @HasWhiskerFactor.of_span 0 Y X₁ X₂ hY hX₁ hX₂ g h x y z ‹_› ‹_› W ‹_› r π ‹_› ‹_›
      r' i π' k S _ G hG

/-- A family pointwise isomorphic to one that factors does so too. -/
theorem HasWhiskerFactor.precomp_of_iso {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)}
    {hX : IsCompleteNFoldSegal X} {x y z : X.Obj} {W : (X.homSpace x z).Obj}
    {r : (X.homSpace x y).Obj} {π : (X.homSpace y z).Obj} {S : Type} [Category.{0} S]
    {G : S ⥤ hoCat ((X.homSpace x z).homSpace W W)} (h : HasWhiskerFactor hX G r π)
    {A A₁ A₂ : Type} [Category.{0} A] [Category.{0} A₁] [Category.{0} A₂] {G₀ : S ⥤ A}
    {F₁ : A ⥤ A₁} {F₂ : A₁ ⥤ A₂} {F₃ : A₂ ⥤ hoCat ((X.homSpace x z).homSpace W W)}
    (i : ∀ t, Nonempty ((F₁ ⋙ F₂ ⋙ F₃).obj (G₀.obj t) ≅ G.obj t)) :
    HasWhiskerFactor hX (((G₀ ⋙ F₁) ⋙ F₂) ⋙ F₃) r π :=
  h.precomp (𝟭 S) fun t => homMk_eq_of_iso (isCompleteNFoldSegal_homSpace hX x z) (i t).some

/-- The map on endomorphisms of an image, in its two forms. -/
theorem map_twoHomImage_eq {X Y : NUpleSimplicialSpace.{0} 3} (g : X ⟶ Y) {a b : X.Obj}
    (k : (X.homSpace a b).Obj) :
    hoCat.map (twoHomImage g k k) = hoCat.map (homSpaceMap (homSpaceMap g a b) k k) :=
  congrArg hoCat.map ((twoHomImage_eq g k k).trans (homSpaceMapOfEq_rfl _ _ _))

/-- A functor that carries multiples to multiples, followed by a linear one, is linear. -/
theorem isLinearFor_comp {A A' B : Type*} [Category A] [Category A'] [Category B] [Preadditive B]
    [Linear ℂ B] {R : ℂ → ∀ {g h : A}, (g ⟶ h) → (g ⟶ h) → Prop}
    {R' : ℂ → ∀ {g h : A'}, (g ⟶ h) → (g ⟶ h) → Prop} (F : A ⥤ A')
    (hF : ∀ z {g h : A} (η θ : g ⟶ h), R z η θ → R' z (F.map η) (F.map θ)) {L : A' ⥤ B}
    (hL : IsLinearFor R' L) : IsLinearFor R (F ⋙ L) :=
  fun z _ _ η θ h => hL z _ _ (hF z η θ h)

/-- At a semisimple label products with scalars are multiples. -/
theorem isLinearFor_threeFunctor_inv {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (P : TCPresentation ℂ A) {Ξ : FinTensorCat.{0, 0, 1} ℂ} [IsSemisimple Ξ.carrier]
    (N : FinBimodCat ℂ (FinTensorCat.vect ℂ) Ξ) [IsSemisimple N.carrier] :
    haveI := isEquivalence_threeFunctor P N N
    IsLinearFor (fun z {_ _} η θ => IsMultipleBy (fun {_} φ =>
      IsUnitMultiple φ (vectScalar P 1) (vectScalar P z)) η θ) (threeFunctor P N N).inv := by
  obtain ⟨-, -, _⟩ := isSemisimple_endomorphisms N
  rintro z g h η θ ⟨a, φ, hφ, H⟩
  obtain ⟨θ₀, hθ₀⟩ := exists_multiple_id P hφ N
  exact inv_map_eq_smul_of_id P (eq_smul_id_of_vect P hφ _ hθ₀ ▸ hθ₀) H

end HigherFusion

namespace HigherFusion.FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

set_option maxHeartbeats 1600000 in
-- The terms unfold to the homotopy categories of the part at literal dimensions.
/-- From an image in the part to the image among finite tensor categories: monoidally, linearly,
with factors moving back. -/
theorem exists_model_transport {v m : (E.model.obj (1 : ℕ)).Obj}
    (W₀ : ((E.model.obj (1 : ℕ)).homSpace v m).Obj) :
    ∃ T : hoCat (((E.part.obj (1 : ℕ)).homSpace (objMap (E.incl.app (1 : ℕ)) v)
          (objMap (E.incl.app (1 : ℕ)) m)).homSpace
            (objMap (homSpaceMap (E.incl.app (1 : ℕ)) v m) W₀)
            (objMap (homSpaceMap (E.incl.app (1 : ℕ)) v m) W₀)) ⥤
        hoCat (((E.tc.obj (1 : ℕ)).homSpace (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) v)
          (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) m)).homSpace
            (objMap (homSpaceMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) v m) W₀)
            (objMap (homSpaceMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) v m) W₀)),
      T.IsEquivalence ∧
        LiftsMonoidally (isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) _ _)
          (isCompleteNFoldSegal_homSpace E.pres.complete _ _) T ∧
        (∀ {B : Type 1} [Category.{1} B] [Preadditive B] [Linear ℂ B] (L : _ ⥤ B),
          IsLinearFor (fun z {_ _} η θ => IsMultipleBy (fun {_} φ =>
            IsUnitMultiple φ (vectScalar E.pres 1) (vectScalar E.pres z)) η θ) L →
          E.PreservesScalarMultiples (T ⋙ L)) ∧
        ∀ {y : (E.model.obj (1 : ℕ)).Obj}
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
              ∀ {S : Type} [Category.{0} S] (G : S ⥤ hoCat (((E.part.obj (1 : ℕ)).homSpace
                  (objMap (E.incl.app (1 : ℕ)) v) (objMap (E.incl.app (1 : ℕ)) m)).homSpace
                    (objMap (homSpaceMap (E.incl.app (1 : ℕ)) v m) W₀)
                    (objMap (homSpaceMap (E.incl.app (1 : ℕ)) v m) W₀))),
                HasWhiskerFactor (n := 0) E.pres.complete (G ⋙ T) r' π' →
                  HasWhiskerFactor (n := 0) (E.part_complete.2 (1 : ℕ)) G
                    (objMap (homSpaceMap (E.incl.app (1 : ℕ)) v y) r₀) π := by
  let ι := E.incl.app (1 : ℕ)
  let τ := (E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)
  let I := hoCat.map (homSpaceMap (homSpaceMap ι v m) W₀ W₀)
  let J := hoCat.map (homSpaceMap (homSpaceMap τ v m) W₀ W₀)
  have : I.IsEquivalence :=
    isEquivalence_map_homSpaceMap_of_twoHomImage _ W₀ W₀ E.isEquivalence_twoHomImage_incl
  have : J.IsEquivalence :=
    isEquivalence_map_homSpaceMap_of_twoHomImage _ W₀ W₀ E.isEquivalence_twoHomImage_tc
  have hM := isCompleteNFoldSegal_homSpace (E.model_complete.2 (1 : ℕ)) v m
  refine ⟨I.inv ⋙ J, inferInstance,
    ((liftsMonoidally_map_homSpaceMap ι hM _ W₀).inv).comp
      (liftsMonoidally_map_homSpaceMap τ hM _ W₀),
    fun {B} _ _ _ L hL => E.preservesScalarMultiples_of_model_image (f := W₀) (f' := W₀) _ L hL
      (eqToIso (congrArg (· ⋙ (I.inv ⋙ J) ⋙ L) (map_twoHomImage_eq ι W₀)) ≪≫
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
          ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight I.asEquivalence.unitIso.symm _
            ≪≫ Functor.leftUnitor _) L ≪≫
        eqToIso (congrArg (· ⋙ L) (map_twoHomImage_eq τ W₀).symm)),
    fun {y} r' π' hr hπ => ?_⟩
  obtain ⟨r₀, ⟨i⟩⟩ := E.exists_model_of_mem_fusArrows r' hr
  obtain ⟨π₀, ⟨k⟩⟩ := E.exists_model_of_mem_fusArrows π' hπ
  obtain ⟨_, _⟩ := E.full_faithful_map_homSpaceMap_tc v m
  have := isEquivalence_map_homSpaceMap_of_twoHomImage ι r₀ r₀ E.isEquivalence_twoHomImage_incl
  have := isEquivalence_map_homSpaceMap_of_twoHomImage τ r₀ r₀ E.isEquivalence_twoHomImage_tc
  exact ⟨r₀, objMap (homSpaceMap ι y m) π₀, ⟨i⟩, fun {S} _ G h =>
    HasWhiskerFactor.of_span_three (E.model_complete.2 (1 : ℕ)) (E.part_complete.2 (1 : ℕ))
      E.pres.complete ι τ i k h⟩

/-- An arrow from a unit to an image lies in the component of the image of an arrow of the model
out of the image of vector spaces. -/
theorem exists_model_arrow {u s : (E.part.obj (1 : ℕ)).Obj} (hu : IsUnitObj E.part u)
    {m : (E.model.obj (1 : ℕ)).Obj}
    (hm : IsEquivalentObj (E.part.obj (1 : ℕ)) s (objMap (E.incl.app (1 : ℕ)) m))
    (W : ((E.part.obj (1 : ℕ)).homSpace u s).Obj) :
    ∃ (v : (E.model.obj (1 : ℕ)).Obj) (W₀ : ((E.model.obj (1 : ℕ)).homSpace v m).Obj),
      IsEquivalentObj (E.tc.obj (1 : ℕ)) (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) v)
          (E.pres.obj (FinTensorCat.vect ℂ)) ∧
        SSet.π₀.mk (objMap (homSpaceArrow _ u s) W) = SSet.π₀.mk (objMap (homSpaceArrow _ _ _)
          (objMap (homSpaceMap (E.incl.app (1 : ℕ)) v m) W₀)) := by
  let ι := E.incl.app (1 : ℕ)
  have hX := E.part_complete.2 (1 : ℕ)
  obtain ⟨-, e', he'⟩ := hu
  obtain ⟨e⟩ := nonempty_obj_zero E.model_complete
  let v := objMap (E.model.map (SegalGamma.unitHom (1 : ℕ))) e
  have hv : IsEquivalentObj (E.part.obj (1 : ℕ)) u (objMap ι v) := by
    refine isEquivalentObj_trans_of_isCompleteNFoldSegal hX (isEquivalentObj_symm he') ?_
    exact (congrArg (fun t => objMap t e) (E.incl.naturality (SegalGamma.unitHom (1 : ℕ)))).symm ▸
      isEquivalentObj_unit_image E.part_complete e' _
  obtain ⟨-, e₁, he₁⟩ := E.pres.obj_vect
  obtain ⟨W', -, hW', -⟩ := exists_path_transfer.{0, 0} (n := 0) hX hv hm W
  have := E.isEquivalence_map_homSpaceMap_incl v m
  obtain ⟨W₀, ⟨i₀⟩⟩ := exists_objMap_iso (homSpaceMap ι v m) W'
  exact ⟨v, W₀, isEquivalentObj_trans_of_isCompleteNFoldSegal E.pres.complete
    (congrArg (fun t => objMap t e) ((E.toFus ≫ fusGamma.ι E.pres).naturality
      (SegalGamma.unitHom (1 : ℕ))) ▸ isEquivalentObj_unit_image E.pres.monoidal _ e₁) he₁,
    hW'.symm.trans (π₀_mk_homSpaceArrow_of_iso hX i₀).symm⟩

/-- The image among finite tensor categories of an arrow of the model out of the image of vector
spaces lies in the component of a semisimple label. -/
theorem exists_semisimple_label_of_model {v m : (E.model.obj (1 : ℕ)).Obj}
    (hv : IsEquivalentObj (E.tc.obj (1 : ℕ))
      (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) v) (E.pres.obj (FinTensorCat.vect ℂ)))
    (W₀ : ((E.model.obj (1 : ℕ)).homSpace v m).Obj) :
    ∃ (Ξ : FinTensorCat.{0, 0, 1} ℂ) (N : FinBimodCat ℂ (FinTensorCat.vect ℂ) Ξ),
      IsFusionCat Ξ ∧ IsSemisimple N.carrier ∧
        SSet.π₀.mk (objMap (homSpaceArrow _ _ _)
            (objMap (homSpaceMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) v m) W₀)) =
          SSet.π₀.mk (objMap (homSpaceArrow _ (E.pres.obj _) (E.pres.obj Ξ)) (E.pres.one N)) := by
  let P := E.pres
  let τ := (E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)
  obtain ⟨Ξ, hΞ, hmΞ⟩ := E.exists_isFusionCat_toTC m
  obtain ⟨W₃, -, hW₃, -⟩ := exists_path_transfer.{0, 0} (n := 0) P.complete hv
    (isEquivalentObj_symm hmΞ) (objMap (homSpaceMap τ v m) W₀)
  obtain ⟨N, hN⟩ := P.one_essSurj W₃
  obtain ⟨k⟩ := hoCat.nonempty_iso_of_isEquivalentObj hN
  have hN' := (π₀_mk_homSpaceArrow_of_iso P.complete k).trans hW₃
  exact ⟨Ξ, N, hΞ, isSemisimple_of_labelPoint_mem P isFusionCat_vectCat hΞ N
    (mem_fusArrows_of_π₀_mk_eq P (E.homSpaceArrow_toTC_mem W₀) hN'.symm), hN'.symm⟩

set_option maxHeartbeats 1600000 in
-- The terms unfold to the homotopy categories of the part at literal dimensions.
/-- **Endomorphisms in the part at a label.** -/
theorem exists_label_transport {u s : (E.part.obj (1 : ℕ)).Obj} (hu : IsUnitObj E.part u)
    {m : (E.model.obj (1 : ℕ)).Obj}
    (hm : Nonempty (hoCat.mk (objMap (E.incl.app (1 : ℕ)) m) ≅ hoCat.mk s))
    (W : ((E.part.obj (1 : ℕ)).homSpace u s).Obj) :
    ∃ (Ξ : FinTensorCat.{0, 0, 1} ℂ) (N : FinBimodCat ℂ (FinTensorCat.vect ℂ) Ξ)
      (T : hoCat (((E.part.obj (1 : ℕ)).homSpace u s).homSpace W W) ⥤
        hoCat (twoHom (E.tc.obj (1 : ℕ)) (E.pres.one N) (E.pres.one N))),
      IsSemisimple Ξ.carrier ∧ IsSemisimple N.carrier ∧ T.IsEquivalence ∧
        LiftsMonoidally (isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) u s)
          (isCompleteNFoldSegal_oneHom E.pres (FinTensorCat.vect ℂ) Ξ) T ∧
        (haveI := isEquivalence_threeFunctor E.pres N N;
          E.PreservesScalarMultiples (T ⋙ (threeFunctor E.pres N N).inv)) ∧
        ∀ {Ψ : FinTensorCat.{0, 0, 1} ℂ} (M : FinBimodCat ℂ Ψ Ξ), IsFusionCat Ψ →
          IsSemisimple M.carrier →
          ∀ {S : Type} [Category.{0} S]
            (G' : S ⥤ hoCat (twoHom (E.tc.obj (1 : ℕ)) (E.pres.one N) (E.pres.one N))),
            HasWhiskerFactor (n := 0) E.pres.complete G' (E.pres.one (vectRegular Ψ))
              (E.pres.one M) →
            ∃ (p : (E.part.obj (1 : ℕ)).Obj) (r : ((E.part.obj (1 : ℕ)).homSpace u p).Obj)
              (π : ((E.part.obj (1 : ℕ)).homSpace p s).Obj),
              E.IsArrowValue (regularFromVect Ψ) (objMap (homSpaceArrow _ _ _)
                (objMap (homSpaceMap (E.partι.app (1 : ℕ)) u p) r)) ∧
                ∀ G₀ : S ⥤ hoCat (((E.part.obj (1 : ℕ)).homSpace u s).homSpace W W),
                  (∀ t, Nonempty (T.obj (G₀.obj t) ≅ G'.obj t)) →
                    HasWhiskerFactor (n := 0) (E.part_complete.2 (1 : ℕ)) G₀ r π := by
  obtain ⟨j⟩ := hm
  obtain ⟨v, W₀, hv, hW⟩ := E.exists_model_arrow hu
    (isEquivalentObj_of_hoCat_iso (E.part_complete.2 (1 : ℕ)) j.symm) W
  obtain ⟨Ξ, N, hΞ, _, hN⟩ := E.exists_semisimple_label_of_model hv W₀
  have : IsSemisimple Ξ.carrier := hΞ.1.toIsSemisimple
  let P := E.pres
  let ι := E.incl.app (1 : ℕ)
  obtain ⟨T₁, hT₁, hl₁, hm₁, hb₁⟩ := exists_arrowTransport.{0, 0} E.part_complete (W := W)
    (W' := objMap (homSpaceMap ι v m) W₀) hW
    (isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) u s)
    (isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) _ _)
  obtain ⟨T₂, hT₂, hl₂, hm₂, hb₂⟩ := E.exists_model_transport W₀
  obtain ⟨T₃, hT₃, hl₃, hm₃, hb₃⟩ := exists_arrowTransport.{0, 0} P.monoidal (W' := P.one N) hN
    (isCompleteNFoldSegal_homSpace P.complete _ _) (isCompleteNFoldSegal_oneHom P _ Ξ)
  have := isEquivalence_threeFunctor P N N
  refine ⟨Ξ, N, T₁ ⋙ T₂ ⋙ T₃, inferInstance, inferInstance, inferInstance,
    hl₁.comp (hl₂.comp hl₃), ?_, fun {Ψ} M hΨ hM {S} _ G' hG => ?_⟩
  · rw [Functor.assoc, Functor.assoc]
    exact isLinearFor_comp T₁ (fun _ _ _ η θ ⟨a, φ, hφ, H⟩ => ⟨a, φ, hφ, hm₁ φ η θ H⟩)
      (hm₂ _ (isLinearFor_comp T₃ (fun _ _ _ η θ ⟨a, φ, hφ, H⟩ => ⟨a, φ, hφ, hm₃ φ η θ H⟩)
        (isLinearFor_threeFunctor_inv P N)))
  obtain ⟨y, hy⟩ := E.exists_model_obj hΨ
  obtain ⟨r₂, π₂, hr₂, hπ₂, hf₂⟩ := hb₃ hy (P.one (vectRegular Ψ)) (P.one M)
  have hreg : IsSemisimple (regularFromVect Ψ).carrier := by
    have := hΨ.1.toIsSemisimple
    exact (isSemisimple_regular Ψ).1
  obtain ⟨r₀, π₁, ⟨i⟩, hf₁⟩ := hb₂ r₂ π₂
    (mem_fusArrows_of_π₀_mk_eq P
      (⟨_, _, regularFromVect Ψ, isFusionCat_vectCat, hΨ, hreg, IsEquivalentObj.refl _ _⟩ :
        labelPoint P (regularFromVect Ψ) ∈ fusArrows P) hr₂.symm)
    (mem_fusArrows_of_π₀_mk_eq P
      (⟨Ψ, Ξ, M, hΨ, hΞ, hM, IsEquivalentObj.refl _ _⟩ : labelPoint P M ∈ fusArrows P) hπ₂.symm)
  obtain ⟨r, π, hr, -, hf⟩ := hb₁ (IsEquivalentObj.refl _ (objMap ι y))
    (objMap (homSpaceMap ι v y) r₀) π₁
  exact ⟨_, r, π, E.isArrowValue_of_π₀_mk_eq r₀ i hr₂ hr, fun G₀ h₀ =>
    hf G₀ (hf₁ (G₀ ⋙ T₁) (hf₂ ((G₀ ⋙ T₁) ⋙ T₂) (hG.precomp_of_iso h₀)))⟩

end HigherFusion.FusEmbedding

end
