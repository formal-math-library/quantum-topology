import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageCompositionTensor

/-!
# Composition of twisted direct images

Let `g : X ⟶ Z` and `p : Z ⟶ Y` be continuous, `T` a bimodule over `p⁻¹P` and `R` on `Z`, `U` one
over `g⁻¹R` and `Q` on `X`, and `V` one over `(g ≫ p)⁻¹P` and `Q`. A map of bimodules
`g⁻¹T ⊗ U ⟶ V` over `g⁻¹p⁻¹P ≅ (g ≫ p)⁻¹P` gives a natural map from
`Rp_* (T ⊗^L Rg_* (U ⊗^L K))` to `R(g ≫ p)_* (V ⊗^L K)`, invertible on complexes bounded above if
`g` is a closed embedding, the map is bijective on stalks and `U` has no higher Tor with `g⁻¹T`.

## Main results

* `ClassicalLanglands.RelativeBimodule.compositionHom`, with
  `ClassicalLanglands.RelativeBimodule.isIso_compositionHom_app`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe w₁ w₂ w₃ w₄ w₅ w₆ w₇ u

namespace ClassicalLanglands

variable {X Z Y : TopCat.{u}} (g : X ⟶ Z) (p : Z ⟶ Y)
  (P : Sheaf (Opens.grothendieckTopology Y) RingCat.{u})

/-- `g⁻¹p⁻¹P ⟶ (g ≫ p)⁻¹P`, over the identity map. -/
def inverseImageRingCompHom : inverseImageRing g (inverseImageRing p P.obj).obj ⟶
    ((Opens.map (𝟙 X)).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology X)).obj
        (inverseImageRing (g ≫ p) P.obj) :=
  ⟨{ app := fun U => (inverseImageRingCompIso g p P.obj).hom.hom.app U
     naturality := fun _ _ i => (inverseImageRingCompIso g p P.obj).hom.hom.naturality i }⟩

local instance pushforward_inverseImageRingCompHom_additive :
    (SheafOfModules.pushforward.{u} (inverseImageRingCompHom g p P)).Additive where
  map_add := rfl

/-- Direct image along the identity is restriction of scalars. -/
def pushforwardCompHomIso :
    SheafOfModules.pushforward.{u} (inverseImageRingCompHom g p P) ≅ restrictScalarsComp g p P :=
  NatIso.ofComponents (fun M =>
    { hom := ⟨PresheafOfModules.homMk
          { app := fun V => AddCommGrpCat.ofHom (AddMonoidHom.id (M.val.obj V))
            naturality := fun _ _ _ => rfl }
        fun _ _ _ => rfl⟩
      inv := ⟨PresheafOfModules.homMk
          { app := fun V => AddCommGrpCat.ofHom (AddMonoidHom.id (M.val.obj V))
            naturality := fun _ _ _ => rfl }
        fun _ _ _ => rfl⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }) fun _ => rfl

/-- On homotopy categories direct image along the identity is restriction of scalars. -/
def pushforwardCompHomHomotopyIso :
    (SheafOfModules.pushforward.{u} (inverseImageRingCompHom g p P)).mapHomotopyCategory
        (ComplexShape.up ℤ) ≅
      (restrictScalarsComp g p P).mapHomotopyCategory (ComplexShape.up ℤ) where
  hom := NatTrans.mapHomotopyCategory (pushforwardCompHomIso g p P).hom _
  inv := NatTrans.mapHomotopyCategory (pushforwardCompHomIso g p P).inv _
  hom_inv_id := by
    rw [← NatTrans.mapHomotopyCategory_comp, Iso.hom_inv_id, NatTrans.mapHomotopyCategory_id]
  inv_hom_id := by
    rw [← NatTrans.mapHomotopyCategory_comp, Iso.inv_hom_id, NatTrans.mapHomotopyCategory_id]

/-- A composite of invertible natural maps, reassociated, is invertible at an object. -/
lemma isIso_reassociated_app {C D E F G H I : Type*} [Category* C] [Category* D] [Category* E]
    [Category* F] [Category* G] [Category* H] [Category* I]
    {A : C ⥤ D} {B : D ⥤ E} {T : E ⥤ F} {P : F ⥤ G} {W : C ⥤ H} {K : H ⥤ F}
    {V : C ⥤ I} {L : I ⥤ H} {M : I ⥤ G} (a : A ⋙ B ⋙ T ⟶ W ⋙ K) (b : W ⟶ V ⋙ L)
    (c : L ⋙ K ⋙ P ≅ M) (X : C) (ha : IsIso (a.app X)) (hb : IsIso (b.app X)) :
    IsIso (((Functor.associator A B (T ⋙ P)).hom ≫
      Functor.whiskerLeft A (Functor.associator B T P).inv ≫
      (Functor.associator A (B ⋙ T) P).inv ≫ Functor.whiskerRight a P ≫
      Functor.whiskerRight (Functor.whiskerRight b K) P ≫
      (Functor.associator (V ⋙ L) K P).hom ≫ (Functor.associator V L (K ⋙ P)).hom ≫
      Functor.whiskerLeft V c.hom).app X) := by
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_inv_app, Functor.associator_hom_app, Category.id_comp]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.refl _).isIso_hom (@IsIso.comp_isIso _ _ _ _ _ _ _
    inferInstance (@IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance (c.app _).isIso_hom))

/-- A natural map equal to one that is invertible at an object is so as well. -/
private lemma isIso_app_of_heq {C D : Type*} [Category* C] [Category* D] {F F' H H' : C ⥤ D}
    {μ : F' ⟶ H'} {X : C} (hμ : IsIso (μ.app X)) {ν : F ⟶ H} (hF : F = F') (hH : H = H')
    (h : ν ≍ μ) : IsIso (ν.app X) := by
  subst hF hH
  obtain rfl := eq_of_heq h
  exact hμ

namespace RelativeBimodule

variable {k : Type u} [Field k] {R : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
  {Q : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (α : constRing Z k ⟶ R.obj) (β : constRing X k ⟶ Q.obj)
  (T : RelativeBimodule (𝟙 Z) (inverseImageRing p P.obj).obj R.obj)
  (hT : TopCat.Presheaf.IsSheaf T.carrier.presheaf)
  (U : RelativeBimodule (𝟙 X) (inverseImageRing g R.obj).obj Q.obj)
  (V : RelativeBimodule (𝟙 X) (inverseImageRing (g ≫ p) P.obj).obj Q.obj)
  (θ : SquareHom (idRingHom Q).hom (inverseImageRingCompHom g p P).hom
    (rfl : 𝟙 X ≫ 𝟙 X = 𝟙 X ≫ 𝟙 X) (inverseImageComp g T hT U) V)
  [HasDerivedCategory.{w₁} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} (inverseImageRing g R.obj))]
  [HasDerivedCategory.{w₃} (SheafOfModules.{u} (inverseImageRing p P.obj))]
  [HasDerivedCategory.{w₇} (SheafOfModules.{u} Q)]
  [HasDerivedCategory.{w₄} (SheafOfModules.{u}
    (inverseImageRing g (inverseImageRing p P.obj).obj))]
  [HasDerivedCategory.{w₅} (SheafOfModules.{u} (inverseImageRing (g ≫ p) P.obj))]
  [HasDerivedCategory.{w₆} (SheafOfModules.{u} P)]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} (inverseImageRing g R.obj))).IsLeftAdjoint]
  [(DerivedCategory.Qh (C := SheafOfModules.{u}
    (inverseImageRing g (inverseImageRing p P.obj).obj))).IsLeftAdjoint]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} (inverseImageRing p P.obj))).IsLeftAdjoint]
  [(DerivedCategory.Qh
    (C := SheafOfModules.{u} (inverseImageRing (g ≫ p) P.obj))).IsLeftAdjoint]

/-- Restriction of scalars and the two direct images compose to the direct image. -/
def compositionTailIso :
    DerivedCategory.kInjectiveDerived
        (SheafOfModules.pushforward.{u} (inverseImageRingCompHom g p P)) ⋙
      DerivedCategory.kInjectiveDerived
          (inverseImagePushforward g (inverseImageRing p P.obj)) ⋙
        DerivedCategory.kInjectiveDerived (inverseImagePushforward p P) ≅
      DerivedCategory.kInjectiveDerived (inverseImagePushforward (g ≫ p) P) :=
  Functor.isoWhiskerRight (Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
      (pushforwardCompHomHomotopyIso g p P)
      DerivedCategory.Qh)) _ ≪≫
    derivedPushforwardCompositeIso g p P

/-- The composition map of the twisted direct images. -/
def compositionHom :
    (derivedTensor β U ⋙ DerivedCategory.kInjectiveDerived (inverseImagePushforward g R)) ⋙
        derivedTensor α T ⋙ DerivedCategory.kInjectiveDerived (inverseImagePushforward p P) ⟶
      derivedTensor β V ⋙
        DerivedCategory.kInjectiveDerived (inverseImagePushforward (g ≫ p) P) :=
  (Functor.associator _ _ _).hom ≫ (Functor.whiskerLeft (derivedTensor β U)
      (Functor.associator _ _ _).inv) ≫ (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (tensorPushforwardHom g α β T hT U) _ ≫
    Functor.whiskerRight (Functor.whiskerRight (changeLeftRingHom θ β) _) _ ≫
    (Functor.associator _ _ _).hom ≫ (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (derivedTensor β V) (compositionTailIso g p P).hom

variable {g}

/-- The composition map is invertible on complexes bounded above. -/
theorem isIso_compositionHom_app (hg : Topology.IsClosedEmbedding g)
    (hTor : ∀ x, (T.inverseImage g hT).IsTorAcyclicAt x
      (DerivedTensor.stalkObj U.carrier ((𝟙 X : X ⟶ X) x)))
    (hθ : ∀ x, Function.Bijective (θ.stalkMap x))
    (K : CochainComplex (SheafOfModules.{u} Q) ℤ) {b : ℤ} (hK : ∀ n, b < n → IsZero (K.X n)) :
    IsIso ((compositionHom g p P α β T hT U V θ).app (DerivedCategory.Q.obj K)) := by
  have h₁ := isIso_tensorPushforwardHom_app α β T hT U hg hTor K hK
  have : PreservesFiniteLimits
      (SheafOfModules.pushforward.{u} (inverseImageRingCompHom g p P)) :=
    preservesFiniteLimits_of_natIso (pushforwardCompHomIso g p P).symm
  have : PreservesFiniteColimits
      (SheafOfModules.pushforward.{u} (inverseImageRingCompHom g p P)) :=
    preservesFiniteColimits_of_natIso (pushforwardCompHomIso g p P).symm
  have h₂ := isIso_changeLeftRingHom_app θ β hθ K hK
  have h := isIso_reassociated_app
    (B := DerivedCategory.kInjectiveDerived (inverseImagePushforward g R))
    (K := DerivedCategory.kInjectiveDerived
      (inverseImagePushforward g (inverseImageRing p P.obj)))
    (P := DerivedCategory.kInjectiveDerived (inverseImagePushforward p P))
    (M := DerivedCategory.kInjectiveDerived (inverseImagePushforward (g ≫ p) P))
    (tensorPushforwardHom g α β T hT U) (changeLeftRingHom θ β) (compositionTailIso g p P)
    (DerivedCategory.Q.obj K) h₁ h₂
  exact isIso_app_of_heq h rfl rfl HEq.rfl

end RelativeBimodule

end ClassicalLanglands
