import Canon.AlgebraicGeometry.IndCoh.ShriekFunctoriality
import Canon.AlgebraicGeometry.IndCoh.ShriekFunctoriality.Sanity
import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
import Mathlib.Algebra.Category.FGModuleCat.Colimits
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Limits.Indization.Category
import Mathlib.CategoryTheory.Limits.Presheaf
import Mathlib.CategoryTheory.Functor.KanExtension.Dense
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.AlgebraicGeometry.Scheme

open CategoryTheory Limits
open scoped CategoryTheory.Bicategory

namespace HT.Witnesses.AlgebraicGeometry.IndCoh.ShriekFunctoriality

/-- `Coh(Spec ℚ) = Vect_ℚ^{f.d.} ↪ Vect_ℚ = IndCoh(Spec ℚ)`. -/
abbrev cohToIndCoh : FGModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℚ := (ModuleCat.isFG ℚ).ι

/-- The ind-extension exists pointwise into every cocomplete target. -/
theorem hasPointwiseLeftKanExtension_cohToIndCoh {c : Type 1} [Category.{0} c] [HasColimits c]
    (F : FGModuleCat.{0} ℚ ⥤ c) : cohToIndCoh.HasPointwiseLeftKanExtension F := fun V => by
  have := HasColimitsOfShape.of_essentiallySmall.{0, 0} c (CostructuredArrow cohToIndCoh V)
  infer_instance

/-- `indExt F`, the pointwise left Kan extension of `F` along `Vect^{f.d.} ↪ Vect`. -/
noncomputable def vectIndExt {c : Type 1} [Category.{0} c] [HasColimits c]
    (F : FGModuleCat.{0} ℚ ⥤ c) : ModuleCat.{0} ℚ ⥤ c :=
  have := hasPointwiseLeftKanExtension_cohToIndCoh F
  cohToIndCoh.pointwiseLeftKanExtension F

/-- `indExt F` restricts to `F` on `Vect^{f.d.}`. -/
noncomputable def vectIndExtIso {c : Type 1} [Category.{0} c] [HasColimits c]
    (F : FGModuleCat.{0} ℚ ⥤ c) : cohToIndCoh ⋙ vectIndExt F ≅ F :=
  have := hasPointwiseLeftKanExtension_cohToIndCoh F
  have : IsIso (cohToIndCoh.pointwiseLeftKanExtensionUnit F) :=
    (cohToIndCoh.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension F).isIso_hom
  (asIso (cohToIndCoh.pointwiseLeftKanExtensionUnit F)).symm

section IndExt

variable {C : Type} [SmallCategory C] [HasFiniteColimits C]
  {c : Type 1} [Category.{0} c] [HasColimits c]

/-- `Lan_yoneda A : Cᵒᵖ ⥤ Type → c`. -/
noncomputable abbrev yLan (A : C ⥤ c) : (Cᵒᵖ ⥤ Type) ⥤ c :=
  uliftYoneda.{0}.leftKanExtension A

/-- `Lan_yoneda A ⊣ Hom(A -, ·)`. -/
noncomputable def yLanAdj (A : C ⥤ c) : yLan A ⊣ Presheaf.restrictedULiftYoneda.{0} A :=
  Presheaf.uliftYonedaAdjunction.{0} (yLan A) (uliftYoneda.{0}.leftKanExtensionUnit A)

/-- `Hom(A -, X)` is an ind-object: it is left exact. -/
theorem isIndObject_restrictedULiftYoneda (A : C ⥤ c) [PreservesFiniteColimits A] (X : c) :
    IsIndObject ((Presheaf.restrictedULiftYoneda.{0} A).obj X) := by
  rw [isIndObject_iff_preservesFiniteLimits]
  have := preservesFiniteLimits_op A
  have h₁ : PreservesLimitsOfSize.{0, 0} (yoneda.obj X) := inferInstance
  have h₂ : PreservesLimitsOfSize.{0, 0} uliftFunctor.{0, 0} := inferInstance
  have : PreservesFiniteLimits (yoneda.obj X) := PreservesLimits.preservesFiniteLimits _
  have : PreservesFiniteLimits uliftFunctor.{0, 0} := PreservesLimits.preservesFiniteLimits _
  change PreservesFiniteLimits (A.op ⋙ yoneda.obj X ⋙ uliftFunctor.{0})
  exact comp_preservesFiniteLimits _ _

/-- `X ↦ Hom(A -, X) : c ⥤ Ind C`. -/
noncomputable def indRight (A : C ⥤ c) [PreservesFiniteColimits A] : c ⥤ Ind C :=
  ObjectProperty.lift _ (Presheaf.restrictedULiftYoneda.{0} A)
      (isIndObject_restrictedULiftYoneda A) ⋙ (Ind.equivalence C).inverse

/-- `indRight A` followed by `Ind C ↪ Cᵒᵖ ⥤ Type` is `Hom(A -, ·)`. -/
noncomputable def indRightCompInclusion (A : C ⥤ c) [PreservesFiniteColimits A] :
    indRight A ⋙ Ind.inclusion C ≅ Presheaf.restrictedULiftYoneda.{0} A :=
  Functor.isoWhiskerLeft (ObjectProperty.lift _ _ _)
    (Functor.isoWhiskerRight (Ind.equivalence C).counitIso (ObjectProperty.ι _))

/-- The ind-extension `indLan A : Ind C ⥤ c`. -/
noncomputable def indLan (A : C ⥤ c) : Ind C ⥤ c := Ind.inclusion C ⋙ yLan A

/-- `indLan A ⊣ indRight A`. -/
noncomputable def indLanAdj (A : C ⥤ c) [PreservesFiniteColimits A] : indLan A ⊣ indRight A :=
  (yLanAdj A).restrictFullyFaithful (iC := Ind.inclusion C) (iD := 𝟭 c)
    (Ind.inclusion.fullyFaithful) (Functor.FullyFaithful.id _) (Functor.rightUnitor _).symm
    ((Functor.leftUnitor _) ≪≫ (indRightCompInclusion A).symm)

instance (A : C ⥤ c) [PreservesFiniteColimits A] : PreservesColimits (indLan A) :=
  (indLanAdj A).leftAdjoint_preservesColimits

/-- `indLan A` restricts to `A` along `Ind.yoneda`. -/
noncomputable def indLanIso (A : C ⥤ c) : Ind.yoneda ⋙ indLan A ≅ A :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Ind.yonedaCompInclusion ≪≫ uliftYonedaIsoYoneda.{0}.symm) _ ≪≫
    Presheaf.isExtensionAlongULiftYoneda.{0} A

/-- `Hom(Ind.yoneda c, P) ≃ Hom(yoneda c, P)`, `P` seen as a presheaf. -/
noncomputable def restrictedIndYonedaIso :
    Presheaf.restrictedULiftYoneda.{0} (Ind.yoneda (C := C)) ≅
      Ind.inclusion C ⋙ Presheaf.restrictedULiftYoneda.{0} (yoneda (C := C)) :=
  NatIso.ofComponents (fun P => NatIso.ofComponents (fun X => Equiv.toIso
    { toFun g := ULift.up (Ind.yonedaCompInclusion.inv.app X.unop ≫ (Ind.inclusion C).map g.down)
      invFun h := ULift.up (Ind.inclusion.fullyFaithful.preimage
        (Ind.yonedaCompInclusion.hom.app X.unop ≫ h.down))
      left_inv g := by apply ULift.ext; simp
      right_inv h := by apply ULift.ext; simp })
    (fun {X Y} f => by
      ext ⟨g⟩
      apply ULift.ext
      show Ind.yonedaCompInclusion.inv.app Y.unop ≫
          (Ind.inclusion C).map (Ind.yoneda.map f.unop ≫ g) =
        yoneda.map f.unop ≫ Ind.yonedaCompInclusion.inv.app X.unop ≫ (Ind.inclusion C).map g
      rw [Functor.map_comp, ← Category.assoc, ← Category.assoc]
      congr 1
      exact (Ind.yonedaCompInclusion.inv.naturality f.unop).symm))
    (fun {P Q} f => by
      ext X ⟨g⟩
      apply ULift.ext
      show Ind.yonedaCompInclusion.inv.app X.unop ≫ (Ind.inclusion C).map (g ≫ f) =
        (Ind.yonedaCompInclusion.inv.app X.unop ≫ (Ind.inclusion C).map g) ≫
          (Ind.inclusion C).map f
      simp)

/-- `C ↪ Ind C` is dense. -/
instance isDense_indYoneda : (Ind.yoneda (C := C)).IsDense :=
  Functor.IsDense.of_fullyFaithful_restrictedULiftYoneda.{0}
    ((Ind.inclusion.fullyFaithful.comp (Functor.FullyFaithful.ofFullyFaithful _)).ofIso
      restrictedIndYonedaIso.symm)

/-- A colimit-preserving functor `G` out of `Ind C` is the left Kan extension of its restriction
along `Ind.yoneda`. -/
theorem isLeftKanExtension_of_preservesColimits (G : Ind C ⥤ c) [PreservesColimits G] :
    ((Functor.LeftExtension.postcompose₂ Ind.yoneda Ind.yoneda G).obj
      (Functor.LeftExtension.mk _ (Functor.rightUnitor Ind.yoneda).inv)).right.IsLeftKanExtension
      ((Functor.LeftExtension.postcompose₂ Ind.yoneda Ind.yoneda G).obj
        (Functor.LeftExtension.mk _ (Functor.rightUnitor Ind.yoneda).inv)).hom := by
  obtain ⟨hE⟩ :=
    (Functor.isDense_iff_nonempty_isPointwiseLeftKanExtension (Ind.yoneda (C := C))).1
      inferInstance
  exact (hE.postcompose G).isLeftKanExtension

/-- Uniqueness: a colimit-preserving `G : Ind C ⥤ c` restricting to `A` is `indLan A`. -/
noncomputable def isoIndLan (A : C ⥤ c) [PreservesFiniteColimits A] (G : Ind C ⥤ c)
    [PreservesColimits G] (e : Ind.yoneda ⋙ G ≅ A) : G ≅ indLan A := by
  have : (𝟭 (Ind C) ⋙ G).IsLeftKanExtension
      ((Functor.LeftExtension.postcompose₂ Ind.yoneda Ind.yoneda G).obj
        (Functor.LeftExtension.mk _ (Functor.rightUnitor Ind.yoneda).inv)).hom :=
    isLeftKanExtension_of_preservesColimits G
  have : (𝟭 (Ind C) ⋙ indLan A).IsLeftKanExtension
      ((Functor.LeftExtension.postcompose₂ Ind.yoneda Ind.yoneda (indLan A)).obj
        (Functor.LeftExtension.mk _ (Functor.rightUnitor Ind.yoneda).inv)).hom :=
    isLeftKanExtension_of_preservesColimits (indLan A)
  exact (Functor.leftUnitor G).symm ≪≫ Functor.leftKanExtensionUniqueOfIso (𝟭 (Ind C) ⋙ G)
    ((Functor.LeftExtension.postcompose₂ Ind.yoneda Ind.yoneda G).obj
      (Functor.LeftExtension.mk _ (Functor.rightUnitor Ind.yoneda).inv)).hom
    (e ≪≫ (indLanIso A).symm) (𝟭 (Ind C) ⋙ indLan A)
    ((Functor.LeftExtension.postcompose₂ Ind.yoneda Ind.yoneda (indLan A)).obj
      (Functor.LeftExtension.mk _ (Functor.rightUnitor Ind.yoneda).inv)).hom ≪≫
    Functor.leftUnitor _

/-- Uniqueness, as a proposition. -/
theorem nonempty_iso_indLan (A : C ⥤ c) [PreservesFiniteColimits A] (G : Ind C ⥤ c)
    [PreservesColimits G] (e : Ind.yoneda ⋙ G ≅ A) : Nonempty (G ≅ indLan A) :=
  ⟨isoIndLan A G e⟩

end IndExt

section SpecQ

open _root_.AlgebraicGeometry

/-- The small model `FGModuleRepr ℚ` of `Vect_ℚ^{f.d.}`. -/
abbrev Vfd : Type := FGModuleRepr ℚ

instance : HasFiniteColimits Vfd :=
  ⟨fun _ _ _ => Adjunction.hasColimitsOfShape_of_equivalence (FGModuleRepr.embed.{0, 0} ℚ)⟩

/-- `FGModuleRepr ℚ ≌ Vect_ℚ^{f.d.}`. -/
noncomputable abbrev vfdEquiv : Vfd ≌ FGModuleCat.{0} ℚ :=
  (FGModuleRepr.embed.{0, 0} ℚ).asEquivalence

/-- The schemes of the model: the full subcategory of schemes on `Spec ℚ` (its only endomorphism
is the identity, `ℚ` having no non-trivial ring endomorphism). -/
abbrev SchQ : Type 1 := ObjectProperty.FullSubcategory (fun X : Scheme.{0} => X = Spec (.of ℚ))

/-- `QCoh(Spec ℚ) = Vect_ℚ`. -/
abbrev qcohQ : Cat.{0, 1} := Cat.of (ModuleCat.{0} ℚ)

/-- `Coh(Spec ℚ) = Vect_ℚ^{f.d.}`. -/
abbrev cohQ : Cat.{0, 1} := Cat.of (FGModuleCat.{0} ℚ)

/-- `IndCoh(Spec ℚ) = Ind(Vect_ℚ^{f.d.})`. -/
noncomputable abbrev indCohQ : Cat.{0, 1} := Cat.of (Ind Vfd)

/-- Postcomposition with a fully faithful functor is fully faithful. -/
theorem postcomp_full_faithful (a : Cat.{0, 1}) {b d : Cat.{0, 1}} (f : b ⟶ d)
    (hf : f.toFunctor.FullyFaithful) :
    (Bicategory.postcomp a f).Full ∧ (Bicategory.postcomp a f).Faithful :=
  ⟨⟨fun {_ _} θ => ⟨NatTrans.toCatHom₂
      { app := fun x => hf.preimage (θ.toNatTrans.app x)
        naturality := fun x y g => hf.map_injective (by
          have h := θ.toNatTrans.naturality g
          rw [Functor.map_comp, Functor.map_comp]
          erw [hf.map_preimage, hf.map_preimage]
          exact h) },
      Cat.Hom₂.ext (NatTrans.ext (funext fun x => hf.map_preimage _))⟩⟩,
   ⟨fun {_ _} η θ h => Cat.Hom₂.ext (NatTrans.ext (funext fun x =>
      hf.map_injective (congrArg (fun t => t.toNatTrans.app x) h)))⟩⟩

/-- `Coh ↪ QCoh`. -/
abbrev cohInclQ : cohQ ⟶ qcohQ := (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).toCatHom

/-- `Coh ↪ IndCoh`. -/
noncomputable abbrev cohYonedaQ : cohQ ⟶ indCohQ :=
  (vfdEquiv.inverse ⋙ Ind.yoneda).toCatHom

/-- The ind-extension of an exact `F : Coh ⥤ c`. -/
noncomputable abbrev indExtQ {c : Cat.{0, 1}} (hc : DGStructure.cat.IsCocomplete c)
    (F : cohQ ⟶ c) : indCohQ ⟶ c :=
  haveI : HasColimits c := hc
  (indLan (vfdEquiv.functor ⋙ F.toFunctor)).toCatHom

theorem exact_comp_equiv {c : Cat.{0, 1}} (F : cohQ ⟶ c) (hF : DGStructure.cat.IsExact F) :
    PreservesFiniteColimits (vfdEquiv.functor ⋙ F.toFunctor) :=
  @comp_preservesFiniteColimits _ _ _ _ _ _ vfdEquiv.functor F.toFunctor inferInstance hF

/-- `indExt F` restricts to `F`. -/
noncomputable def indExtIsoQ {c : Cat.{0, 1}} (hc : DGStructure.cat.IsCocomplete c)
    (F : cohQ ⟶ c) : cohYonedaQ ≫ indExtQ hc F ≅ F :=
  haveI : HasColimits c := hc
  Cat.Hom.isoMk (Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft vfdEquiv.inverse (indLanIso (vfdEquiv.functor ⋙ F.toFunctor)) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight vfdEquiv.counitIso _ ≪≫
    Functor.leftUnitor _)

/-- **The model**: `Sch = {Spec ℚ}`, `QCoh = Vect_ℚ`, `Coh = Vect_ℚ^{f.d.}`,
`IndCoh = Ind(Vect_ℚ^{f.d.})` with its ind-extension; every map (the identity) is proper and an
open embedding, with `f_* = id`. -/
noncomputable def specQData : IndCohData SchQ Cat.{0, 1} DGStructure.cat where
  qcoh _ := qcohQ
  coh _ := cohQ
  indCoh _ := indCohQ
  isCocomplete_qcoh _ := (inferInstance : HasColimits (ModuleCat.{0} ℚ))
  isCocomplete_indCoh _ := (inferInstance : HasColimits (Ind Vfd))
  push _ := 𝟙 _
  isContinuous_push _ := (inferInstance : PreservesColimits (𝟭 (ModuleCat.{0} ℚ)))
  pushId _ := Iso.refl _
  pushComp _ _ := (λ_ _).symm
  cohIncl _ := cohInclQ
  isExact_cohIncl _ := (inferInstance : PreservesFiniteColimits (forget₂ (FGModuleCat.{0} ℚ)
    (ModuleCat.{0} ℚ)))
  full_cohIncl _ a := postcomp_full_faithful a _
    (Functor.FullyFaithful.ofFullyFaithful (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)))
  cohYoneda _ := cohYonedaQ
  isExact_cohYoneda _ := (comp_preservesFiniteColimits _ _ :
    PreservesFiniteColimits (vfdEquiv.inverse ⋙ Ind.yoneda))
  indExt {_ c} hc F _ := indExtQ hc F
  indExtIso {_ c} hc F _ := indExtIsoQ hc F
  isContinuous_indExt {_ c} hc F hF := by
    have : HasColimits c := hc
    have := exact_comp_equiv F hF
    exact (inferInstance : PreservesColimits (indLan (vfdEquiv.functor ⋙ F.toFunctor)))
  indExt_unique {_ c} hc F hF G hG e := by
    have : HasColimits c := hc
    have := exact_comp_equiv F hF
    obtain ⟨i⟩ := @nonempty_iso_indLan Vfd _ _ c _ _ (vfdEquiv.functor ⋙ F.toFunctor) _
      G.toFunctor hG
      ((Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight vfdEquiv.unitIso _ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft vfdEquiv.functor
          ((Functor.associator _ _ _).symm ≪≫ Cat.Hom.toNatIso e))
    exact ⟨Cat.Hom.isoMk i⟩
  proper := ⊤
  isOpen := ⊤
  cohPush _ _ := 𝟙 _
  isExact_cohPush _ _ := (inferInstance : PreservesFiniteColimits (𝟭 (FGModuleCat.{0} ℚ)))
  cohPushIso _ _ := λ_ _ ≪≫ (ρ_ _).symm
  openPush _ _ := 𝟙 _
  isContinuous_openPush _ _ := (inferInstance : PreservesColimits (𝟭 (Ind Vfd)))
  openPushIso _ _ := λ_ _ ≪≫ (ρ_ _).symm

/-- Right adjoints of isomorphic 1-morphisms are isomorphic. -/
def rightAdjointIso {B : Type*} [Bicategory B] {a b : B} {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a}
    (adj₁ : Bicategory.Adjunction l₁ r₁) (adj₂ : Bicategory.Adjunction l₂ r₂) (e : l₁ ≅ l₂) :
    r₁ ≅ r₂ where
  hom := Bicategory.conjugateEquiv adj₁ adj₂ e.inv
  inv := Bicategory.conjugateEquiv adj₂ adj₁ e.hom
  hom_inv_id := Bicategory.conjugateEquiv_comm adj₁ adj₂ e.hom_inv_id
  inv_hom_id := Bicategory.conjugateEquiv_comm adj₂ adj₁ e.inv_hom_id

/-- Left adjoints of isomorphic 1-morphisms are isomorphic. -/
def leftAdjointIso {B : Type*} [Bicategory B] {a b : B} {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a}
    (adj₁ : Bicategory.Adjunction l₁ r₁) (adj₂ : Bicategory.Adjunction l₂ r₂) (e : r₁ ≅ r₂) :
    l₁ ≅ l₂ where
  hom := (Bicategory.conjugateEquiv adj₂ adj₁).symm e.inv
  inv := (Bicategory.conjugateEquiv adj₁ adj₂).symm e.hom
  hom_inv_id := Bicategory.conjugateEquiv_symm_comm adj₁ adj₂ e.hom_inv_id
  inv_hom_id := Bicategory.conjugateEquiv_symm_comm adj₂ adj₁ e.inv_hom_id

/-- `f_*^IndCoh = id` for the (identity) map `f` of `Spec ℚ`: the ind-extension of
`Vect^{f.d.} ↪ Ind(Vect^{f.d.})` is the identity. -/
noncomputable def properIndCohPushIso {X Y : SchQ} (f : X ⟶ Y) (hf : specQData.proper f) :
    specQData.properIndCohPush f hf ≅ 𝟙 indCohQ :=
  have : PreservesFiniteColimits (vfdEquiv.functor ⋙ (𝟙 cohQ ≫ cohYonedaQ).toFunctor) :=
    exact_comp_equiv _ (DGStructure.cat.isExact_comp (specQData.isExact_cohPush f hf)
      (specQData.isExact_cohYoneda Y))
  have : HasColimits ↑indCohQ := (inferInstance : HasColimits (Ind Vfd))
  Cat.Hom.isoMk (@isoIndLan Vfd _ _ ↑indCohQ _ _
    (vfdEquiv.functor ⋙ (𝟙 cohQ ≫ cohYonedaQ).toFunctor) _ (𝟭 (Ind Vfd))
    (inferInstance : PreservesColimits (𝟭 (Ind Vfd)))
    (Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight vfdEquiv.unitIso _ ≪≫ Functor.associator _ _ _)).symm

/-- **`IndCoh^!_Sch` on `{Spec ℚ}`**: `Spec ℚ ↦ Ind(Vect^{f.d.})`, `id ↦ id^! = id`. -/
noncomputable def specQShriek : specQData.ShriekPseudofunctor where
  toPseudofunctor := ((Functor.const SchQᵒᵖ).obj indCohQ).toPseudofunctor'
  objEquiv _ := Bicategory.Equivalence.id _
  mapIso F _ _ :=
    λ_ _ ≪≫ λ_ _ ≪≫ (λ_ _).symm ≪≫
      Bicategory.whiskerRightIso (rightAdjointIso (Bicategory.Adjunction.ofIsLeftAdjoint
          (specQData.properIndCohPush F.properPart F.proper_properPart))
        (Bicategory.Adjunction.id _) (properIndCohPushIso F.properPart F.proper_properPart)).symm
        _ ≪≫
      Bicategory.whiskerLeftIso _ (leftAdjointIso (Bicategory.Adjunction.ofIsRightAdjoint
          (specQData.openPush F.openPart F.isOpen_openPart)) (Bicategory.Adjunction.id _)
        (Iso.refl _ : specQData.openPush F.openPart F.isOpen_openPart ≅ 𝟙 indCohQ)).symm

/-- A 2-morphism that is the identity of two equal 1-morphisms. -/
structure IsEqToHom {B : Type*} [Bicategory B] {a b : B} {f g : a ⟶ b} (θ : f ⟶ g) : Prop where
  src_eq : f = g
  eq_eqToHom : θ = eqToHom src_eq

theorem IsEqToHom.unique {B : Type*} [Bicategory B] {a b : B} {f g : a ⟶ b} {η θ : f ⟶ g}
    (hη : IsEqToHom η) (hθ : IsEqToHom θ) : η = θ :=
  hη.eq_eqToHom.trans hθ.eq_eqToHom.symm

theorem IsEqToHom.comp {B : Type*} [Bicategory B] {a b : B} {f g h : a ⟶ b} {η : f ⟶ g}
    {θ : g ⟶ h} (hη : IsEqToHom η) (hθ : IsEqToHom θ) : IsEqToHom (η ≫ θ) := by
  obtain ⟨rfl, rfl⟩ := hη
  obtain ⟨rfl, rfl⟩ := hθ
  exact ⟨rfl, by simp⟩

theorem IsEqToHom.whiskerLeft {B : Type*} [Bicategory B] {a b c : B} {f : a ⟶ b} {g h : b ⟶ c}
    {η : g ⟶ h} (hη : IsEqToHom η) : IsEqToHom (f ◁ η) := by
  obtain ⟨rfl, rfl⟩ := hη
  exact ⟨rfl, by simp⟩

theorem IsEqToHom.whiskerRight {B : Type*} [Bicategory B] {a b c : B} {f g : a ⟶ b} {h : b ⟶ c}
    {η : f ⟶ g} (hη : IsEqToHom η) : IsEqToHom (η ▷ h) := by
  obtain ⟨rfl, rfl⟩ := hη
  exact ⟨rfl, by simp⟩

theorem IsEqToHom.iso_inv {B : Type*} [Bicategory B] {a b : B} {f g : a ⟶ b} {e : f ≅ g}
    (he : IsEqToHom e.hom) : IsEqToHom e.inv := by
  obtain ⟨h, he⟩ := he
  subst h
  refine ⟨rfl, ?_⟩
  have h := e.hom_inv_id
  rw [he] at h
  simpa using h

theorem IsEqToHom.mapComp' {B C : Type*} [Bicategory B] [Bicategory C] (F : Pseudofunctor B C)
    {x y z : B} (f : x ⟶ y) (g : y ⟶ z) (fg : x ⟶ z) (h : f ≫ g = fg)
    (H : IsEqToHom (F.mapComp f g).hom) : IsEqToHom (F.mapComp' f g fg h).hom := by
  subst h
  first
    | (rw [Pseudofunctor.mapComp'_eq_mapComp]; exact H)
    | simpa [Pseudofunctor.mapComp'] using H

/-- The composition constraints of `IndCoh^!_Sch` on `{Spec ℚ}` are identities. -/
theorem isEqToHom_specQShriek {x y z : LocallyDiscrete SchQᵒᵖ} (f : x ⟶ y) (g : y ⟶ z)
    (fg : x ⟶ z) (h : f ≫ g = fg) :
    IsEqToHom (specQShriek.toPseudofunctor.mapComp' f g fg h).hom :=
  IsEqToHom.mapComp' _ f g fg h ⟨rfl, rfl⟩

/-- Equality of two pastings of identity 2-morphisms. -/
local macro "identity_pasting" : tactic => `(tactic| (
  intros
  refine IsEqToHom.unique ?_ ?_ <;>
  (repeat' first
    | with_reducible apply IsEqToHom.comp
    | with_reducible apply IsEqToHom.whiskerLeft
    | with_reducible apply IsEqToHom.whiskerRight
    | with_reducible apply isEqToHom_specQShriek
    | with_reducible exact IsEqToHom.iso_inv (isEqToHom_specQShriek _ _ _ _)
    | exact ⟨rfl, rfl⟩
    | exact isEqToHom_specQShriek _ _ _ _
    | apply IsEqToHom.whiskerLeft
    | apply IsEqToHom.whiskerRight
    | apply IsEqToHom.comp)))

set_option maxHeartbeats 4000000 in
/-- **The IndCoh pushforward on `{Spec ℚ}`**: `id_*^IndCoh = id`, base change the identity. -/
noncomputable def specQPush : specQData.SchemePushforward specQShriek where
  push _ := 𝟙 _
  pushId _ := Iso.refl _
  pushComp _ _ := Iso.refl _
  pushComp_assoc := by
    try rintro ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩
    identity_pasting
  pushComp_id_left := by
    try rintro ⟨_, rfl⟩ ⟨_, rfl⟩
    identity_pasting
  pushComp_id_right := by
    try rintro ⟨_, rfl⟩ ⟨_, rfl⟩
    identity_pasting
  pushIso F := λ_ _ ≪≫ λ_ _ ≪≫ (properIndCohPushIso F.properPart F.proper_properPart).symm ≪≫
    (λ_ _).symm
  baseChange _ _ := Iso.refl _
  baseChange_paste_horiz := by
    try rintro ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩
    identity_pasting
  baseChange_paste_vert := by
    try rintro ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩
    identity_pasting

/-- `f_*|Coh = id` on `Vect^{f.d.}` for the (identity) map `f` of `Spec ℚ`. -/
noncomputable def specQCohPush {X Y : SchQ} (f : X ⟶ Y) : specQData.CohPushforward f where
  functor := 𝟙 _
  isExact := (inferInstance : PreservesFiniteColimits (𝟭 (FGModuleCat.{0} ℚ)))
  iso := λ_ _ ≪≫ (ρ_ _).symm

/-- `f = f ∘ id`, open followed by proper, for the (identity) map `f` of `Spec ℚ`. -/
noncomputable def specQFac {X Y : SchQ} (f : X ⟶ Y) : specQData.OpenProperFactorization f where
  mid := X
  openPart := 𝟙 X
  properPart := f
  fac := Category.id_comp f
  isOpen_openPart := trivial
  proper_properPart := trivial

/-- `Spec ℚ`, the one scheme of the model. -/
noncomputable abbrev specQObj : SchQ := ⟨Spec (.of ℚ), rfl⟩

/-- The points functor of the model: `Spec ℚ ↦ Hom(-, Spec ℚ)` on affine test schemes. -/
noncomputable abbrev ptsQ : SchQ ⥤ AffineScheme.{0}ᵒᵖ ⥤ Type :=
  ObjectProperty.ι _ ⋙ Scheme.affinePoints

/-- `Spec ℚ` as an ind-scheme, presented by the one piece `Spec ℚ`. -/
noncomputable abbrev specQIndPres : IndPresentation ptsQ (ptsQ.obj specQObj) where
  I := Discrete PUnit
  X := (Functor.const _).obj specQObj
  isClosedEmbedding_map _ _ _ := by
    rw [Functor.const_obj_map, show ptsQ.map (𝟙 specQObj) = 𝟙 _ from ptsQ.map_id _]
    exact IndCohShriekSanity.isClosedEmbedding_id' _
  ι := (Functor.constComp _ _ _).hom
  isColimit :=
    { desc s := s.ι.app ⟨⟨⟩⟩
      fac s j := by obtain ⟨⟨⟩⟩ := j; simp
      uniq s m hm := by simpa using hm ⟨⟨⟩⟩ }

/-- Coherence at identities of a cocone of identities: `λ = (eqToHom ≫ 𝟙) ▷ 𝟙 ≫ λ`. -/
theorem coh_id {B : Type*} [Bicategory B] {a : B} (h : (𝟙 a : a ⟶ a) = 𝟙 a) :
    (λ_ (𝟙 a)).hom = (eqToHom h ≫ 𝟙 (𝟙 a)) ▷ 𝟙 a ≫ (λ_ (𝟙 a)).hom := by
  simp

/-- Coherence at composites of a cocone of identities. -/
theorem coh_comp {B : Type*} [Bicategory B] {a : B} (h : (𝟙 a : a ⟶ a) = 𝟙 a) :
    (λ_ (𝟙 a)).hom = (eqToHom h ≫ (λ_ (𝟙 a)).inv) ▷ 𝟙 a ≫ (α_ (𝟙 a) (𝟙 a) (𝟙 a)).hom ≫
      𝟙 a ◁ (λ_ (𝟙 a)).hom ≫ (λ_ (𝟙 a)).hom := by
  simp only [eqToHom_refl, Category.id_comp]
  bicategory

/-- The descent of a coherent cocone over the one-piece presentation is compatible. -/
theorem desc_comm {B : Type*} [Bicategory B] {a c : B} (F : a ⟶ c) (E : 𝟙 a ≫ F ≅ F)
    (h : (𝟙 a : a ⟶ a) = 𝟙 a) (hE : E.hom = (eqToHom h ≫ 𝟙 (𝟙 a)) ▷ F ≫ (λ_ F).hom) :
    (λ_ (𝟙 a)).hom ▷ F ≫ (λ_ F).hom = (α_ (𝟙 a) (𝟙 a) F).hom ≫ 𝟙 a ◁ (λ_ F).hom ≫ E.hom := by
  rw [hE]
  simp only [eqToHom_refl, Category.id_comp, Bicategory.id_whiskerRight]
  bicategory

/-- **The naive colimit at the ind-scheme `Spec ℚ`**: `colim QCoh(X_i) = QCoh(Spec ℚ) = Vect_ℚ`,
with insertion the identity. -/
noncomputable def specQNaive : specQData.NaiveQCohColimit specQIndPres where
  cat := qcohQ
  isCocomplete_cat := (inferInstance : HasColimits (ModuleCat.{0} ℚ))
  ins _ := 𝟙 _
  isContinuous_ins _ := (inferInstance : PreservesColimits (𝟭 (ModuleCat.{0} ℚ)))
  insIso _ := λ_ _
  isCoherent_ins := ⟨fun _ => coh_id _, fun _ _ => coh_comp _⟩
  exists_desc {c} hc F hF e he := by
    refine ⟨F ⟨⟨⟩⟩, hF _, fun _ => λ_ _, fun {i j} g => ?_⟩
    obtain ⟨⟨⟩⟩ := i
    obtain ⟨⟨⟩⟩ := j
    obtain rfl : g = 𝟙 _ := by rcases g with ⟨⟨_⟩⟩; rfl
    exact desc_comm (F ⟨⟨⟩⟩) (e (𝟙 _)) _ (he.1 _)
  uniq G₁ G₂ _ _ φ _ := ⟨(λ_ _).symm ≪≫ φ ⟨⟨⟩⟩ ≪≫ λ_ _⟩

/-- `ℚ` has one ring endomorphism. -/
instance : Subsingleton (CommRingCat.of ℚ ⟶ CommRingCat.of ℚ) :=
  ⟨fun _ _ => CommRingCat.hom_ext (Subsingleton.elim _ _)⟩

/-- `Spec ℚ` has one endomorphism: the schemes of the model form a thin category. -/
instance subsingleton_hom_schQ (X Y : SchQ) : Subsingleton (X ⟶ Y) := by
  obtain ⟨X, rfl⟩ := X
  obtain ⟨Y, rfl⟩ := Y
  refine ⟨fun f g => ObjectProperty.hom_ext _ ?_⟩
  obtain ⟨φ, hφ⟩ := Spec.map_surjective f.hom
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective g.hom
  rw [← hφ, ← hψ, Subsingleton.elim φ ψ]

/-- The comparison maps of an object of `IndCoh(𝒳)` of the model are invariant under pullback. -/
theorem hom_pull_specQ {𝒳 : SchQᵒᵖ ⥤ Type} (M : IndCohData.IndCohLimit specQShriek 𝒳)
    {T' T S₁ S₂ : SchQ} (g : T' ⟶ T) (f₁ : T ⟶ S₁) (f₂ : T ⟶ S₂) (gf₁ : T' ⟶ S₁)
    (gf₂ : T' ⟶ S₂) (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) {y₁ y₂}
    (h : 𝒳.map f₁.op y₁ = 𝒳.map f₂.op y₂) (h' : 𝒳.map gf₁.op y₁ = 𝒳.map gf₂.op y₂) :
    M.hom f₁ f₂ h = M.hom gf₁ gf₂ h' := by
  obtain ⟨_, rfl⟩ := T'
  obtain ⟨_, rfl⟩ := T
  obtain ⟨_, rfl⟩ := S₁
  obtain ⟨_, rfl⟩ := S₂
  obtain rfl := Subsingleton.elim f₁ gf₁
  obtain rfl := Subsingleton.elim f₂ gf₂
  rfl

/-- The prestack `Spec ℚ` on the schemes of the model. -/
noncomputable abbrev ptQ : SchQᵒᵖ ⥤ Type := yoneda.obj specQObj

/-- A Cartesian square over `id : Spec ℚ → Spec ℚ` commutes: `x' = g' ≫ y`. -/
theorem eq_of_sq {S S' : SchQ} {y : ptQ.obj (Opposite.op S)} {g' : S' ⟶ S}
    {x' : ptQ.obj (Opposite.op S')}
    (sq : IsPullback (yonedaEquiv.symm x') (yoneda.map g') (𝟙 ptQ) (yonedaEquiv.symm y)) :
    x' = g' ≫ y := by
  have h := congrArg yonedaEquiv sq.w
  rw [Category.comp_id, Equiv.apply_symm_apply, ← yonedaEquiv_naturality,
    Equiv.apply_symm_apply] at h
  simpa using h

/-- The comparison isomorphism `M(S, y) ≅ M(S', g' ≫ y)` of `M ∈ IndCoh(Spec ℚ)`. -/
noncomputable def cmpIso {S S' : SchQ} (y : ptQ.obj (Opposite.op S)) (g' : S' ⟶ S)
    (x' : ptQ.obj (Opposite.op S')) (hx : x' = g' ≫ y)
    (M : IndCohData.IndCohLimit specQShriek ptQ) : M.obj S y ≅ M.obj S' x' where
  hom := M.hom g' (𝟙 S') (by subst hx; simp)
  inv := M.hom (𝟙 S') g' (by subst hx; simp)
  hom_inv_id := (M.hom_comp _ _ _ _ _).trans (M.hom_self _ _)
  inv_hom_id := (M.hom_comp _ _ _ _ _).trans (M.hom_self _ _)

/-- The mate of an invertible 2-morphism is invertible if the unit and the counit used are. -/
theorem isIso_mateEquiv_symm {B : Type*} [Bicategory B] {a b c d : B} {l₁ : a ⟶ b} {r₁ : b ⟶ a}
    {l₂ : c ⟶ d} {r₂ : d ⟶ c} {g : a ⟶ c} {h : b ⟶ d} (adj₁ : Bicategory.Adjunction l₁ r₁)
    (adj₂ : Bicategory.Adjunction l₂ r₂) (β : r₁ ≫ g ⟶ h ≫ r₂) (h₁ : IsIso adj₁.unit)
    (h₂ : IsIso adj₂.counit) (hβ : IsIso β) :
    IsIso ((Bicategory.mateEquiv adj₁ adj₂).symm β) := by
  first
    | (change IsIso ((𝟙 g ≫ ((λ_ g).inv ≫ adj₁.unit ▷ g ≫ (α_ l₁ r₁ g).hom ≫ l₁ ◁ β) ≫
          (α_ l₁ h r₂).inv) ▷ l₂ ≫ (α_ (l₁ ≫ h) r₂ l₂).hom ≫ (l₁ ≫ h) ◁ adj₂.counit ≫
          (ρ_ (l₁ ≫ h)).hom)
       infer_instance)
    | (dsimp [Bicategory.mateEquiv, Bicategory.Adjunction.homEquiv₁,
        Bicategory.Adjunction.homEquiv₂, Iso.homCongr, bicategoricalComp]
       infer_instance)
    | (simp only [Bicategory.mateEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
        Bicategory.Adjunction.homEquiv₁_symm_apply, Bicategory.Adjunction.homEquiv₂_symm_apply,
        Iso.homCongr_symm, Iso.homCongr_apply, bicategoricalComp]
       infer_instance)

/-- Every Cartesian square of the model is Tor-independent. -/
theorem isTorIndependent_specQ {X' X Y' Y : SchQ} {gX : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y}
    {gY : Y' ⟶ Y} (sq : IsPullback gX f' f gY) :
    ComplementaryLemmas.IndCohData.IsTorIndependent specQData sq := by
  refine ⟨𝟙 qcohQ, 𝟙 qcohQ, Bicategory.Adjunction.id qcohQ, Bicategory.Adjunction.id qcohQ, ?_⟩
  refine isIso_mateEquiv_symm _ _ _ ?_ ?_ ?_
  · exact (inferInstance : IsIso (ρ_ (𝟙 qcohQ)).inv)
  · exact (inferInstance : IsIso (ρ_ (𝟙 qcohQ)).hom)
  · infer_instance

/-- `id : Spec ℚ → Spec ℚ` is flat. -/
theorem isFlat_specQ : ComplementaryLemmas.IndCohData.IsFlat specQData (𝟙 ptQ) := by
  repeat intro _
  exact isTorIndependent_specQ _

/-- **The schematic pushforward along `id : Spec ℚ → Spec ℚ`**: `g_*^IndCoh = id` on
`IndCoh(Spec ℚ) = lim_{S → Spec ℚ} Ind(Vect_ℚ^{f.d.})`, with (1.7) the comparison maps. -/
noncomputable def specQSchematic :
    IndCohData.SchematicIndCohPush specQPush (𝟙 ptQ) isFlat_specQ where
  functor := 𝟭 _
  base S _ := S
  baseMap S _ := 𝟙 S
  basePoint _ y := y
  isPullback S y := by
    show IsPullback _ (yoneda.map (𝟙 S)) _ _
    rw [yoneda.map_id]
    exact IsPullback.of_id_snd
  iso y g' x' sq := NatIso.ofComponents (cmpIso y g' x' (eq_of_sq sq))
    (fun {M N} φ => φ.comm g' (𝟙 _) _)
  iso_comm {T S₁ S₂ T' S₁' S₂'} f₁ f₂ {y₁ y₂} h g₁ g₂ {x₁ x₂} sq₁ sq₂ gT k₁ k₂ c₁ c₂ hx M := by
    obtain rfl := eq_of_sq sq₁
    obtain rfl := eq_of_sq sq₂
    have e₁ := hom_pull_specQ M k₁ g₁ (𝟙 _) (gT ≫ f₁) k₁ c₁.w (Category.comp_id _)
      (y₁ := y₁) (y₂ := g₁ ≫ y₁) (by simp) (by simp [reassoc_of% c₁.w])
    have e₂ := hom_pull_specQ M k₂ g₂ (𝟙 _) (gT ≫ f₂) k₂ c₂.w (Category.comp_id _)
      (y₁ := y₂) (y₂ := g₂ ≫ y₂) (by simp) (by simp [reassoc_of% c₂.w])
    have e₃ := hom_pull_specQ M gT f₁ f₂ (gT ≫ f₁) (gT ≫ f₂) rfl rfl h
      (by simpa using congrArg (gT ≫ ·) h)
    change M.hom g₁ (𝟙 _) _ ≫ 𝟙 _ ≫ M.hom k₁ k₂ hx = M.hom f₁ f₂ h ≫ M.hom g₂ (𝟙 _) _ ≫ 𝟙 _
    rw [e₁, e₂, e₃]
    erw [Category.id_comp, Category.comp_id]
    exact (M.hom_comp _ _ _ _ _).trans (M.hom_comp _ _ _ _ _).symm

end SpecQ

end HT.Witnesses.AlgebraicGeometry.IndCoh.ShriekFunctoriality
