import Canon.ClassicalLanglands.Curve.CupProduct
import Canon.Lemmas.MicrolocalSheaf.Derived.Plus
import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Tests of cup products with classes of degree zero

In degree zero both cup products are the product of sections, and they agree. The cup product
with the unit class is bijective in every degree on both sides, and it is additive in the class
and commutes with morphisms of the other factor.
-/

namespace AlgebraicGeometry.Scheme.Modules.CupProductSanity

open CategoryTheory Limits Opposite TensorProduct

universe w w' u

noncomputable section

variable {X : Scheme.{u}} {A : CommRingCat.{u}} (f : X ⟶ Spec A)
  [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]

/-- The class of a global section. -/
def sectionClass {E : X.Modules} (s : Γ(E, ⊤)) : cohomologyModule f E 0 :=
  cohomologyZeroEquiv f E (s : (sectionsFunctor f).obj E)

theorem zeroClassSection_sectionClass {E : X.Modules} (s : Γ(E, ⊤)) :
    zeroClassSection f (sectionClass f s) = s :=
  (cohomologyZeroEquiv f E).symm_apply_apply s

theorem sectionClass_zeroClassSection {E : X.Modules} (a : cohomologyModule f E 0) :
    sectionClass f (zeroClassSection f a) = a :=
  (cohomologyZeroEquiv f E).apply_symm_apply a

/-- The product of two global sections in the tensor product. -/
abbrev sectionProduct {E F : X.Modules} (s : Γ(E, ⊤)) (t : Γ(F, ⊤)) : Γ(tensorObj E F, ⊤) :=
  (toTensorObj E F).app (op ⊤)
    ((s : E.val.obj (op ⊤)) ⊗ₜ[X.presheaf.obj (op ⊤)] (t : F.val.obj (op ⊤)))

omit [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)] in
theorem globalSection_top {E : X.Modules} (s : Γ(E, ⊤)) :
    (globalSection s).val (op ⊤) = s := by
  change E.presheaf.map (homOfLE le_top).op s = s
  rw [show (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op = 𝟙 _ from rfl, CategoryTheory.Functor.map_id]
  rfl

theorem cohomologyFunctor_map_cohomologyZeroEquiv {F G : X.Modules} (φ : F ⟶ G)
    (t : (sectionsFunctor f).obj F) :
    ((cohomologyFunctor f 0).map φ).hom (cohomologyZeroEquiv f F t) =
      cohomologyZeroEquiv f G ((sectionsFunctor f).map φ t) :=
  (ConcreteCategory.congr_hom ((cohomologyZeroIso f).hom.naturality φ) t).symm

theorem cohomologyFunctor_map_sectionClass {F G : X.Modules} (φ : F ⟶ G) (t : Γ(F, ⊤)) :
    ((cohomologyFunctor f 0).map φ).hom (sectionClass f t) = sectionClass f (φ.app ⊤ t) :=
  cohomologyFunctor_map_cohomologyZeroEquiv f φ t

/-- In degree zero the left cup product is the product of sections. -/
theorem cupLeft_zero {E F : X.Modules} (s : Γ(E, ⊤)) (t : Γ(F, ⊤)) :
    cupLeft f (sectionClass f s) F 0 (sectionClass f t) = sectionClass f (sectionProduct s t) := by
  refine (cohomologyFunctor_map_sectionClass f _ t).trans (congrArg _ ?_)
  rw [zeroClassSection_sectionClass]
  change (toTensorObj E F).app (op ⊤) (_ ⊗ₜ[X.presheaf.obj (op ⊤)] _) = _
  rw [globalSection_top]

/-- In degree zero the right cup product is the product of sections. -/
theorem cupRight_zero {E F : X.Modules} (t : Γ(F, ⊤)) (s : Γ(E, ⊤)) :
    cupRight f F (sectionClass f s) 0 (sectionClass f t) = sectionClass f (sectionProduct t s) := by
  refine (cohomologyFunctor_map_sectionClass f _ t).trans (congrArg _ ?_)
  rw [zeroClassSection_sectionClass]
  change (toTensorObj F E).app (op ⊤) (_ ⊗ₜ[X.presheaf.obj (op ⊤)] _) = _
  rw [globalSection_top]

/-- The two cup products of classes of degree zero agree. -/
theorem cupLeft_eq_cupRight {E F : X.Modules} (a : cohomologyModule f E 0) (b : cohomologyModule f F 0) :
    cupLeft f a F 0 b = cupRight f E b 0 a := by
  rw [← sectionClass_zeroClassSection f a, ← sectionClass_zeroClassSection f b, cupLeft_zero,
    cupRight_zero]

/-- In degree zero the cup product is additive in the class. -/
theorem cupLeft_zero_add {E F : X.Modules} (a a' : cohomologyModule f E 0)
    (b : cohomologyModule f F 0) :
    cupLeft f (a + a') F 0 b = cupLeft f a F 0 b + cupLeft f a' F 0 b := by
  rw [cupLeft_eq_cupRight, cupLeft_eq_cupRight, cupLeft_eq_cupRight]
  exact map_add (cupRight f E b 0) a a'

/-- The functor has the cohomology modules as values. -/
theorem cohomologyFunctor_obj (F : X.Modules) (i : ℤ) :
    (cohomologyFunctor f i).obj F = cohomologyModule f F i :=
  rfl

/-- `Hⁱ(X, F)` vanishes for negative `i`. -/
theorem isZero_cohomologyFunctor_neg (F : X.Modules) (i : ℤ) (hi : i < 0) :
    IsZero ((cohomologyFunctor f i).obj F) :=
  (sectionsFunctor f).isZero_homology_rightDerivedFunctorPlus_single F i hi

/-- A morphism of sheaves acts on `H⁰` by its action on global sections. -/
theorem cohomologyFunctor_map_app {F G : X.Modules} (φ : F ⟶ G) (t : Γ(F, ⊤)) :
    zeroClassSection f (((cohomologyFunctor f 0).map φ).hom (sectionClass f t)) = φ.app ⊤ t := by
  rw [cohomologyFunctor_map_sectionClass, zeroClassSection_sectionClass]

/-- The global function `1`. -/
abbrev unitGlobalSection (X : Scheme.{u}) : Γ(SheafOfModules.unit X.ringCatSheaf, ⊤) :=
  (1 : Γ(X, ⊤))

omit [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)] in
theorem isIso_toTensorObj_comp {E F G : X.Modules} (φ : G.val ⟶ MonoidalCategory.tensorObj
      (C := _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ _)) E.val F.val) [IsIso φ] :
    IsIso (C := X.Modules) (X := G) (Y := tensorObj E F)
      (SheafOfModules.Hom.mk (φ ≫ toTensorObj E F)) := by
  let adj := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 X.ringCatSheaf.obj)
  have hF : IsIso (adj.unit.app G.val) := by
    have h := adj.right_triangle_components G
    have : IsIso adj.counit := inferInstanceAs
      (IsIso (PresheafOfModules.sheafificationAdjunction.{u} (𝟙 X.ringCatSheaf.obj)).counit)
    have h1 : IsIso ((SheafOfModules.forget X.ringCatSheaf ⋙ PresheafOfModules.restrictScalars
        (𝟙 X.ringCatSheaf.obj)).map (adj.counit.app G)) :=
      @Functor.map_isIso _ _ _ _ _ _ _ (adj.counit.app G)
        (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ adj.counit this G)
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h1 (h.symm ▸ IsIso.id _)
  have : IsIso (φ ≫ toTensorObj E F) := by
    have e : φ ≫ adj.unit.app _ = adj.unit.app G.val ≫ _ := adj.unit.naturality φ
    change IsIso (φ ≫ adj.unit.app _)
    rw [e]
    exact IsIso.comp_isIso' hF (Functor.map_isIso _ φ)
  exact @Functor.FullyFaithful.isIso_of_isIso_map _ _ _ _ _
    (SheafOfModules.fullyFaithfulForget.{u} X.ringCatSheaf) _ _ _ this

omit [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)] in
theorem sectionTensor_one {C : Type*} [Category* C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
    (N : _root_.PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat))
    (s : (PresheafOfModules.unit (R ⋙ forget₂ _ RingCat)).sections)
    (hs : ∀ U, s.val U = (1 : R.obj U)) :
    PresheafOfModules.sectionTensor s N = (MonoidalCategory.leftUnitor N).inv := by
  ext U t
  exact congrArg (fun m : (PresheafOfModules.unit (R ⋙ forget₂ _ RingCat)).obj U =>
    m ⊗ₜ[R.obj U] (t : N.obj U)) (hs U)

/-- Cup product with the class of `1` is bijective in every degree. -/
theorem cupLeft_unit_bijective (F : X.Modules) (i : ℤ) :
    Function.Bijective (cupLeft f (sectionClass f (unitGlobalSection X)) F i) := by
  let φ := PresheafOfModules.sectionTensor (R := X.presheaf) (globalSection (unitGlobalSection X)) F.val
  have e : φ = (MonoidalCategory.leftUnitor
      (C := _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ _)) F.val).inv := by
    exact sectionTensor_one F.val _ fun U =>
      map_one (X.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op).hom
  have : IsIso (sectionTensor (unitGlobalSection X) F) := @isIso_toTensorObj_comp _ _ _ _ φ
    (e.symm ▸ (MonoidalCategory.leftUnitor
      (C := _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ _)) F.val).isIso_inv)
  have h : Function.Bijective ((cohomologyFunctor f i).map (sectionTensor (unitGlobalSection X) F)).hom :=
    ConcreteCategory.bijective_of_isIso ((cohomologyFunctor f i).map _)
  exact (congrArg (fun s : Γ(SheafOfModules.unit X.ringCatSheaf, ⊤) =>
    Function.Bijective ((cohomologyFunctor f i).map (sectionTensor s F)).hom)
      (zeroClassSection_sectionClass f (unitGlobalSection X))).mpr h

/-- Cup product with the class of `1` is the identity in every degree, through the canonical
`F ≅ O ⊗ F`: no sign occurs. -/
theorem cupLeft_unit_eq (F : X.Modules) (i : ℤ) :
    cupLeft f (sectionClass f (unitGlobalSection X)) F i =
      ((cohomologyFunctor f i).map (SheafOfModules.Hom.mk
        ((MonoidalCategory.leftUnitor
          (C := _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ _)) F.val).inv ≫
          toTensorObj (SheafOfModules.unit X.ringCatSheaf) F) :
        F ⟶ tensorObj (SheafOfModules.unit X.ringCatSheaf) F)).hom := by
  have e : PresheafOfModules.sectionTensor (R := X.presheaf)
      (globalSection (unitGlobalSection X)) F.val = (MonoidalCategory.leftUnitor
      (C := _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ _)) F.val).inv :=
    sectionTensor_one F.val _ fun U =>
      map_one (X.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op).hom
  rw [← e]
  exact congrArg (fun s : Γ(SheafOfModules.unit X.ringCatSheaf, ⊤) =>
    ((cohomologyFunctor f i).map (sectionTensor s F)).hom)
      (zeroClassSection_sectionClass f (unitGlobalSection X))

omit [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)] in
theorem tensorSection_one {C : Type*} [Category* C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
    (N : _root_.PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat))
    (s : (PresheafOfModules.unit (R ⋙ forget₂ _ RingCat)).sections)
    (hs : ∀ U, s.val U = (1 : R.obj U)) :
    PresheafOfModules.tensorSection N s = (MonoidalCategory.rightUnitor N).inv := by
  ext U t
  exact congrArg (fun m : (PresheafOfModules.unit (R ⋙ forget₂ _ RingCat)).obj U =>
    (t : N.obj U) ⊗ₜ[R.obj U] m) (hs U)

/-- On the right, too, cup product with the class of `1` is bijective in every degree. -/
theorem cupRight_unit_bijective (F : X.Modules) (i : ℤ) :
    Function.Bijective (cupRight f F (sectionClass f (unitGlobalSection X)) i) := by
  let φ := PresheafOfModules.tensorSection (R := X.presheaf) F.val (globalSection (unitGlobalSection X))
  have e : φ = (MonoidalCategory.rightUnitor
      (C := _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ _)) F.val).inv := by
    exact tensorSection_one F.val _ fun U =>
      map_one (X.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op).hom
  have : IsIso (tensorSection F (unitGlobalSection X)) := @isIso_toTensorObj_comp _ _ _ _ φ
    (e.symm ▸ (MonoidalCategory.rightUnitor
      (C := _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ _)) F.val).isIso_inv)
  have h : Function.Bijective ((cohomologyFunctor f i).map (tensorSection F (unitGlobalSection X))).hom :=
    ConcreteCategory.bijective_of_isIso ((cohomologyFunctor f i).map _)
  exact (congrArg (fun s : Γ(SheafOfModules.unit X.ringCatSheaf, ⊤) =>
    Function.Bijective ((cohomologyFunctor f i).map (tensorSection F s)).hom)
      (zeroClassSection_sectionClass f (unitGlobalSection X))).mpr h

/-- On the right, too, cup product with the class of `1` is the identity in every degree, through
the canonical `F ≅ F ⊗ O`: no sign occurs. -/
theorem cupRight_unit_eq (F : X.Modules) (i : ℤ) :
    cupRight f F (sectionClass f (unitGlobalSection X)) i =
      ((cohomologyFunctor f i).map (SheafOfModules.Hom.mk
        ((MonoidalCategory.rightUnitor
          (C := _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ _)) F.val).inv ≫
          toTensorObj F (SheafOfModules.unit X.ringCatSheaf)) :
        F ⟶ tensorObj F (SheafOfModules.unit X.ringCatSheaf))).hom := by
  have e : PresheafOfModules.tensorSection (R := X.presheaf) F.val
      (globalSection (unitGlobalSection X)) = (MonoidalCategory.rightUnitor
      (C := _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ _)) F.val).inv :=
    tensorSection_one F.val _ fun U =>
      map_one (X.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op).hom
  rw [← e]
  exact congrArg (fun s : Γ(SheafOfModules.unit X.ringCatSheaf, ⊤) =>
    ((cohomologyFunctor f i).map (tensorSection F s)).hom)
      (zeroClassSection_sectionClass f (unitGlobalSection X))

instance additive_cohomologyFunctor (i : ℤ) : (cohomologyFunctor f i).Additive := by
  have : (derivedSections f).Additive := by
    have : (DerivedCategory.Plus.modelFunctor X.Modules).Additive := by
      unfold DerivedCategory.Plus.modelFunctor
      infer_instance
    have : ((DerivedCategory.Plus.modelFunctor X.Modules) ⋙ derivedSections f).Additive :=
      Functor.additive_of_iso (Functor.rightDerivedModelIso (sectionsFunctor f)).symm
    exact Functor.additive_of_full_essSurj_comp (DerivedCategory.Plus.modelFunctor X.Modules) _
  unfold cohomologyFunctor
  infer_instance

omit [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)] in
theorem globalSection_add_val {E : X.Modules} (s s' : Γ(E, ⊤)) (U : X.Opensᵒᵖ) :
    (globalSection (s + s')).val U = (globalSection s).val U + (globalSection s').val U :=
  map_add (E.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op).hom s s'

omit [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)] in
theorem sectionTensor_val_add {C : Type*} [Category* C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
    {M N : _root_.PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat)} (s s' s'' : M.sections)
    (h : ∀ U, s''.val U = s.val U + s'.val U) :
    PresheafOfModules.sectionTensor s'' N =
      PresheafOfModules.sectionTensor s N + PresheafOfModules.sectionTensor s' N := by
  ext U t
  exact (congrArg (fun m : M.obj U => m ⊗ₜ[R.obj U] (t : N.obj U)) (h U)).trans
    (TensorProduct.add_tmul _ _ _)

omit [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)] in
theorem tensorSection_val_add {C : Type*} [Category* C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
    {M N : _root_.PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat)} (s s' s'' : M.sections)
    (h : ∀ U, s''.val U = s.val U + s'.val U) :
    PresheafOfModules.tensorSection N s'' =
      PresheafOfModules.tensorSection N s + PresheafOfModules.tensorSection N s' := by
  ext U t
  exact (congrArg (fun m : M.obj U => (t : N.obj U) ⊗ₜ[R.obj U] m) (h U)).trans
    (TensorProduct.tmul_add _ _ _)

omit [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)] in
theorem sectionTensor_add {E : X.Modules} (s s' : Γ(E, ⊤)) (F : X.Modules) :
    sectionTensor (s + s') F = sectionTensor s F + sectionTensor s' F :=
  SheafOfModules.hom_ext ((congrArg (· ≫ toTensorObj E F)
    (sectionTensor_val_add (R := X.presheaf) (N := F.val) _ _ _ (globalSection_add_val s s'))).trans
      (Preadditive.add_comp _ _ _ _ _ _))

omit [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)] in
theorem tensorSection_add {E : X.Modules} (F : X.Modules) (s s' : Γ(E, ⊤)) :
    tensorSection F (s + s') = tensorSection F s + tensorSection F s' :=
  SheafOfModules.hom_ext ((congrArg (· ≫ toTensorObj F E)
    (tensorSection_val_add (R := X.presheaf) (N := F.val) _ _ _ (globalSection_add_val s s'))).trans
      (Preadditive.add_comp _ _ _ _ _ _))

/-- The cup product is additive in the class of degree zero. -/
theorem cupLeft_add {E : X.Modules} (a a' : cohomologyModule f E 0) (F : X.Modules) (i : ℤ) :
    cupLeft f (a + a') F i = cupLeft f a F i + cupLeft f a' F i := by
  have h : zeroClassSection f (a + a') = zeroClassSection f a + zeroClassSection f a' :=
    map_add (cohomologyZeroEquiv f E).symm a a'
  exact (congrArg (fun s => ((cohomologyFunctor f i).map (sectionTensor s F)).hom) h).trans
    ((congrArg (fun φ => ((cohomologyFunctor f i).map φ).hom) (sectionTensor_add _ _ F)).trans
      (congrArg ModuleCat.Hom.hom (Functor.map_add _)))

/-- The right cup product is additive in the class of degree zero. -/
theorem cupRight_add {E : X.Modules} (F : X.Modules) (a a' : cohomologyModule f E 0) (i : ℤ) :
    cupRight f F (a + a') i = cupRight f F a i + cupRight f F a' i := by
  have h : zeroClassSection f (a + a') = zeroClassSection f a + zeroClassSection f a' :=
    map_add (cohomologyZeroEquiv f E).symm a a'
  exact (congrArg (fun s => ((cohomologyFunctor f i).map (tensorSection F s)).hom) h).trans
    ((congrArg (fun φ => ((cohomologyFunctor f i).map φ).hom) (tensorSection_add F _ _)).trans
      (congrArg ModuleCat.Hom.hom (Functor.map_add _)))

/-- Tensoring a morphism on the left with `E`. -/
abbrev tensorLeftMap (E : X.Modules) {F G : X.Modules} (φ : F ⟶ G) :
    tensorObj E F ⟶ tensorObj E G :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
    (MonoidalCategory.whiskerLeft
      (C := _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ _)) E.val φ.val)

/-- Cup product with a class of `E` commutes with maps of the other factor. -/
theorem cupLeft_naturality {E F G : X.Modules} (a : cohomologyModule f E 0) (φ : F ⟶ G) (i : ℤ)
    (b : cohomologyModule f F i) :
    cupLeft f a G i ((cohomologyFunctor f i).map φ b) =
      (cohomologyFunctor f i).map (tensorLeftMap E φ) (cupLeft f a F i b) := by
  have h : φ ≫ sectionTensor (zeroClassSection f a) G =
      sectionTensor (zeroClassSection f a) F ≫ tensorLeftMap E φ := by
    apply SheafOfModules.hom_ext
    let adj := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 X.ringCatSheaf.obj)
    let s := globalSection (zeroClassSection f a)
    let w := MonoidalCategory.whiskerLeft
      (C := _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ _)) E.val φ.val
    have e : φ.val ≫ PresheafOfModules.sectionTensor (R := X.presheaf) s G.val =
        PresheafOfModules.sectionTensor (R := X.presheaf) s F.val ≫ w := by
      ext U t
      rfl
    change φ.val ≫ _ ≫ adj.unit.app _ = (_ ≫ adj.unit.app _) ≫ _
    have n := adj.unit.naturality w
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ adj.unit.app _) e)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) n).trans (Category.assoc _ _ _).symm))
  exact ConcreteCategory.congr_hom (((cohomologyFunctor f i).map_comp φ _).symm.trans
    ((congrArg (cohomologyFunctor f i).map h).trans ((cohomologyFunctor f i).map_comp _ _))) b

/-- Tensoring a morphism on the right with `E`. -/
abbrev tensorRightMap {F G : X.Modules} (φ : F ⟶ G) (E : X.Modules) :
    tensorObj F E ⟶ tensorObj G E :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
    (MonoidalCategory.whiskerRight
      (C := _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ _)) φ.val E.val)

/-- The right cup product with a class of `E` commutes with maps of the other factor. -/
theorem cupRight_naturality {E F G : X.Modules} (a : cohomologyModule f E 0) (φ : F ⟶ G) (i : ℤ)
    (b : cohomologyModule f F i) :
    cupRight f G a i ((cohomologyFunctor f i).map φ b) =
      (cohomologyFunctor f i).map (tensorRightMap φ E) (cupRight f F a i b) := by
  have h : φ ≫ tensorSection G (zeroClassSection f a) =
      tensorSection F (zeroClassSection f a) ≫ tensorRightMap φ E := by
    apply SheafOfModules.hom_ext
    let adj := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 X.ringCatSheaf.obj)
    let s := globalSection (zeroClassSection f a)
    let w := MonoidalCategory.whiskerRight
      (C := _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ _)) φ.val E.val
    have e : φ.val ≫ PresheafOfModules.tensorSection (R := X.presheaf) G.val s =
        PresheafOfModules.tensorSection (R := X.presheaf) F.val s ≫ w := by
      ext U t
      rfl
    change φ.val ≫ _ ≫ adj.unit.app _ = (_ ≫ adj.unit.app _) ≫ _
    have n := adj.unit.naturality w
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ adj.unit.app _) e)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) n).trans (Category.assoc _ _ _).symm))
  exact ConcreteCategory.congr_hom (((cohomologyFunctor f i).map_comp φ _).symm.trans
    ((congrArg (cohomologyFunctor f i).map h).trans ((cohomologyFunctor f i).map_comp _ _))) b

/-- On `Spec ℚ` the module `H⁰` of the structure sheaf is not zero. -/
theorem cohomologyFunctor_obj_unit_ne_zero :
    letI := HasDerivedCategory.standard (Spec (CommRingCat.of ℚ)).Modules
    letI := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    ¬ IsZero ((cohomologyFunctor (𝟙 (Spec (CommRingCat.of ℚ))) 0).obj (SheafOfModules.unit _)) := by
  let := HasDerivedCategory.standard (Spec (CommRingCat.of ℚ)).Modules
  let := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  intro h
  have := ModuleCat.subsingleton_of_isZero h
  have h0 : sectionClass (𝟙 _) (unitGlobalSection (Spec (CommRingCat.of ℚ))) = 0 :=
    Subsingleton.elim (α := (cohomologyFunctor (𝟙 (Spec (CommRingCat.of ℚ))) 0).obj
      (SheafOfModules.unit _)) _ _
  have h1 : unitGlobalSection (Spec (CommRingCat.of ℚ)) = 0 := by
    rw [← zeroClassSection_sectionClass (𝟙 _) (unitGlobalSection _), h0]
    exact LinearEquiv.map_zero _
  have h2 : (Scheme.ΓSpecIso (CommRingCat.of ℚ)).hom (1 : Γ(Spec (CommRingCat.of ℚ), ⊤)) =
      (Scheme.ΓSpecIso (CommRingCat.of ℚ)).hom 0 :=
    congrArg _ h1
  exact one_ne_zero (((map_one _).symm.trans h2).trans (map_zero _))

/-- On `Spec ℚ` the cup product of the unit classes is non-zero. -/
theorem cupLeft_unit_ne_zero :
    letI := HasDerivedCategory.standard (Spec (CommRingCat.of ℚ)).Modules
    letI := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    cupLeft (𝟙 (Spec (CommRingCat.of ℚ)))
      (cohomologyZeroEquiv (𝟙 _) (SheafOfModules.unit _) (1 : Γ(Spec (CommRingCat.of ℚ), ⊤)))
      (SheafOfModules.unit _) 0
      (cohomologyZeroEquiv (𝟙 _) (SheafOfModules.unit _) (1 : Γ(Spec (CommRingCat.of ℚ), ⊤))) ≠ 0 := by
  let := HasDerivedCategory.standard (Spec (CommRingCat.of ℚ)).Modules
  let := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  intro h
  have h0 := (cupLeft_unit_bijective (𝟙 (Spec (CommRingCat.of ℚ)))
    (SheafOfModules.unit _) 0).1 (h.trans (map_zero _).symm)
  have h1 : unitGlobalSection (Spec (CommRingCat.of ℚ)) = 0 := by
    refine ((zeroClassSection_sectionClass (𝟙 _) _).symm.trans
      (congrArg (zeroClassSection (𝟙 _)) h0)).trans ?_
    exact LinearEquiv.map_zero _
  have h2 : (Scheme.ΓSpecIso (CommRingCat.of ℚ)).hom (1 : Γ(Spec (CommRingCat.of ℚ), ⊤)) =
      (Scheme.ΓSpecIso (CommRingCat.of ℚ)).hom 0 :=
    congrArg _ h1
  exact one_ne_zero (((map_one _).symm.trans h2).trans (map_zero _))

/-- On `Spec ℚ` the left and right cup products of the unit classes agree. -/
theorem cupLeft_eq_cupRight_unit :
    letI := HasDerivedCategory.standard (Spec (CommRingCat.of ℚ)).Modules
    letI := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    cupLeft (𝟙 (Spec (CommRingCat.of ℚ)))
      (cohomologyZeroEquiv (𝟙 _) (SheafOfModules.unit _) (1 : Γ(Spec (CommRingCat.of ℚ), ⊤)))
      (SheafOfModules.unit _) 0
      (cohomologyZeroEquiv (𝟙 _) (SheafOfModules.unit _) (1 : Γ(Spec (CommRingCat.of ℚ), ⊤))) =
    cupRight (𝟙 (Spec (CommRingCat.of ℚ))) (SheafOfModules.unit _)
      (cohomologyZeroEquiv (𝟙 _) (SheafOfModules.unit _) (1 : Γ(Spec (CommRingCat.of ℚ), ⊤))) 0
      (cohomologyZeroEquiv (𝟙 _) (SheafOfModules.unit _) (1 : Γ(Spec (CommRingCat.of ℚ), ⊤))) := by
  let := HasDerivedCategory.standard (Spec (CommRingCat.of ℚ)).Modules
  let := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  exact cupLeft_eq_cupRight _ _ _

/-- On `Spec ℚ` the structure sheaf has no cohomology in degree `-1`. -/
theorem isZero_cohomologyFunctor_unit_neg_one :
    letI := HasDerivedCategory.standard (Spec (CommRingCat.of ℚ)).Modules
    letI := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    IsZero ((cohomologyFunctor (𝟙 (Spec (CommRingCat.of ℚ))) (-1)).obj
      (SheafOfModules.unit _)) := by
  let := HasDerivedCategory.standard (Spec (CommRingCat.of ℚ)).Modules
  let := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  exact isZero_cohomologyFunctor_neg _ _ _ (by norm_num)

end

end AlgebraicGeometry.Scheme.Modules.CupProductSanity
