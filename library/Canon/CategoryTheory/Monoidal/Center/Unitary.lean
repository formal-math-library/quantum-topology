import Canon.CategoryTheory.Monoidal.Fusion.Braided
import Canon.CategoryTheory.Dagger.Pivotal
import Canon.CategoryTheory.Monoidal.Center.Rigid
import Canon.CategoryTheory.Monoidal.Ribbon.Coend
import Canon.CategoryTheory.Linear.LinearTensor
import Canon.Lemmas.CategoryTheory.MatMonoidal.Braided
import Mathlib.CategoryTheory.Endofunctor.Algebra
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.FieldTheory.IsAlgClosed.Basic

noncomputable section

universe w v v' u u'

namespace CategoryTheory

open MonoidalCategory Limits PivotalCategory
open scoped TensorProduct

/-- A *semisimple subcategory*: a class of objects closed under direct sums and retractions,
hence replete.
Convention: the ambient category is not assumed semisimple; where it is, retracts are the subobjects and this is Müger's notion.
See more: Müger, From subfactors to categories and topology II, §2.1, p. 5, prose.
Catalogue: qt-def-semisimple-subcategory. -/
structure ObjectProperty.IsSemisimpleSubcategory {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] (P : ObjectProperty C) : Prop where
  /-- Closed under retractions. -/
  isStableUnderRetracts : P.IsStableUnderRetracts
  /-- Closed under direct sums. -/
  prop_biprod {X Y : C} [HasBinaryBiproduct X Y] : P X → P Y → P (X ⊞ Y)

section Deligne

variable (k : Type w) [Field k] (K : Type u) [Category.{v} K] [Preadditive K] [Linear k K]
  (L : Type u') [Category.{v'} L] [Preadditive L] [Linear k L]

namespace LinearTensor

variable {k K L}

/-- The isomorphism `e ⊠ e'` of `K ⊗_F L` built from isomorphisms `e` in `K` and `e'` in `L`.
See more: Müger, From subfactors to categories and topology II, §2.1, p. 5-6, prose.
Catalogue: qt-con-deligne-tensor-product-of-abelian-categories. -/
def isoMk {X Y : LinearTensor k K L} (e : X.fst ≅ Y.fst) (e' : X.snd ≅ Y.snd) : X ≅ Y where
  hom := e.hom ⊗ₜ e'.hom
  inv := e.inv ⊗ₜ e'.inv
  hom_inv_id := by
    change compₗ X Y X (e.hom ⊗ₜ e'.hom) (e.inv ⊗ₜ e'.inv) = 𝟙 X.fst ⊗ₜ 𝟙 X.snd
    simp only [compₗ, TensorProduct.curry_apply, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, TensorProduct.tensorTensorTensorComm_tmul,
      TensorProduct.map_tmul, TensorProduct.lift.tmul, Linear.comp_apply, Linear.leftComp_apply,
      Iso.hom_inv_id]
  inv_hom_id := by
    change compₗ Y X Y (e.inv ⊗ₜ e'.inv) (e.hom ⊗ₜ e'.hom) = 𝟙 Y.fst ⊗ₜ 𝟙 Y.snd
    simp only [compₗ, TensorProduct.curry_apply, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, TensorProduct.tensorTensorTensorComm_tmul,
      TensorProduct.map_tmul, TensorProduct.lift.tmul, Linear.comp_apply, Linear.leftComp_apply,
      Iso.inv_hom_id]

section Monoidal

variable [MonoidalCategory K] [MonoidalPreadditive K] [MonoidalLinear k K]
  [MonoidalCategory L] [MonoidalPreadditive L] [MonoidalLinear k L]

/-- For monoidal `K`, `L`, the componentwise tensor product on `K ⊗_F L`:
`(X₁ ⊠ Y₁) ⊗ (X₂ ⊠ Y₂) = (X₁ ⊗ X₂) ⊠ (Y₁ ⊗ Y₂)`, `(f ⊗ g) ⊗ (f' ⊗ g') = (f ⊗ f') ⊗ (g ⊗ g')`.
See more: Müger, From subfactors to categories and topology II, §2.1, p. 5-6, prose.
Catalogue: qt-con-deligne-tensor-product-of-abelian-categories. -/
instance : MonoidalCategoryStruct (LinearTensor k K L) where
  tensorObj X Y := ⟨X.fst ⊗ Y.fst, X.snd ⊗ Y.snd⟩
  whiskerLeft X _ _ f :=
    TensorProduct.map ((tensorLeft X.fst).mapLinearMap k) ((tensorLeft X.snd).mapLinearMap k) f
  whiskerRight f Y :=
    TensorProduct.map ((tensorRight Y.fst).mapLinearMap k) ((tensorRight Y.snd).mapLinearMap k) f
  tensorUnit := ⟨𝟙_ K, 𝟙_ L⟩
  associator X Y Z := isoMk (α_ X.fst Y.fst Z.fst) (α_ X.snd Y.snd Z.snd)
  leftUnitor X := isoMk (λ_ X.fst) (λ_ X.snd)
  rightUnitor X := isoMk (ρ_ X.fst) (ρ_ X.snd)

omit [MonoidalCategory K] [MonoidalPreadditive K] [MonoidalLinear k K] [MonoidalCategory L]
  [MonoidalPreadditive L] [MonoidalLinear k L] in
/-- Composition in `K ⊗_F L` is `compₗ`.
See more: Müger, From subfactors to categories and topology II, §2.1, p. 5-6, prose.
Catalogue: qt-con-deligne-tensor-product-of-abelian-categories. -/
@[simp]
theorem comp_def {X Y Z : LinearTensor k K L} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g = compₗ X Y Z f g :=
  rfl

omit [MonoidalCategory K] [MonoidalPreadditive K] [MonoidalLinear k K] [MonoidalCategory L]
  [MonoidalPreadditive L] [MonoidalLinear k L] in
/-- The identity of `K ⊠ L` is `1_K ⊗ 1_L`.
See more: Müger, From subfactors to categories and topology II, §2.1, p. 5-6, prose.
Catalogue: qt-con-deligne-tensor-product-of-abelian-categories. -/
@[simp]
theorem id_def (X : LinearTensor k K L) : 𝟙 X = 𝟙 X.fst ⊗ₜ[k] 𝟙 X.snd :=
  rfl

/-- Left whiskering in `K ⊗_F L` is componentwise.
See more: Müger, From subfactors to categories and topology II, §2.1, p. 5-6, prose.
Catalogue: qt-con-deligne-tensor-product-of-abelian-categories. -/
@[simp]
theorem whiskerLeft_def (X : LinearTensor k K L) {Y Z : LinearTensor k K L} (f : Y ⟶ Z) :
    X ◁ f =
      TensorProduct.map ((tensorLeft X.fst).mapLinearMap k) ((tensorLeft X.snd).mapLinearMap k) f :=
  rfl

/-- Right whiskering in `K ⊗_F L` is componentwise.
See more: Müger, From subfactors to categories and topology II, §2.1, p. 5-6, prose.
Catalogue: qt-con-deligne-tensor-product-of-abelian-categories. -/
@[simp]
theorem whiskerRight_def {Y Z : LinearTensor k K L} (f : Y ⟶ Z) (X : LinearTensor k K L) :
    f ▷ X = TensorProduct.map ((tensorRight X.fst).mapLinearMap k)
      ((tensorRight X.snd).mapLinearMap k) f :=
  rfl

/-- The tensor product of morphisms of `K ⊗_F L` is `f ▷ X₂ ≫ Y₁ ◁ g`.
See more: Müger, From subfactors to categories and topology II, §2.1, p. 5-6, prose.
Catalogue: qt-con-deligne-tensor-product-of-abelian-categories. -/
@[simp]
theorem tensorHom_def' {X₁ Y₁ X₂ Y₂ : LinearTensor k K L} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    f ⊗ₘ g = f ▷ X₂ ≫ Y₁ ◁ g :=
  rfl

/-- The `K`-component of `(X₁ ⊠ Y₁) ⊗ (X₂ ⊠ Y₂)` is `X₁ ⊗ X₂`.
See more: Müger, From subfactors to categories and topology II, §2.1, p. 5-6, prose.
Catalogue: qt-con-deligne-tensor-product-of-abelian-categories. -/
@[simp]
theorem tensorObj_fst (X Y : LinearTensor k K L) : (X ⊗ Y).fst = X.fst ⊗ Y.fst :=
  rfl

/-- The `L`-component of `(X₁ ⊠ Y₁) ⊗ (X₂ ⊠ Y₂)` is `Y₁ ⊗ Y₂`.
See more: Müger, From subfactors to categories and topology II, §2.1, p. 5-6, prose.
Catalogue: qt-con-deligne-tensor-product-of-abelian-categories. -/
@[simp]
theorem tensorObj_snd (X Y : LinearTensor k K L) : (X ⊗ Y).snd = X.snd ⊗ Y.snd :=
  rfl

/-- The `K`-component of the unit of `K ⊗_F L` is `𝟙_ K`.
See more: Müger, From subfactors to categories and topology II, §2.1, p. 5-6, prose.
Catalogue: qt-con-deligne-tensor-product-of-abelian-categories. -/
@[simp]
theorem tensorUnit_fst : (𝟙_ (LinearTensor k K L)).fst = 𝟙_ K :=
  rfl

/-- The `L`-component of the unit of `K ⊗_F L` is `𝟙_ L`.
See more: Müger, From subfactors to categories and topology II, §2.1, p. 5-6, prose.
Catalogue: qt-con-deligne-tensor-product-of-abelian-categories. -/
@[simp]
theorem tensorUnit_snd : (𝟙_ (LinearTensor k K L)).snd = 𝟙_ L :=
  rfl

/-- The associator of `K ⊗_F L` is componentwise.
See more: Müger, From subfactors to categories and topology II, §2.1, p. 5-6, prose.
Catalogue: qt-con-deligne-tensor-product-of-abelian-categories. -/
@[simp]
theorem associator_hom_def (X Y Z : LinearTensor k K L) :
    (α_ X Y Z).hom = (α_ X.fst Y.fst Z.fst).hom ⊗ₜ[k] (α_ X.snd Y.snd Z.snd).hom :=
  rfl

/-- The inverse associator of `K ⊗_F L` is componentwise. -/
@[simp]
theorem associator_inv_def (X Y Z : LinearTensor k K L) :
    (α_ X Y Z).inv = (α_ X.fst Y.fst Z.fst).inv ⊗ₜ[k] (α_ X.snd Y.snd Z.snd).inv :=
  rfl

/-- The left unitor of `K ⊗_F L` is componentwise.
See more: Müger, From subfactors to categories and topology II, §2.1, p. 5-6, prose.
Catalogue: qt-con-deligne-tensor-product-of-abelian-categories. -/
@[simp]
theorem leftUnitor_hom_def (X : LinearTensor k K L) :
    (λ_ X).hom = (λ_ X.fst).hom ⊗ₜ[k] (λ_ X.snd).hom :=
  rfl

/-- The right unitor of `K ⊗_F L` is componentwise.
See more: Müger, From subfactors to categories and topology II, §2.1, p. 5-6, prose.
Catalogue: qt-con-deligne-tensor-product-of-abelian-categories. -/
@[simp]
theorem rightUnitor_hom_def (X : LinearTensor k K L) :
    (ρ_ X).hom = (ρ_ X.fst).hom ⊗ₜ[k] (ρ_ X.snd).hom :=
  rfl

/-- For monoidal `F`-linear `K`, `L`, `K ⊗_F L` is monoidal, componentwise.
See more: Müger, From subfactors to categories and topology II, §2.1, p. 5-6, prose.
Catalogue: qt-con-deligne-tensor-product-of-abelian-categories. -/
instance : MonoidalCategory (LinearTensor k K L) where
  tensorHom_def _ _ := rfl
  id_tensorHom_id X₁ X₂ := by
    simp only [tensorHom_def', whiskerLeft_def, whiskerRight_def, comp_def, id_def, tensorObj_fst,
      tensorObj_snd]
    simp only [compₗ, Functor.coe_mapLinearMap, curriedTensor_obj_map, Functor.flip_obj_map,
      curriedTensor_map_app, TensorProduct.map_tmul, id_whiskerRight, whiskerLeft_id,
      TensorProduct.curry_apply, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, TensorProduct.tensorTensorTensorComm_tmul,
      TensorProduct.lift.tmul, Linear.comp_apply, Linear.leftComp_apply]
    exact congrArg₂ _ (Category.id_comp _) (Category.id_comp _)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    simp only [tensorHom_def', whiskerLeft_def, whiskerRight_def, comp_def, tensorObj_fst,
      tensorObj_snd]
    induction f₁ using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf']
    | tmul a₁ b₁ =>
      induction f₂ using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf']
      | tmul a₂ b₂ =>
        induction g₁ using TensorProduct.induction_on with
        | zero => simp only [map_zero, LinearMap.zero_apply]
        | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf']
        | tmul c₁ d₁ =>
          induction g₂ using TensorProduct.induction_on with
          | zero => simp only [map_zero]
          | add f f' hf hf' => simp only [map_add, hf, hf']
          | tmul c₂ d₂ =>
            simp only [compₗ, Functor.coe_mapLinearMap, curriedTensor_obj_map,
              Functor.flip_obj_map, curriedTensor_map_app, TensorProduct.map_tmul,
              TensorProduct.curry_apply, LinearMap.coe_comp,
              LinearEquiv.coe_coe, Function.comp_apply, TensorProduct.tensorTensorTensorComm_tmul,
              TensorProduct.lift.tmul, Linear.comp_apply, Linear.leftComp_apply, Category.assoc,
              whisker_exchange_assoc, comp_whiskerRight, whiskerLeft_comp]
  whiskerLeft_id X Y := by
    simp only [whiskerLeft_def, id_def, tensorObj_fst, tensorObj_snd]
    simp only [Functor.coe_mapLinearMap, curriedTensor_obj_map, TensorProduct.map_tmul,
      whiskerLeft_id]
  id_whiskerRight X Y := by
    simp only [whiskerRight_def, id_def, tensorObj_fst, tensorObj_snd]
    simp only [Functor.coe_mapLinearMap, Functor.flip_obj_map, curriedTensor_map_app,
      TensorProduct.map_tmul, id_whiskerRight]
  associator_naturality f₁ f₂ f₃ := by
    simp only [tensorHom_def', whiskerLeft_def, whiskerRight_def, comp_def, associator_hom_def,
      tensorObj_fst, tensorObj_snd]
    induction f₁ using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf']
    | tmul a₁ b₁ =>
      induction f₂ using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf']
      | tmul a₂ b₂ =>
        induction f₃ using TensorProduct.induction_on with
        | zero => simp only [map_zero, LinearMap.zero_apply]
        | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf']
        | tmul a₃ b₃ =>
          simp only [compₗ, Functor.coe_mapLinearMap, curriedTensor_obj_map, Functor.flip_obj_map,
            curriedTensor_map_app, TensorProduct.map_tmul, TensorProduct.curry_apply,
            LinearMap.coe_comp, LinearEquiv.coe_coe,
            Function.comp_apply, TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.lift.tmul,
            Linear.comp_apply, Linear.leftComp_apply, comp_whiskerRight, whisker_assoc,
            tensor_whiskerLeft, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
            Category.comp_id, whiskerRight_tensor, whiskerLeft_comp, Iso.hom_inv_id_assoc]
  leftUnitor_naturality f := by
    simp only [whiskerLeft_def, comp_def, leftUnitor_hom_def, tensorObj_fst, tensorObj_snd,
      tensorUnit_fst, tensorUnit_snd]
    induction f using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf']
    | tmul a b =>
      simp only [compₗ, Functor.coe_mapLinearMap, curriedTensor_obj_map, id_whiskerLeft,
        TensorProduct.map_tmul, TensorProduct.curry_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
        Function.comp_apply, TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.lift.tmul,
        Linear.comp_apply, Linear.leftComp_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rightUnitor_naturality f := by
    simp only [whiskerRight_def, comp_def, rightUnitor_hom_def, tensorObj_fst, tensorObj_snd,
      tensorUnit_fst, tensorUnit_snd]
    induction f using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf']
    | tmul a b =>
      simp only [compₗ, Functor.coe_mapLinearMap, Functor.flip_obj_map, curriedTensor_map_app,
        whiskerRight_id, TensorProduct.map_tmul, TensorProduct.curry_apply, LinearMap.coe_comp,
        LinearEquiv.coe_coe, Function.comp_apply, TensorProduct.tensorTensorTensorComm_tmul,
        TensorProduct.lift.tmul, Linear.comp_apply, Linear.leftComp_apply, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
  pentagon W X Y Z := by
    simp only [whiskerLeft_def, whiskerRight_def, comp_def, associator_hom_def, tensorObj_fst,
      tensorObj_snd]
    simp only [compₗ, Functor.coe_mapLinearMap, curriedTensor_obj_map, Functor.flip_obj_map,
      curriedTensor_map_app, TensorProduct.map_tmul, TensorProduct.curry_apply, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, TensorProduct.tensorTensorTensorComm_tmul,
      TensorProduct.lift.tmul, Linear.comp_apply, Linear.leftComp_apply, pentagon]
  triangle X Y := by
    simp only [whiskerLeft_def, whiskerRight_def, comp_def, associator_hom_def, leftUnitor_hom_def,
      rightUnitor_hom_def, tensorObj_fst, tensorObj_snd, tensorUnit_fst, tensorUnit_snd]
    simp only [compₗ, Functor.coe_mapLinearMap, curriedTensor_obj_map, Functor.flip_obj_map,
      curriedTensor_map_app, TensorProduct.map_tmul, TensorProduct.curry_apply, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, TensorProduct.tensorTensorTensorComm_tmul,
      TensorProduct.lift.tmul, Linear.comp_apply, Linear.leftComp_apply, triangle]

/-- The componentwise tensor product of `K ⊗_F L` is additive in each variable.
See more: Müger, From subfactors to categories and topology II, §2.1, p. 5-6, prose.
Catalogue: qt-con-deligne-tensor-product-of-abelian-categories. -/
instance : MonoidalPreadditive (LinearTensor k K L) where
  whiskerLeft_zero := map_zero _
  zero_whiskerRight := map_zero _
  whiskerLeft_add _ _ := map_add _ _ _
  add_whiskerRight _ _ := map_add _ _ _

/-- The componentwise tensor product of `K ⊗_F L` is `F`-linear in each variable.
See more: Müger, From subfactors to categories and topology II, §2.1, p. 5-6, prose.
Catalogue: qt-con-deligne-tensor-product-of-abelian-categories. -/
instance : MonoidalLinear k (LinearTensor k K L) where
  whiskerLeft_smul _ _ _ _ _ := LinearMap.map_smul _ _ _
  smul_whiskerRight _ _ _ _ _ := LinearMap.map_smul _ _ _

end Monoidal

section Braided

variable [MonoidalCategory K] [MonoidalPreadditive K] [MonoidalLinear k K] [BraidedCategory K]
  [MonoidalCategory L] [MonoidalPreadditive L] [MonoidalLinear k L] [BraidedCategory L]

/-- For braided `K` and `L` the category `K ⊗_F L` is braided, factor by factor: the braiding
of `K₁ ⊠ L₁` past `K₂ ⊠ L₂` is `c_{K₁,K₂} ⊗ c_{L₁,L₂}`.
This is not on Müger's page; it is the standard braiding of a product. -/
instance : BraidedCategory (LinearTensor k K L) where
  braiding X Y := isoMk (β_ X.fst Y.fst) (β_ X.snd Y.snd)
  braiding_naturality_right X {Y Z} f := by
    refine TensorProduct.induction_on (motive := fun f : Y ⟶ Z =>
      X ◁ f ≫ (isoMk (β_ X.fst Z.fst) (β_ X.snd Z.snd)).hom =
        (isoMk (β_ X.fst Y.fst) (β_ X.snd Y.snd)).hom ≫ f ▷ X) f ?_ ?_ ?_
    · simp
    · intro a b
      simp [isoMk, compₗ]
      exact congrArg₂ (· ⊗ₜ[k] ·) (BraidedCategory.braiding_naturality_right X.fst a)
        (BraidedCategory.braiding_naturality_right X.snd b)
    · intro a b ha hb
      simp only [comp_def, whiskerLeft_def, whiskerRight_def] at ha hb ⊢
      simp only [map_add, LinearMap.add_apply, ha, hb]
  braiding_naturality_left {X Y} f Z := by
    refine TensorProduct.induction_on (motive := fun f : X ⟶ Y =>
      f ▷ Z ≫ (isoMk (β_ Y.fst Z.fst) (β_ Y.snd Z.snd)).hom =
        (isoMk (β_ X.fst Z.fst) (β_ X.snd Z.snd)).hom ≫ Z ◁ f) f ?_ ?_ ?_
    · simp
    · intro a b
      simp [isoMk, compₗ]
      exact congrArg₂ (· ⊗ₜ[k] ·) (BraidedCategory.braiding_naturality_left a Z.fst)
        (BraidedCategory.braiding_naturality_left b Z.snd)
    · intro a b ha hb
      simp only [comp_def, whiskerLeft_def, whiskerRight_def] at ha hb ⊢
      simp only [map_add, LinearMap.add_apply, ha, hb]
  hexagon_forward X Y Z := by
    simp [isoMk, compₗ]
    rfl
  hexagon_reverse X Y Z := by
    simp [isoMk, compₗ]
    rfl

end Braided

end LinearTensor

/-- The product `K ⊠ L` of two linear categories over a field: the completion of their linear
product under finite direct sums, so an object is a finite family of pairs. The factors need
only be linear.

Convention: `K ⊠ L` by its object type; its morphisms (matrices over `Hom_K ⊗_F Hom_L`), matrix composition and linear structure are the `Category`, `Preadditive` and `Linear` instances of `Mat_` at this type; the tensor product and braiding, distributed over summands, are its monoidal and braided instances.

See more: muger-subfactors-categories-ii p.5
See more: muger-subfactors-categories-ii p.6
See more: muger-subfactors-categories-ii p.5 -/
abbrev DeligneTensor : Type _ := Mat_ (LinearTensor k K L)

namespace DeligneTensor

variable {k K L} [MonoidalCategory K] [MonoidalPreadditive K] [MonoidalLinear k K]
  [MonoidalCategory L] [MonoidalPreadditive L] [MonoidalLinear k L]

/-- For monoidal `K` and `L` the tensor product of `K ⊗_F L` extends to formal direct sums by
distribution over the summands: the product of two families is indexed by the pairs of their
indices, the product of two matrices is taken entry by entry, and the unit is the single
summand `1 ⊠ 1`. -/
instance monoidalCategory : MonoidalCategory (Mat_ (LinearTensor k K L)) :=
  Mat_.instMonoidalCategory_canon

/-- For braided `K` and `L` the product `K ⊠ L` is braided: the braiding of two families takes
the summand `(i, j)` to the summand `(j, i)` by the braiding of `K ⊗_F L`. -/
instance braidedCategory [BraidedCategory K] [BraidedCategory L] :
    BraidedCategory (Mat_ (LinearTensor k K L)) :=
  Mat_.instBraidedCategory_canon

end DeligneTensor

end Deligne

namespace Center

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The averaging map `E_{X,Y}(t) = (dim C)⁻¹ ∑ᵢ dᵢ · tr_{Xᵢ}(e_Y(Xᵢ) ∘ (t ⊗ 1) ∘ e_X(Xᵢ)⁻¹)` on
`Hom_C(X, Y)`, for a finite set `J` of simple representatives, `dᵢ = d(Xᵢ)`,
`dim C = ∑ᵢ dᵢ²`; `tr_{Xᵢ}` closes the `Xᵢ`-strand on the left.
See more: Müger, From subfactors to categories and topology II, Lemma 3.10 (construction).
Catalogue: qt-con-averaging-projection-e-x-y-onto-half-braiding-compatible-mor. -/
def averagingProjection [LeftRigidCategory C] [PivotalCategory C] [Preadditive C] (k : Type w)
    [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsNondegenerateSpherical C k] (J : Finset C) (_hJ : IsSimpleRepresentatives k (J : Set C))
    (X Y : Center C) : (X.1 ⟶ Y.1) →ₗ[k] (X.1 ⟶ Y.1) where
  toFun t := (∑ a ∈ J, unitScalar C k (leftDim a) ^ 2)⁻¹ • ∑ a ∈ J,
    unitScalar C k (leftDim a) • ((λ_ X.1).inv ≫ η_ (ᘁa) a ▷ X.1 ≫ (α_ _ _ _).hom ≫
      (ᘁa) ◁ ((X.2.β a).inv ≫ t ▷ a ≫ (Y.2.β a).hom) ≫ (α_ _ _ _).inv ≫
      ((ᘁa) ◁ (pivot a).hom ≫ ε_ (ᘁ(ᘁa)) (ᘁa)) ▷ Y.1 ≫ (λ_ Y.1).hom)
  map_add' t t' := by
    simp only [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add,
      MonoidalPreadditive.whiskerLeft_add, smul_add, Finset.sum_add_distrib]
  map_smul' c t := by
    simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
      MonoidalLinear.whiskerLeft_smul, RingHom.id_apply, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    ring

/-- The square-root condition `θ² = ν_X` on `(X, θ)`, `X ∈ Z₁(C)`, `θ ∈ End_{Z₁(C)}(X)`, for
any automorphism `ν` of the identity of `Z₁(C)`; auxiliary to `kasselTuraevProperty`.
See more: Müger, From subfactors to categories and topology II, §1, p. 4, prose (auxiliary; the
printed notion is Kassel–Turaev's `D(C)`).
Catalogue: qt-def-kassel-turaev-quantum-double-of-a-tensor-category. -/
def sqrtProperty (ν : 𝟭 (Center C) ≅ 𝟭 (Center C)) :
    ObjectProperty (Endofunctor.Algebra (𝟭 (Center C))) :=
  fun A => A.str ≫ A.str = ν.hom.app A.a

/-- The full subcategory on pairs `(X, θ)` with `θ² = ν_X`, for any `ν`; morphisms are morphisms
of `Z₁(C)` commuting with `θ`; auxiliary to `KasselTuraevDouble`.
See more: Müger, From subfactors to categories and topology II, §1, p. 4, prose (auxiliary; the
printed notion is Kassel–Turaev's `D(C)`).
Catalogue: qt-def-kassel-turaev-quantum-double-of-a-tensor-category. -/
abbrev SqrtDouble (ν : 𝟭 (Center C) ≅ 𝟭 (Center C)) : Type _ :=
  (sqrtProperty ν).FullSubcategory















variable (C) in
/-- Objects of `Z₁(C)` whose half-braidings `e_X(Y)` are all unitary.
See more: Müger, From subfactors to categories and topology II, Definition 6.1.
Catalogue: qt-def-unitary-drinfeld-double-of-a-tensor-category. -/
def unitary [DaggerCategory C] : ObjectProperty (Center C) :=
  fun X => ∀ Y : C, IsUnitary (X.2.β Y).hom

variable (C) in
/-- The unitary quantum double `Z₁*(C)`: the full subcategory of `Z₁(C)` on unitary half-braidings.
See more: Müger, From subfactors to categories and topology II, Definition 6.1.
Catalogue: qt-def-unitary-drinfeld-double-of-a-tensor-category. -/
abbrev Unitary [DaggerCategory C] : Type _ := (unitary C).FullSubcategory

variable (C) in
/-- `Ĩ : C̃ → Z₁(C)`, `X ↦ (X, c̃(X, ·))` with the reversed braiding `c̃(X, Y) = c(Y, X)⁻¹`.
See more: Müger, From subfactors to categories and topology II, §7, p. 44, prose.
Catalogue: qt-con-canonical-embedding-of-a-braided-category-into-its-drinfeld. -/
def ofReverseBraided [BraidedCategory C] : C ⥤ Center C :=
  @Center.ofBraided C _ _ (reverseBraiding C)

/-- `Ĩ : C̃ → Z₁(C)` is a (strict) monoidal functor: Mathlib's monoidal structure on
`Center.ofBraided` at the reversed braiding.
See more: Müger, From subfactors to categories and topology II, §7, p. 44, prose.
Catalogue: qt-con-canonical-embedding-of-a-braided-category-into-its-drinfeld. -/
instance [BraidedCategory C] : (Center.ofReverseBraided C).Monoidal :=
  @Center.instMonoidalOfBraided C _ _ (reverseBraiding C)

end Center

namespace BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
















/-- Subcategories `A`, `B` *commute*: `c(X,Y) ∘ c(Y,X) = id_{YX}` for `X ∈ A`, `Y ∈ B`.
See more: Müger, From subfactors to categories and topology II, Definition 7.2, first clause.
Catalogue: qt-def-commuting-centralizing-subcategories-of-a-braided-category. -/
def IsCommutingPair (P Q : ObjectProperty C) : Prop :=
  ∀ ⦃X Y : C⦄, P X → Q Y → (β_ Y X).hom ≫ (β_ X Y).hom = 𝟙 (Y ⊗ X)

/-- The relative commutant `C ∩ A′`: `X` with `c(X,Y) ∘ c(Y,X) = id_{YX}` for all `Y ∈ A`.
This is the literal form of Definition 7.2; Definition 2.6 writes the monodromy in the other
order, `c(Y,X) ∘ c(X,Y) = id_{XY}`, which is equivalent since a one-sided inverse of an
isomorphism is two-sided. The printed full subcategory is `(centralizer P).FullSubcategory`.
See more: Müger, From subfactors to categories and topology II, Definition 7.2, second clause.
See more: Müger, On the structure of modular categories, Definition 2.6.
Catalogue: qt-def-centralizer-relative-commutant-of-a-subcategory. -/
def centralizer (P : ObjectProperty C) : ObjectProperty C :=
  fun X => ∀ ⦃Y : C⦄, P Y → (β_ Y X).hom ≫ (β_ X Y).hom = 𝟙 (Y ⊗ X)

end BraidedCategory

end CategoryTheory
