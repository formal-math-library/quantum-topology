import Canon.CategoryTheory.Enriched.Ordinary.Basic
import Canon.CategoryTheory.Localization.HomotopicalCategory.LeftDeformation
import Canon.CategoryTheory.Localization.HomotopicalCategory.RightDeformation
import Mathlib.CategoryTheory.Localization.Bifunctor
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.ObjectProperty.Opposite

open CategoryTheory MonoidalCategory MonoidalClosed MonoidalLeftAction Opposite

namespace HomotopicalAlgebra

variable {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
def IsHomotopicalOn₂ (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂)
    (W₃ : MorphismProperty C₃) (F : C₁ ⥤ C₂ ⥤ C₃) (P₁ : ObjectProperty C₁)
    (P₂ : ObjectProperty C₂) : Prop :=
  ∀ ⦃X₁ Y₁ : C₁⦄ ⦃X₂ Y₂ : C₂⦄ (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂), P₁ X₁ → P₁ Y₁ → P₂ X₂ → P₂ Y₂ →
    W₁ f → W₂ g → W₃ ((F.map f).app X₂ ≫ (F.obj Y₁).map g)

variable [HomotopicalCategory C₁] [HomotopicalCategory C₂] [HomotopicalCategory C₃]
  {F : C₁ ⥤ C₂ ⥤ C₃} {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂} {H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁}

structure _root_.CategoryTheory.TwoVariableAdjunction.Deformation
    (_adj : TwoVariableAdjunction F G H) where
  leftDeformation₁ : LeftDeformation C₁
  cofibrantObjects₁ : ObjectProperty C₁
  isCofibrantObjects₁ : leftDeformation₁.IsCofibrantObjects cofibrantObjects₁
  leftDeformation₂ : LeftDeformation C₂
  cofibrantObjects₂ : ObjectProperty C₂
  isCofibrantObjects₂ : leftDeformation₂.IsCofibrantObjects cofibrantObjects₂
  rightDeformation : RightDeformation C₃
  fibrantObjects₃ : ObjectProperty C₃
  isFibrantObjects₃ : rightDeformation.IsFibrantObjects fibrantObjects₃
  isHomotopicalOn_left : IsHomotopicalOn₂ (weakEquivalences C₁) (weakEquivalences C₂)
    (weakEquivalences C₃) F cofibrantObjects₁ cofibrantObjects₂
  isHomotopicalOn_right₁ : IsHomotopicalOn₂ (weakEquivalences C₁).op (weakEquivalences C₃)
    (weakEquivalences C₂) G cofibrantObjects₁.op fibrantObjects₃
  isHomotopicalOn_right₂ : IsHomotopicalOn₂ (weakEquivalences C₂).op (weakEquivalences C₃)
    (weakEquivalences C₁) H cofibrantObjects₂.op fibrantObjects₃

def _root_.CategoryTheory.TwoVariableAdjunction.IsDeformable (adj : TwoVariableAdjunction F G H) :
    Prop := Nonempty adj.Deformation

class ClosedSymmetricMonoidalHomotopicalCategory (V : Type*) [Category* V] [MonoidalCategory V]
    [SymmetricCategory V] [MonoidalClosed V] [HomotopicalCategory V] where
  leftDeformation : LeftDeformation V
  cofibrantObjects : ObjectProperty V
  isCofibrantObjects : leftDeformation.IsCofibrantObjects cofibrantObjects
  rightDeformation : RightDeformation V
  fibrantObjects : ObjectProperty V
  isFibrantObjects : rightDeformation.IsFibrantObjects fibrantObjects
  isHomotopicalOn_tensor : IsHomotopicalOn₂ (weakEquivalences V) (weakEquivalences V)
    (weakEquivalences V) (curriedTensor V) cofibrantObjects cofibrantObjects
  isHomotopicalOn_internalHom : IsHomotopicalOn₂ (weakEquivalences V).op (weakEquivalences V)
    (weakEquivalences V) internalHom cofibrantObjects.op fibrantObjects
  tensor_cofibrant {X Y : V} : cofibrantObjects X → cofibrantObjects Y → cofibrantObjects (X ⊗ Y)
  weakEquivalence_unit_tensor {X : V} : cofibrantObjects X →
    weakEquivalences V (leftDeformation.ι.app (𝟙_ V) ▷ X ≫ (λ_ X).hom)
  internalHom_fibrant {X Y : V} : cofibrantObjects X → fibrantObjects Y →
    fibrantObjects ((ihom X).obj Y)
  weakEquivalence_unit_internalHom {X : V} : fibrantObjects X →
    weakEquivalences V ((unitNatIso.app X).hom ≫ (pre (leftDeformation.ι.app (𝟙_ V))).app X)

variable {V : Type*} [Category* V] [MonoidalCategory V] [SymmetricCategory V] [MonoidalClosed V]
  [HomotopicalCategory V] [ClosedSymmetricMonoidalHomotopicalCategory V]
open ClosedSymmetricMonoidalHomotopicalCategory renaming cofibrantObjects → cofibrantObjectsV,
  leftDeformation → leftDeformationV in
variable (V) in
class EnrichedHomotopicalCategory (M : Type*) [Category* M] [MonoidalLeftAction V M]
    [HomotopicalCategory M] where
  closedModule : ClosedModule V M
  leftDeformation : LeftDeformation M
  cofibrantObjects : ObjectProperty M
  isCofibrantObjects : leftDeformation.IsCofibrantObjects cofibrantObjects
  rightDeformation : RightDeformation M
  fibrantObjects : ObjectProperty M
  isFibrantObjects : rightDeformation.IsFibrantObjects fibrantObjects
  isHomotopicalOn_action : IsHomotopicalOn₂ (weakEquivalences V) (weakEquivalences M)
    (weakEquivalences M) (curriedAction V M) (cofibrantObjectsV (V := V)) cofibrantObjects
  isHomotopicalOn_cotensor : IsHomotopicalOn₂ (weakEquivalences V).op (weakEquivalences M)
    (weakEquivalences M) closedModule.cotensor (cofibrantObjectsV (V := V)).op fibrantObjects
  isHomotopicalOn_enrichedHom : IsHomotopicalOn₂ (weakEquivalences M).op (weakEquivalences M)
    (weakEquivalences V) closedModule.enrichedHom cofibrantObjects.op fibrantObjects
  action_cofibrant {v : V} {m : M} : cofibrantObjectsV v → cofibrantObjects m →
    cofibrantObjects (v ⊙ₗ m)
  weakEquivalence_unit_action {m : M} : cofibrantObjects m →
    weakEquivalences M ((leftDeformationV (V := V)).ι.app (𝟙_ V) ⊵ₗ m ≫ (λₗ m).hom)
  cotensor_fibrant {v : V} {m : M} : cofibrantObjectsV v → fibrantObjects m →
    fibrantObjects ((closedModule.cotensor.obj (op v)).obj m)
  weakEquivalence_unit_cotensor {m : M} : fibrantObjects m → weakEquivalences M
    ((closedModule.cotensor.map ((leftDeformationV (V := V)).ι.app (𝟙_ V)).op).app m)

open ClosedSymmetricMonoidalHomotopicalCategory Functor in
noncomputable def derivedTensor {D : Type*} [Category* D] (L : V ⥤ D)
    [L.IsLocalization (weakEquivalences V)] : D ⥤ D ⥤ D :=
  Localization.lift₂ (W₁ := weakEquivalences V) (W₂ := weakEquivalences V)
    ((((whiskeringLeft₂ D).obj (leftDeformation (V := V)).functor).obj
      (leftDeformation (V := V)).functor).obj (curriedTensor V ⋙ (whiskeringRight V V D).obj L))
    (fun _ _ fg hfg => by
      have hQ {X Y : V} (f : X ⟶ Y) (hf : weakEquivalences V f) :
          weakEquivalences V ((leftDeformation (V := V)).functor.map f) :=
        (MorphismProperty.HasTwoOutOfSixProperty.of_twoOutOfSix _ (leftDeformation.ι.app Y) (𝟙 _)
          (by rw [leftDeformation.ι.naturality]; exact MorphismProperty.comp_mem _ _ _
                (leftDeformation.weakEquivalence_ι_app X) hf)
          (by simpa only [id_obj, Category.comp_id] using
            leftDeformation.weakEquivalence_ι_app Y)).1
      have := Localization.inverts L (weakEquivalences V) _ (isHomotopicalOn_tensor _ _
        (isCofibrantObjects _) (isCofibrantObjects _) (isCofibrantObjects _) (isCofibrantObjects _)
        (hQ _ hfg.1) (hQ _ hfg.2))
      simpa only [uncurry_obj_obj, whiskeringLeft₂_obj_obj_obj_obj_obj, comp_obj,
        whiskeringRight_obj_obj, curriedTensor_obj_obj, uncurry_obj_map,
        whiskeringLeft₂_obj_obj_obj_map_app, Functor.comp_map, whiskeringRight_obj_map,
        whiskerRight_app, curriedTensor_map_app, whiskeringLeft₂_obj_obj_obj_obj_map,
        curriedTensor_obj_map, MorphismProperty.isomorphisms.iff, map_comp] using this) L L

open ClosedSymmetricMonoidalHomotopicalCategory Functor in
noncomputable def localizationLaxμ {D : Type*} [Category* D] (L : V ⥤ D)
    [L.IsLocalization (weakEquivalences V)] :
    (((whiskeringLeft₂ D).obj L).obj L).obj (derivedTensor L) ⟶
      curriedTensor V ⋙ (whiskeringRight V V D).obj L :=
  (@Localization.Lifting₂.iso _ _ _ _ _ _ _ _ _ _ L L (weakEquivalences V) (weakEquivalences V) _
    (derivedTensor L) (Localization.instLifting₂Lift₂ _ _ L L)).hom ≫
    (((whiskeringLeft₂ D).map (leftDeformation (V := V)).ι).app _).app _ ≫
      (((whiskeringLeft₂ D).obj (𝟭 V)).map (leftDeformation (V := V)).ι).app
        (curriedTensor V ⋙ (whiskeringRight V V D).obj L)

variable {M N : Type*} [Category* M] [Category* N] [MonoidalLeftAction V M]
  [MonoidalLeftAction V N] [HomotopicalCategory M] [HomotopicalCategory N]
  [EnrichedHomotopicalCategory V M] [EnrichedHomotopicalCategory V N]
open EnrichedHomotopicalCategory in
variable (V) in
structure _root_.CategoryTheory.Adjunction.IsEnrichedDeformable {F : M ⥤ N} {G : N ⥤ M}
    (_adj : F ⊣ G) [F.LeftLinear V] : Prop where
  map_weakEquivalence_left {X Y : M} (f : X ⟶ Y) : cofibrantObjects V X →
    cofibrantObjects V Y → weakEquivalences M f → weakEquivalences N (F.map f)
  map_weakEquivalence_right {X Y : N} (f : X ⟶ Y) : fibrantObjects V X →
    fibrantObjects V Y → weakEquivalences N f → weakEquivalences M (G.map f)
  preserves : (∀ X, cofibrantObjects V X → cofibrantObjects V (F.obj X)) ∨
    (∀ Y, fibrantObjects V Y → fibrantObjects V (G.obj Y))

end HomotopicalAlgebra
