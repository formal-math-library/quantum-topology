import Canon.CategoryTheory.Monoidal.Fusion.BrauerPicard.Bimodule
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Canon.CategoryTheory.Bicategory.Morita.Algebra
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.GradedObject.Single
import Mathlib.Analysis.Real.Cardinality

universe w v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ v₅ u₅ v₆ u₆

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction BimoduleAction
  Functor.LaxLeftLinear Functor.LaxRightLinear Limits Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BrauerPicardBimoduleSanity

attribute [local instance] CategoryTheory.GrFGModuleCat.instMonoidalCategory
  CategoryTheory.GrFGModuleCat.instRigidCategory

section Bimod

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

local instance tensorRightLeftLinear (Z : C) : (tensorRight Z).LeftLinear C where
  μₗ c X := (α_ c X Z).inv
  δₗ c X := (α_ c X Z).hom
  μₗ_naturality_left f X := by
    change f ▷ (X ⊗ Z) ≫ (α_ _ X Z).inv = (α_ _ X Z).inv ≫ (f ▷ X) ▷ Z
    monoidal
  μₗ_naturality_right c X X' f := by
    change c ◁ (f ▷ Z) ≫ (α_ c X' Z).inv = (α_ c X Z).inv ≫ (c ◁ f) ▷ Z
    monoidal
  μₗ_associativity c c' X := by
    change (α_ (c ⊗ c') X Z).inv ≫ (α_ c c' X).hom ▷ Z =
      (α_ c c' (X ⊗ Z)).hom ≫ c ◁ (α_ c' X Z).inv ≫ (α_ c (c' ⊗ X) Z).inv
    monoidal
  μₗ_unitality X := by
    change (λ_ (X ⊗ Z)).hom = (α_ (𝟙_ C) X Z).inv ≫ (λ_ X).hom ▷ Z
    monoidal
  δₗ_naturality_left f X := by
    change (f ▷ X) ▷ Z ≫ (α_ _ X Z).hom = (α_ _ X Z).hom ≫ f ▷ (X ⊗ Z)
    monoidal
  δₗ_naturality_right c X X' f := by
    change (c ◁ f) ▷ Z ≫ (α_ c X' Z).hom = (α_ c X Z).hom ≫ c ◁ (f ▷ Z)
    monoidal
  δₗ_associativity c c' X := by
    change (α_ (c ⊗ c') X Z).hom ≫ (α_ c c' (X ⊗ Z)).hom =
      (α_ c c' X).hom ▷ Z ≫ (α_ c (c' ⊗ X) Z).hom ≫ c ◁ (α_ c' X Z).hom
    monoidal
  δₗ_unitality_inv X := by
    change (λ_ (X ⊗ Z)).inv = (λ_ X).inv ▷ Z ≫ (α_ (𝟙_ C) X Z).hom
    monoidal
  μₗ_comp_δₗ c X := (α_ c X Z).inv_hom_id
  δₗ_comp_μₗ c X := (α_ c X Z).hom_inv_id

local instance tensorRightRightLinear (Z : C) : (tensorRight Z).RightLinear C where
  μᵣ X d := (α_ X Z d).hom ≫ X ◁ (β_ Z d).hom ≫ (α_ X d Z).inv
  δᵣ X d := (α_ X d Z).hom ≫ X ◁ (β_ Z d).inv ≫ (α_ X Z d).inv
  μᵣ_naturality_right X d d' f := by
    change (X ⊗ Z) ◁ f ≫ (α_ X Z d').hom ≫ X ◁ (β_ Z d').hom ≫ (α_ X d' Z).inv =
      ((α_ X Z d).hom ≫ X ◁ (β_ Z d).hom ≫ (α_ X d Z).inv) ≫ (X ◁ f) ▷ Z
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
      BraidedCategory.braiding_naturality_right]
    monoidal
  μᵣ_naturality_left f d := by
    change (f ▷ Z) ▷ d ≫ (α_ _ Z d).hom ≫ _ ◁ (β_ Z d).hom ≫ (α_ _ d Z).inv =
      ((α_ _ Z d).hom ≫ _ ◁ (β_ Z d).hom ≫ (α_ _ d Z).inv) ≫ (f ▷ d) ▷ Z
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
    monoidal
  μᵣ_associativity X d d' := by
    change ((α_ X Z (d ⊗ d')).hom ≫ X ◁ (β_ Z (d ⊗ d')).hom ≫ (α_ X (d ⊗ d') Z).inv) ≫
        (α_ X d d').inv ▷ Z = (α_ (X ⊗ Z) d d').inv ≫
        ((α_ X Z d).hom ≫ X ◁ (β_ Z d).hom ≫ (α_ X d Z).inv) ▷ d' ≫
        (α_ (X ⊗ d) Z d').hom ≫ (X ⊗ d) ◁ (β_ Z d').hom ≫ (α_ (X ⊗ d) d' Z).inv
    rw [BraidedCategory.braiding_tensor_right_hom]
    monoidal
  μᵣ_unitality X := by
    change (ρ_ (X ⊗ Z)).hom =
      ((α_ X Z (𝟙_ C)).hom ≫ X ◁ (β_ Z (𝟙_ C)).hom ≫ (α_ X (𝟙_ C) Z).inv) ≫ (ρ_ X).hom ▷ Z
    rw [braiding_tensorUnit_right]
    monoidal
  δᵣ_naturality_right X d d' f := by
    change (X ◁ f) ▷ Z ≫ (α_ X d' Z).hom ≫ X ◁ (β_ Z d').inv ≫ (α_ X Z d').inv =
      ((α_ X d Z).hom ≫ X ◁ (β_ Z d).inv ≫ (α_ X Z d).inv) ≫ (X ⊗ Z) ◁ f
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
      BraidedCategory.braiding_inv_naturality_left]
    monoidal
  δᵣ_naturality_left f d := by
    change (f ▷ d) ▷ Z ≫ (α_ _ d Z).hom ≫ _ ◁ (β_ Z d).inv ≫ (α_ _ Z d).inv =
      ((α_ _ d Z).hom ≫ _ ◁ (β_ Z d).inv ≫ (α_ _ Z d).inv) ≫ (f ▷ Z) ▷ d
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
    monoidal
  δᵣ_associativity X d d' := by
    change ((α_ X (d ⊗ d') Z).hom ≫ X ◁ (β_ Z (d ⊗ d')).inv ≫ (α_ X Z (d ⊗ d')).inv) ≫
        (α_ (X ⊗ Z) d d').inv = (α_ X d d').inv ▷ Z ≫
        ((α_ (X ⊗ d) d' Z).hom ≫ (X ⊗ d) ◁ (β_ Z d').inv ≫ (α_ (X ⊗ d) Z d').inv) ≫
        ((α_ X d Z).hom ≫ X ◁ (β_ Z d).inv ≫ (α_ X Z d).inv) ▷ d'
    rw [BraidedCategory.braiding_tensor_right_inv]
    monoidal
  δᵣ_unitality_inv X := by
    change (ρ_ (X ⊗ Z)).inv = (ρ_ X).inv ▷ Z ≫
      ((α_ X (𝟙_ C) Z).hom ≫ X ◁ (β_ Z (𝟙_ C)).inv ≫ (α_ X Z (𝟙_ C)).inv)
    rw [braiding_inv_tensorUnit_right]
    monoidal
  μᵣ_comp_δᵣ X d := by
    change ((α_ X Z d).hom ≫ X ◁ (β_ Z d).hom ≫ (α_ X d Z).inv) ≫
      (α_ X d Z).hom ≫ X ◁ (β_ Z d).inv ≫ (α_ X Z d).inv = 𝟙 _
    simp
  δᵣ_comp_μᵣ X d := by
    change ((α_ X d Z).hom ≫ X ◁ (β_ Z d).inv ≫ (α_ X Z d).inv) ≫
      (α_ X Z d).hom ≫ X ◁ (β_ Z d).hom ≫ (α_ X d Z).inv = 𝟙 _
    simp

def tensorRightBimoduleFunctor (Z : C) : BimoduleFunctor C C C C where
  functor := tensorRight Z
  μ_middleAssoc c X d := by
    change (α_ c X Z).inv ▷ d ≫ ((α_ (c ⊗ X) Z d).hom ≫ (c ⊗ X) ◁ (β_ Z d).hom ≫
        (α_ (c ⊗ X) d Z).inv) ≫ (α_ c X d).hom ▷ Z =
      (α_ c (X ⊗ Z) d).hom ≫ c ◁ ((α_ X Z d).hom ≫ X ◁ (β_ Z d).hom ≫ (α_ X d Z).inv) ≫
        (α_ c (X ⊗ d) Z).inv
    monoidal

def tensorRightHom {Z Z' : C} (f : Z ⟶ Z') :
    BimoduleFunctor.Hom (tensorRightBimoduleFunctor Z) (tensorRightBimoduleFunctor Z') where
  natTrans := (tensoringRight C).map f
  comm_left c X := by
    change (α_ c X Z).inv ≫ (c ⊗ X) ◁ f = c ◁ (X ◁ f) ≫ (α_ c X Z').inv
    monoidal
  comm_right X d := by
    change ((α_ X Z d).hom ≫ X ◁ (β_ Z d).hom ≫ (α_ X d Z).inv) ≫ (X ⊗ d) ◁ f =
      (X ◁ f) ▷ d ≫ (α_ X Z' d).hom ≫ X ◁ (β_ Z' d).hom ≫ (α_ X d Z').inv
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
      BraidedCategory.braiding_naturality_left]
    monoidal

theorem exists_bimoduleFunctor_obj_unit (Z : C) :
    ∃ F : BimoduleFunctor C C C C, Nonempty (F.functor.obj (𝟙_ C) ≅ Z) :=
  ⟨tensorRightBimoduleFunctor Z, ⟨λ_ Z⟩⟩

theorem exists_hom_app {Z Z' : C} (f : Z ⟶ Z') :
    ∃ η : tensorRightBimoduleFunctor Z ⟶ tensorRightBimoduleFunctor Z',
      ∀ X, η.natTrans.app X = X ◁ f :=
  ⟨tensorRightHom f, fun _ => rfl⟩

theorem comp_μᵣ (Z Z' X d : C) :
    μᵣ ((tensorRightBimoduleFunctor Z).comp (tensorRightBimoduleFunctor Z')).functor X d =
      ((α_ (X ⊗ Z) Z' d).hom ≫ (X ⊗ Z) ◁ (β_ Z' d).hom ≫ (α_ (X ⊗ Z) d Z').inv) ≫
        ((α_ X Z d).hom ≫ X ◁ (β_ Z d).hom ≫ (α_ X d Z).inv) ▷ Z' :=
  rfl

abbrev Vec : Type 1 := FGModuleCat.{0} ℚ

noncomputable abbrev plane : Vec := FGModuleCat.of ℚ (Fin 2 → ℚ)

noncomputable def planeTensorBimoduleFunctor : BimoduleFunctor Vec Vec Vec Vec :=
  tensorRightBimoduleFunctor plane

noncomputable def firstCoordBimoduleFunctorHom :
    BimoduleFunctor.Hom (tensorRightBimoduleFunctor (FGModuleCat.of ℚ ℚ))
      planeTensorBimoduleFunctor :=
  tensorRightHom (FGModuleCat.ofHom (LinearMap.single ℚ (fun _ : Fin 2 => ℚ) 0))

end Bimod

section Center

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

theorem bimoduleHalfBraiding_of_halfBraiding (X : C) (h : HalfBraiding X) :
    ∃ b : BimoduleHalfBraiding C C X, ∀ U, (b.γ U).hom = (h.β U).inv :=
  ⟨{ γ := fun U => (h.β U).symm
     naturality := fun {U U'} f => by
       change f ▷ X ≫ (h.β U').inv = (h.β U).inv ≫ X ◁ f
       rw [Iso.comp_inv_eq, Category.assoc, h.naturality, Iso.inv_hom_id_assoc]
     hexagon := fun U U' => by
       change (h.β (U ⊗ U')).inv = (α_ U U' X).hom ≫ U ◁ (h.β U').inv ≫ (α_ U X U').inv ≫
         (h.β U).inv ▷ U' ≫ (α_ X U U').hom
       apply Iso.inv_ext
       simp }, fun _ => rfl⟩

theorem halfBraiding_of_bimoduleHalfBraiding (X : C) (b : BimoduleHalfBraiding C C X) :
    ∃ h : HalfBraiding X, ∀ U, (h.β U).hom = (b.γ U).inv :=
  ⟨{ β := fun U => (b.γ U).symm
     monoidal := fun U U' => by
       have hx : (b.γ (U ⊗ U')).hom = (α_ U U' X).hom ≫ U ◁ (b.γ U').hom ≫ (α_ U X U').inv ≫
           (b.γ U).hom ▷ U' ≫ (α_ X U U').hom := b.hexagon U U'
       change (b.γ (U ⊗ U')).inv = _
       apply Iso.inv_ext
       rw [hx]
       simp
     naturality := fun {U U'} f => by
       have hn : f ▷ X ≫ (b.γ U').hom = (b.γ U).hom ≫ X ◁ f := b.naturality f
       change X ◁ f ≫ (b.γ U').inv = (b.γ U).inv ≫ f ▷ X
       rw [Iso.comp_inv_eq, Category.assoc, hn, Iso.inv_hom_id_assoc] }, fun _ => rfl⟩

theorem exists_bimoduleHalfBraiding_unit :
    ∃ b : BimoduleHalfBraiding C C (𝟙_ C), ∀ X, b.γ X = ρ_ X ≪≫ (λ_ X).symm :=
  ⟨{ γ := fun X => ρ_ X ≪≫ (λ_ X).symm
     naturality := fun {X Y} f => by
       change f ▷ 𝟙_ C ≫ (ρ_ Y).hom ≫ (λ_ Y).inv = ((ρ_ X).hom ≫ (λ_ X).inv) ≫ 𝟙_ C ◁ f
       monoidal
     hexagon := fun X Y => by
       change (ρ_ (X ⊗ Y)).hom ≫ (λ_ (X ⊗ Y)).inv = (α_ X Y (𝟙_ C)).hom ≫
         X ◁ ((ρ_ Y).hom ≫ (λ_ Y).inv) ≫ (α_ X (𝟙_ C) Y).inv ≫
           ((ρ_ X).hom ≫ (λ_ X).inv) ▷ Y ≫ (α_ (𝟙_ C) X Y).hom
       monoidal }, fun _ => rfl⟩

open Functor.OplaxLeftLinear Functor.OplaxRightLinear in
theorem nonempty_bimoduleHalfBraiding_obj_unit {M : Type u₃} [Category.{v₃} M]
    [MonoidalLeftAction C M] [MonoidalRightAction C M] [BimoduleAction C C M]
    (F : BimoduleFunctor C C C M) :
    Nonempty (BimoduleHalfBraiding C M (F.functor.obj (𝟙_ C))) := by
  let τ : ∀ X : C, X ⊙ₗ 𝟙_ C ≅ 𝟙_ C ⊙ᵣ X := fun X => ρ_ X ≪≫ (λ_ X).symm
  have hτ {X Y : C} (f : X ⟶ Y) : f ⊵ₗ 𝟙_ C ≫ (τ Y).hom = (τ X).hom ≫ 𝟙_ C ⊴ᵣ f := by
    change f ▷ 𝟙_ C ≫ (ρ_ Y).hom ≫ (λ_ Y).inv = ((ρ_ X).hom ≫ (λ_ X).inv) ≫ 𝟙_ C ◁ f
    monoidal
  have hC (X Y : C) : (τ (X ⊗ Y)).hom = (αₗ X Y (𝟙_ C)).hom ≫ X ⊴ₗ (τ Y).hom ≫
      (middleAssoc X (𝟙_ C) Y).inv ≫ (τ X).hom ⊵ᵣ Y ≫ (αᵣ (𝟙_ C) X Y).inv := by
    change (ρ_ (X ⊗ Y)).hom ≫ (λ_ (X ⊗ Y)).inv = (α_ X Y (𝟙_ C)).hom ≫
      X ◁ ((ρ_ Y).hom ≫ (λ_ Y).inv) ≫ (α_ X (𝟙_ C) Y).inv ≫ ((ρ_ X).hom ≫ (λ_ X).inv) ▷ Y ≫
        (α_ (𝟙_ C) X Y).hom
    monoidal
  let γ : ∀ X : C, X ⊙ₗ F.functor.obj (𝟙_ C) ≅ F.functor.obj (𝟙_ C) ⊙ᵣ X := fun X =>
    Functor.LeftLinear.μₗIso F.functor X (𝟙_ C) ≪≫ F.functor.mapIso (τ X) ≪≫
      (Functor.RightLinear.μᵣIso F.functor (𝟙_ C) X).symm
  refine ⟨{ γ := γ, naturality := fun {X Y} f => ?_, hexagon := fun X Y => ?_ }⟩
  · simp only [γ, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
    rw [μₗ_naturality_left_assoc, ← F.functor.map_comp_assoc, hτ, F.functor.map_comp_assoc,
      δᵣ_naturality_right]
  · have ha : (αₗ X Y (F.functor.obj (𝟙_ C))).hom ≫ X ⊴ₗ μₗ F.functor Y (𝟙_ C) =
        μₗ F.functor (X ⊗ Y) (𝟙_ C) ≫ F.functor.map (αₗ X Y (𝟙_ C)).hom ≫
          δₗ F.functor X (Y ⊙ₗ 𝟙_ C) := by
      rw [μₗ_associativity_assoc, Functor.LeftLinear.μₗ_comp_δₗ, Category.comp_id]
    have hb : δₗ F.functor X (Y ⊙ₗ 𝟙_ C) ≫ X ⊴ₗ F.functor.map (τ Y).hom =
        F.functor.map (X ⊴ₗ (τ Y).hom) ≫ δₗ F.functor X (𝟙_ C ⊙ᵣ Y) :=
      (δₗ_naturality_right F.functor X (τ Y).hom).symm
    have hc : δₗ F.functor X (𝟙_ C ⊙ᵣ Y) ≫ X ⊴ₗ δᵣ F.functor (𝟙_ C) Y ≫
        (middleAssoc X (F.functor.obj (𝟙_ C)) Y).inv ≫ μₗ F.functor X (𝟙_ C) ⊵ᵣ Y =
        F.functor.map (middleAssoc X (𝟙_ C) Y).inv ≫ δᵣ F.functor (X ⊙ₗ 𝟙_ C) Y := by
      rw [← cancel_mono (μᵣ F.functor (X ⊙ₗ 𝟙_ C) Y ≫
        F.functor.map (middleAssoc X (𝟙_ C) Y).hom)]
      rw [Category.assoc, Category.assoc, Category.assoc, F.μ_middleAssoc X (𝟙_ C) Y,
        Iso.inv_hom_id_assoc, ← MonoidalLeftAction.actionHomRight_comp_assoc,
        Functor.RightLinear.δᵣ_comp_μᵣ, MonoidalLeftAction.actionHomRight_id, Category.id_comp,
        Functor.LeftLinear.δₗ_comp_μₗ, Category.assoc, Functor.RightLinear.δᵣ_comp_μᵣ_assoc,
        ← F.functor.map_comp, Iso.inv_hom_id, F.functor.map_id]
    have hd : δᵣ F.functor (X ⊙ₗ 𝟙_ C) Y ≫ F.functor.map (τ X).hom ⊵ᵣ Y =
        F.functor.map ((τ X).hom ⊵ᵣ Y) ≫ δᵣ F.functor (𝟙_ C ⊙ᵣ X) Y :=
      (δᵣ_naturality_left F.functor (τ X).hom Y).symm
    simp only [γ, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft,
      Category.assoc]
    rw [reassoc_of% ha, reassoc_of% hb, reassoc_of% hc, reassoc_of% hd,
      δᵣ_associativity_inv, hC]
    simp only [F.functor.map_comp, Category.assoc]

end Center

section Integral

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

theorem isIntegralBimodule_of_forall_not_simple (M : Type u₃) [Category.{v₃} M] [Preadditive M]
    [Linear k M] [MonoidalLeftAction C M]
    [∀ m : M, (MonoidalLeftAction.actionRight C m).IsLeftAdjoint] (h : ∀ m : M, ¬ Simple m) :
    IsIntegralBimodule k C M :=
  ⟨inferInstance, fun m hm => (h m hm).elim⟩

theorem not_isIntegralBimodule_of_internalHom_two (M : Type u₃) [Category.{v₃} M]
    [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
    [∀ m : M, (MonoidalLeftAction.actionRight C m).IsLeftAdjoint] (m : M) (hm : Simple m)
    (h2 : frobeniusPerronDim k (MonoidalLeftAction.internalHom (C := C) m m) = 2) :
    ¬ IsIntegralBimodule k C M := by
  rintro ⟨_, hM⟩
  obtain ⟨n, hn⟩ := hM m hm
  have hn' : frobeniusPerronDim k (MonoidalLeftAction.internalHom (C := C) m m) = (n : ℝ) ^ 2 :=
    hn
  rw [h2] at hn'
  have hz : n ^ 2 = 2 := by exact_mod_cast hn'.symm
  have h1 : n ≤ 1 := by nlinarith
  have h2 : -1 ≤ n := by nlinarith
  interval_cases n <;> simp at hz

variable [MonoidalPreadditive C] [MonoidalLinear k C]

theorem not_mem_integralBrauerPicard (P : PicardObj.{w, v₁, u₁, v₃, u₃} k C)
    [∀ m : P.carrier, (MonoidalLeftAction.actionRight C m).IsLeftAdjoint] (m : P.carrier)
    (hm : Simple m)
    (h2 : frobeniusPerronDim k (MonoidalLeftAction.internalHom (C := C) m m) = 2) :
    P ∉ integralBrauerPicard k C :=
  not_isIntegralBimodule_of_internalHom_two k C P.carrier m hm h2

theorem mem_integralBrauerPicard_of_forall_not_simple (P : PicardObj.{w, v₁, u₁, v₃, u₃} k C)
    [∀ m : P.carrier, (MonoidalLeftAction.actionRight C m).IsLeftAdjoint]
    (h : ∀ m : P.carrier, ¬ Simple m) : P ∈ integralBrauerPicard k C :=
  isIntegralBimodule_of_forall_not_simple k C P.carrier h

variable {k C} {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D]

theorem not_equivalent_of_isZero (P Q : BimoduleCat.{w, v₁, u₁, v₂, u₂, v₃, u₃} k C D)
    (hQ : ∀ n : Q.carrier, IsZero n) (m : P.carrier) (hm : ¬ IsZero m) : ¬ P.Equivalent Q := by
  rintro ⟨F, -, -, hF⟩
  apply hm
  rw [IsZero.iff_id_eq_zero]
  exact F.functor.map_injective ((hQ (F.functor.obj m)).eq_of_src _ _)

theorem equivalent_refl (P : BimoduleCat.{w, v₁, u₁, v₂, u₂, v₃, u₃} k C D) : P.Equivalent P :=
  ⟨BimoduleFunctor.id C D P.carrier, show (𝟭 P.carrier).Additive from inferInstance,
    show (𝟭 P.carrier).Linear k from inferInstance,
    show (𝟭 P.carrier).IsEquivalence from inferInstance⟩

end Integral

section BimodAb

theorem exists_isZero_of_isComposite {k : Type w} [Field k] {A B A' : Type} [AddCommGroup A]
    [Finite A] [AddCommGroup B] [Finite B] [AddCommGroup A'] [Finite A']
    {x : BimodAb.Hom.{w, v₃, u₃} k A B} {y : BimodAb.Hom.{w, v₃, u₃} k B A'}
    {z : BimodAb.Hom.{w, v₃, u₃} k A A'} (h : BimodAb.IsComposite x y z)
    (hx : ∀ M : BimoduleCat.{w, w, w + 1, w, w + 1, v₃, u₃} k
      (GrFGModuleCat k (Multiplicative B)) (GrFGModuleCat k (Multiplicative A)),
      Quot.mk _ M = x → ∀ m : M.carrier, IsZero m) :
    ∃ P : BimoduleCat.{w, w, w + 1, w, w + 1, v₃, u₃} k
      (GrFGModuleCat k (Multiplicative A')) (GrFGModuleCat k (Multiplicative A)),
      Quot.mk _ P = z ∧ ∀ p : P.carrier, IsZero p := by
  obtain ⟨M, N, P, ι, rfl, -, rfl, ⟨T⟩⟩ := h
  refine ⟨P, rfl, fun p => ?_⟩
  have hM := hx M rfl
  obtain ⟨θ, -, hθ⟩ := T.existsUnique_hom P.carrier (𝟭 P.carrier) (𝟭 P.carrier) (𝟙 _)
    (fun n d m => by simp)
  have hz : ∀ n m, IsZero ((ι.functor.obj n).obj m) := fun n m => by
    have := ι.additive_obj n
    exact (ι.functor.obj n).map_isZero (hM m)
  have h10 : (𝟙 (𝟭 P.carrier) : 𝟭 P.carrier ⟶ 𝟭 P.carrier) = 0 :=
    (hθ _ (fun n m => (hz n m).eq_of_src _ _)).trans
      (hθ _ (fun n m => (hz n m).eq_of_src _ _)).symm
  rw [IsZero.iff_id_eq_zero]
  simpa using congr_arg (fun t => NatTrans.app t p) h10

end BimodAb

section Twisted

abbrev G3 : Type := Multiplicative (ZMod 3)

abbrev Tw : Type := TwistedRegular (Discrete.monoidalFunctor (invMonoidHom : G3 →* G3))

theorem twistedRegular_left :
    ((Discrete.mk (Multiplicative.ofAdd 1) : Discrete G3) ⊙ₗ
      (show Tw from Discrete.mk (Multiplicative.ofAdd 0))) =
      (show Tw from Discrete.mk (Multiplicative.ofAdd 2)) :=
  rfl

theorem twistedRegular_right :
    ((show Tw from Discrete.mk (Multiplicative.ofAdd 0)) ⊙ᵣ
      (Discrete.mk (Multiplicative.ofAdd 1) : Discrete G3)) =
      (show Tw from Discrete.mk (Multiplicative.ofAdd 1)) :=
  rfl

theorem twistedRegular_id_middleAssoc {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    (c d : C) (m : TwistedRegular (𝟭 C)) :
    (middleAssoc (M := TwistedRegular (𝟭 C)) c m d).hom =
      (middleAssoc (M := C) c (show C from m) d).hom :=
  rfl

section Agreement

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] (t : C ⥤ C) [t.Monoidal]

theorem twistedRegular_leftAction_eq (c : C) {m m' : C} (f : m ⟶ m') :
    (c ⊙ₗ (show TwistedRegular t from m) : C) = (c ⊙ₗ (show t.TwistedBimodule from m) : C) ∧
      HEq (c ⊴ₗ (show (show TwistedRegular t from m) ⟶ (show TwistedRegular t from m') from f))
        (c ⊴ₗ (show (show t.TwistedBimodule from m) ⟶ (show t.TwistedBimodule from m') from f)) :=
  ⟨rfl, HEq.rfl⟩

omit [t.Monoidal] in
theorem twistedRegular_rightAction_eq (c : C) {m m' : C} (f : m ⟶ m') :
    ((show TwistedRegular t from m) ⊙ᵣ c : C) = ((show t.TwistedBimodule from m) ⊙ᵣ c : C) ∧
      HEq ((show (show TwistedRegular t from m) ⟶ (show TwistedRegular t from m') from f) ⊵ᵣ c)
        ((show (show t.TwistedBimodule from m) ⟶ (show t.TwistedBimodule from m') from f) ⊵ᵣ c) :=
  ⟨rfl, HEq.rfl⟩

theorem twistedRegular_middleAssoc_eq (c m c' : C) :
    (middleAssoc (M := TwistedRegular t) c m c').hom =
      (Functor.TwistedBimodule.middleAssoc t c m c').hom :=
  rfl

end Agreement

end Twisted

section Subgroups

abbrev T3 : AddSubgroup (ZMod 3 × ZMod 3) := ⊤

theorem mem_compositeSubgroup :
    ((⟨(0, 1), AddSubgroup.mem_top _⟩, ⟨(2, 0), AddSubgroup.mem_top _⟩) : T3 × T3) ∈
      AddSubgroup.compositeSubgroup T3 T3 :=
  AddMonoidHom.mem_ker.2 rfl

theorem not_mem_compositeSubgroup :
    ((⟨(0, 1), AddSubgroup.mem_top _⟩, ⟨(1, 0), AddSubgroup.mem_top _⟩) : T3 × T3) ∉
      AddSubgroup.compositeSubgroup T3 T3 :=
  fun h => absurd (AddMonoidHom.mem_ker.1 h) (by decide)

theorem middleInter_bot {A₁ A₂ A₃ : Type*} [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃]
    (H : AddSubgroup (A₁ × A₂)) : AddSubgroup.middleInter H (⊥ : AddSubgroup (A₂ × A₃)) = ⊥ := by
  ext a
  simp only [AddSubgroup.middleInter, AddSubgroup.mem_inf, AddSubgroup.mem_comap,
    AddSubgroup.mem_bot, AddMonoidHom.inl_apply, AddMonoidHom.inr_apply, Prod.mk_eq_zero,
    and_true]
  exact ⟨fun h => h.2, fun h => ⟨by subst h; exact H.zero_mem, h⟩⟩

theorem middleInterToComposite_injective {A₁ A₂ A₃ : Type*} [AddCommGroup A₁]
    [AddCommGroup A₂] [AddCommGroup A₃] (H : AddSubgroup (A₁ × A₂))
    (H' : AddSubgroup (A₂ × A₃)) : Function.Injective (AddSubgroup.middleInterToComposite H H') :=
  fun _ _ h => Subtype.ext (congrArg (fun x => ((x.1.2 : A₂ × A₃)).1) h)

theorem middleInterToComposite_two :
    ((AddSubgroup.middleInterToComposite T3 T3 ⟨2, AddSubgroup.mem_top _, AddSubgroup.mem_top _⟩ :
      AddSubgroup.compositeSubgroup T3 T3) : T3 × T3) =
      (⟨(0, 1), AddSubgroup.mem_top _⟩, ⟨(2, 0), AddSubgroup.mem_top _⟩) :=
  rfl

def symp : T3 →+ T3 →+ ZMod 3 :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => x.1.1 * y.1.2 - x.1.2 * y.1.1)
    (fun a b => by simp only [AddSubgroup.coe_add, Prod.fst_add, Prod.snd_add]; ring))
    (fun a b => by
      ext y
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, AddSubgroup.coe_add,
        Prod.fst_add, Prod.snd_add]
      ring)

end Subgroups

section Extension

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [HasFiniteBiproducts C] {G : Type*} [Group G] [Finite G]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

attribute [local instance] Extension.monoidal

theorem exists_not_isZero_of_isClassifyingMap [MonoidalPreadditive D] [MonoidalLinear k D]
    (E : Extension k C G D) (c : G → PicardObj.{w, v₂, u₂, v₃, u₃} k D)
    (hc : E.IsClassifyingMap c) (g : G) : ∃ m : (c g).carrier, ¬ IsZero m := by
  obtain ⟨R⟩ := hc g
  obtain ⟨X, hX, hnz⟩ := E.exists_not_isZero g
  obtain ⟨m, ⟨e⟩⟩ := (R.essImage_iff X).1 hX
  refine ⟨m, fun hm => hnz ?_⟩
  have := R.full
  have hΦ : IsZero (R.Φ.functor.obj m) := by
    rw [IsZero.iff_id_eq_zero]
    obtain ⟨f, hf⟩ := R.Φ.functor.map_surjective (0 : R.Φ.functor.obj m ⟶ R.Φ.functor.obj m)
    rw [← hf, hm.eq_of_src f (𝟙 m), CategoryTheory.Functor.map_id]
  exact hΦ.of_iso e.symm

variable {E : Extension k C G D} {f g h : G} {L : Type u₃} [Category.{v₃} L] [Preadditive L]
  [MonoidalLeftAction D L] [MonoidalRightAction D L] [BimoduleAction D D L] {M : Type u₄}
  [Category.{v₄} M] [Preadditive M] [MonoidalLeftAction D M] [MonoidalRightAction D M]
  [BimoduleAction D D M]

theorem not_isComparisonFunctor_of_isZero {P : Type*} [Category P] [Preadditive P]
    (Rg : E.ComponentRealisation g L) (Rh : E.ComponentRealisation h M)
    (B : AdditiveBalancedFunctor D L M P) (Mgh : P ⥤ C) (hM : ∀ p, IsZero (Mgh.obj p)) (m : L)
    (n : M) (hmn : ¬ IsZero (Rg.Φ.functor.obj m ⊗ Rh.Φ.functor.obj n)) :
    ¬ Rg.IsComparisonFunctor Rh B Mgh := by
  rintro ⟨_, e, _⟩
  exact hmn ((hM ((B.functor.obj m).obj n)).of_iso ((e.app m).app n).symm)

theorem not_isComparisonFunctor_of_not_additive {P : Type*} [Category P] [Preadditive P]
    (Rg : E.ComponentRealisation g L) (Rh : E.ComponentRealisation h M)
    (B : AdditiveBalancedFunctor D L M P) (Mgh : P ⥤ C) (hM : ¬ Mgh.Additive) :
    ¬ Rg.IsComparisonFunctor Rh B Mgh :=
  fun h => hM h.1

omit [Preadditive L] [Preadditive M] in
theorem associator_pentagon {N : Type u₅} [Category.{v₅} N] [MonoidalLeftAction D N]
    [MonoidalRightAction D N] [BimoduleAction D D N] {K : Type u₆} [Category.{v₆} K]
    [MonoidalLeftAction D K] [MonoidalRightAction D K] [BimoduleAction D D K] {l : G}
    (Rf : E.ComponentRealisation f L) (Rg : E.ComponentRealisation g M)
    (Rh : E.ComponentRealisation h N) (Rl : E.ComponentRealisation l K) (w : L) (x : M) (y : N)
    (z : K) :
    (((Rf.associator Rg Rh).hom.app w).app x).app y ▷ Rl.Φ.functor.obj z ≫
        (α_ (Rf.Φ.functor.obj w) (Rg.Φ.functor.obj x ⊗ Rh.Φ.functor.obj y)
          (Rl.Φ.functor.obj z)).hom ≫
        Rf.Φ.functor.obj w ◁ (((Rg.associator Rh Rl).hom.app x).app y).app z =
      (α_ (Rf.Φ.functor.obj w ⊗ Rg.Φ.functor.obj x) (Rh.Φ.functor.obj y)
          (Rl.Φ.functor.obj z)).hom ≫
        (α_ (Rf.Φ.functor.obj w) (Rg.Φ.functor.obj x)
          (Rh.Φ.functor.obj y ⊗ Rl.Φ.functor.obj z)).hom :=
  pentagon _ _ _ _

end Extension

section UnitRealisation

attribute [local instance] Extension.monoidal

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [HasFiniteBiproducts C] {G : Type*} [Group G] [Finite G]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

def unitFunctor (E : Extension k C G D) : D ⥤ Restricted E.functor E.functor := E.functor

instance unitFunctorLeftLinear (E : Extension k C G D) : (unitFunctor E).LeftLinear D where
  μₗ c m := μ E.functor c m
  δₗ c m := δ E.functor c m
  μₗ_naturality_left f m := Functor.LaxMonoidal.μ_natural_left E.functor f m
  μₗ_naturality_right c _ _ f := Functor.LaxMonoidal.μ_natural_right E.functor c f
  μₗ_associativity c c' m := by
    change μ E.functor (c ⊗ c') m ≫ E.functor.map (α_ c c' m).hom =
      (δ E.functor c c' ▷ E.functor.obj m ≫ (α_ _ _ _).hom) ≫
        E.functor.obj c ◁ μ E.functor c' m ≫ μ E.functor c (c' ⊗ m)
    rw [Category.assoc, ← Functor.LaxMonoidal.associativity, ← comp_whiskerRight_assoc,
      Functor.Monoidal.δ_μ, id_whiskerRight, Category.id_comp]
  μₗ_unitality m := by
    change η E.functor ▷ E.functor.obj m ≫ (λ_ _).hom =
      μ E.functor _ m ≫ E.functor.map (λ_ m).hom
    simp
  δₗ_naturality_left f m := (Functor.OplaxMonoidal.δ_natural_left E.functor f m).symm
  δₗ_naturality_right c _ _ f := (Functor.OplaxMonoidal.δ_natural_right E.functor c f).symm
  δₗ_associativity c c' m := by
    change δ E.functor (c ⊗ c') m ≫
        (δ E.functor c c' ▷ E.functor.obj m ≫ (α_ _ _ _).hom) =
      E.functor.map (α_ c c' m).hom ≫ δ E.functor c (c' ⊗ m) ≫
        E.functor.obj c ◁ δ E.functor c' m
    simp
  δₗ_unitality_inv m := by
    change ((λ_ _).inv ≫ ε E.functor ▷ E.functor.obj m) =
      E.functor.map (λ_ m).inv ≫ δ E.functor _ m
    simp
  μₗ_comp_δₗ c m := Functor.Monoidal.μ_δ E.functor c m
  δₗ_comp_μₗ c m := Functor.Monoidal.δ_μ E.functor c m

instance unitFunctorRightLinear (E : Extension k C G D) : (unitFunctor E).RightLinear D where
  μᵣ m d := μ E.functor m d
  δᵣ m d := δ E.functor m d
  μᵣ_naturality_left f d := Functor.LaxMonoidal.μ_natural_left E.functor f d
  μᵣ_naturality_right m _ _ f := Functor.LaxMonoidal.μ_natural_right E.functor m f
  μᵣ_associativity m d d' := by
    change μ E.functor m (d ⊗ d') ≫ E.functor.map (α_ m d d').inv =
      (E.functor.obj m ◁ δ E.functor d d' ≫ (α_ _ _ _).inv) ≫
        μ E.functor m d ▷ E.functor.obj d' ≫ μ E.functor (m ⊗ d) d'
    rw [Category.assoc, ← Functor.LaxMonoidal.associativity_inv, ← whiskerLeft_comp_assoc,
      Functor.Monoidal.δ_μ, whiskerLeft_id, Category.id_comp]
  μᵣ_unitality m := by
    change E.functor.obj m ◁ η E.functor ≫ (ρ_ _).hom =
      μ E.functor m _ ≫ E.functor.map (ρ_ m).hom
    simp
  δᵣ_naturality_left f d := (Functor.OplaxMonoidal.δ_natural_left E.functor f d).symm
  δᵣ_naturality_right m _ _ f := (Functor.OplaxMonoidal.δ_natural_right E.functor m f).symm
  δᵣ_associativity m d d' := by
    change δ E.functor m (d ⊗ d') ≫
        (E.functor.obj m ◁ δ E.functor d d' ≫ (α_ _ _ _).inv) =
      E.functor.map (α_ m d d').inv ≫ δ E.functor (m ⊗ d) d' ≫
        δ E.functor m d ▷ E.functor.obj d'
    simp
  δᵣ_unitality_inv m := by
    change ((ρ_ _).inv ≫ E.functor.obj m ◁ ε E.functor) =
      E.functor.map (ρ_ m).inv ≫ δ E.functor m _
    simp
  μᵣ_comp_δᵣ m d := Functor.Monoidal.μ_δ E.functor m d
  δᵣ_comp_μᵣ m d := Functor.Monoidal.δ_μ E.functor m d

def unitBimoduleFunctor (E : Extension k C G D) :
    BimoduleFunctor D D D (Restricted E.functor E.functor) where
  functor := unitFunctor E
  μ_middleAssoc c m d := by
    change μ E.functor c m ▷ _ ≫ μ E.functor _ d ≫ _ =
      (α_ _ _ _).hom ≫ _ ◁ μ E.functor m d ≫ μ E.functor c _
    exact Functor.LaxMonoidal.associativity E.functor c m d

def unitRealisation (E : Extension k C G D) : E.ComponentRealisation 1 D where
  Φ := unitBimoduleFunctor E
  full := E.fullyFaithful.full
  faithful := E.fullyFaithful.faithful
  essImage_iff X := by
    change _ ↔ E.functor.essImage X
    rw [E.essImage_eq]

theorem nonempty_componentRealisation_one (E : Extension k C G D) :
    Nonempty (E.ComponentRealisation 1 D) :=
  ⟨unitRealisation E⟩

theorem associator_unitRealisation (E : Extension k C G D) (x y z : D) :
    (μ E.functor x y ▷ E.functor.obj z ≫ μ E.functor (x ⊗ y) z) ≫ E.functor.map (α_ x y z).hom =
      ((((unitRealisation E).associator (unitRealisation E) (unitRealisation E)).hom.app
        x).app y).app z ≫ E.functor.obj x ◁ μ E.functor y z ≫ μ E.functor x (y ⊗ z) := by
  rw [Category.assoc]
  exact Functor.LaxMonoidal.associativity E.functor x y z

variable [MonoidalPreadditive D]

def regularBalanced : AdditiveBalancedFunctor D D D D where
  functor := curriedTensor D
  additive := ⟨fun {_ _ _ _} => by
    ext
    simp only [curriedTensor_obj_obj, Functor.map_add, NatTrans.app_add, curriedTensor_map_app]⟩
  additive_obj m := inferInstanceAs (tensorLeft m).Additive
  balancing m X n := α_ m X n
  naturality_left f X n := associator_naturality_left f X n
  naturality_mid m _ _ g n := associator_naturality_middle m g n
  naturality_right m X _ _ h := associator_naturality_right m X h
  hexagon m X Y n := by
    change (α_ m (X ⊗ Y) n).hom ≫ m ◁ (α_ X Y n).hom =
      (α_ m X Y).inv ▷ n ≫ (α_ (m ⊗ X) Y n).hom ≫ (α_ m X (Y ⊗ n)).hom
    monoidal

theorem isComparisonFunctor_unitRealisation (E : Extension k C G D) :
    (unitRealisation E).IsComparisonFunctor (unitRealisation E) regularBalanced E.functor := by
  have := E.additive
  refine ⟨inferInstance, NatIso.ofComponents (fun m => NatIso.ofComponents
    (fun n => (Functor.Monoidal.μIso E.functor m n).symm) (fun h => ?_)) (fun f => ?_), ?_⟩
  · exact (δ_natural_right E.functor m h).symm
  · ext n
    exact (δ_natural_left E.functor f n).symm
  · intro m X n
    change E.functor.map (α_ m X n).hom ≫ δ E.functor m (X ⊗ n) =
      δ E.functor (m ⊗ X) n ≫ δ E.functor m X ▷ E.functor.obj n ≫
        (α_ (E.functor.obj m) (E.functor.obj X) (E.functor.obj n)).hom ≫
          E.functor.obj m ◁ μ E.functor X n
    rw [Functor.OplaxMonoidal.associativity_assoc, ← whiskerLeft_comp,
      Functor.Monoidal.δ_μ, whiskerLeft_id, Category.comp_id]

end UnitRealisation

end BrauerPicardBimoduleSanity

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction BimoduleAction
  Limits Functor.LaxMonoidal Functor.OplaxMonoidal

namespace RT.Witnesses.CategoryTheory.Monoidal.Fusion.BrauerPicard.Bimodule

attribute [local instance] CategoryTheory.GrFGModuleCat.instMonoidalCategory
  CategoryTheory.GrFGModuleCat.instRigidCategory

abbrev Vec : Type 1 := FGModuleCat.{0} ℚ

noncomputable abbrev plane : Vec := FGModuleCat.of ℚ (Fin 2 → ℚ)

instance simple_self : Simple (FGModuleCat.of ℚ ℚ) := by
  have : Simple
      ((forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).obj (FGModuleCat.of ℚ ℚ)) :=
    simple_of_finrank_eq_one (k := ℚ) (Module.finrank_self ℚ)
  exact (forget₂ (FGModuleCat ℚ) (ModuleCat ℚ)).simple_of_simple_obj _

theorem isSemisimpleObject (V : Vec) : IsSemisimpleObject V := by
  let b := Module.finBasis ℚ V
  refine ⟨Module.finrank ℚ V, fun _ => FGModuleCat.of ℚ ℚ,
    { pt := V
      π := fun i => FGModuleCat.ofHom (b.coord i)
      ι := fun i => FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ V (b i))
      ι_π := fun i j => ?_ }, fun _ => inferInstance, ⟨isBilimitOfTotal _ ?_⟩,
    ⟨Iso.refl _⟩⟩
  · ext
    change b.coord j ((1 : ℚ) • b i) = _
    rw [one_smul, Module.Basis.coord_apply, Module.Basis.repr_self]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  · ext v
    change ((forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).map _).hom v = v
    rw [Functor.map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
    exact b.sum_repr v

instance isSemisimpleCategory : IsSemisimpleCategory Vec where
  isSemisimpleObject := isSemisimpleObject
  comp_ne_zero := fun {X Y Z} _ _ _ {f g} hf hg hfg => by
    have := isIso_of_hom_simple hf
    exact hg (by rw [← IsIso.inv_hom_id_assoc f g, hfg, comp_zero])
  toHasFiniteBiproducts := Abelian.hasFiniteBiproducts
  toIsIdempotentComplete := inferInstance

instance isSemisimpleBimoduleCategory : IsSemisimpleBimoduleCategory ℚ Vec Vec Vec :=
  ⟨{ toIsSemisimpleCategory := inferInstance
     toIsLinearLeftAction :=
      { add_actionHomLeft := fun f g _ => MonoidalPreadditive.add_whiskerRight f g
        smul_actionHomLeft := by intros; exact MonoidalLinear.smul_whiskerRight _ _ _
        actionHomRight_add := by intros; exact MonoidalPreadditive.whiskerLeft_add _ _
        actionHomRight_smul := by intros; exact MonoidalLinear.whiskerLeft_smul _ _ _ } },
   { toIsSemisimpleCategory := inferInstance
     toIsLinearRightAction := by constructor <;> intros <;> simp }⟩

def idBimoduleFunctor : BimoduleFunctor Vec Vec Vec Vec where
  functor := 𝟭 Vec
  μ_middleAssoc c m d := by
    simp [Functor.LaxLeftLinear.μₗ, Functor.LaxRightLinear.μᵣ]

noncomputable def twoBimoduleFunctorHom :
    BimoduleFunctor.Hom idBimoduleFunctor idBimoduleFunctor where
  natTrans := (2 : ℚ) • 𝟙 (𝟭 Vec)
  comm_left c m := by
    change 𝟙 _ ≫ ((2 : ℚ) • 𝟙 _) = c ◁ ((2 : ℚ) • 𝟙 m) ≫ 𝟙 _
    rw [MonoidalLinear.whiskerLeft_smul]
    simp
  comm_right m d := by
    change 𝟙 _ ≫ ((2 : ℚ) • 𝟙 _) = ((2 : ℚ) • 𝟙 m) ▷ d ≫ 𝟙 _
    rw [MonoidalLinear.smul_whiskerRight]
    simp

def halfBraidingOfBraided {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    (X : C) : BimoduleHalfBraiding C C X where
  γ U := β_ U X
  naturality f := BraidedCategory.braiding_naturality_left f X
  hexagon U U' := by
    change (β_ (U ⊗ U') X).hom = (α_ U U' X).hom ≫ U ◁ (β_ U' X).hom ≫
      (α_ U X U').inv ≫ (β_ U X).hom ▷ U' ≫ (α_ X U U').hom
    exact BraidedCategory.braiding_tensor_left_hom U U' X

noncomputable def planeHalfBraiding : BimoduleHalfBraiding Vec Vec plane :=
  halfBraidingOfBraided plane

noncomputable def planeCentral : BimoduleCenter Vec Vec := ⟨plane, planeHalfBraiding⟩

noncomputable def twoCenterHom : BimoduleCenter.Hom planeCentral planeCentral where
  hom := (2 : ℚ) • 𝟙 plane
  comm U := by
    change (β_ U plane).hom ≫ ((2 : ℚ) • 𝟙 plane) ▷ U =
      U ◁ ((2 : ℚ) • 𝟙 plane) ≫ (β_ U plane).hom
    rw [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul]
    simp

noncomputable def regularBimoduleCat : BimoduleCat ℚ Vec Vec where
  carrier := Vec
  homFinite := ⟨fun _ _ => inferInstance⟩
  finiteSemisimple :=
    { isSemisimpleCategory with
      finiteDimensional_hom := fun _ _ => inferInstance
      finite_simpleClasses := @Finite.of_subsingleton _ ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext <| by
        have iso_line : ∀ (V : Vec), Simple V → Nonempty (V ≅ FGModuleCat.of ℚ ℚ) := by
          intro V hV
          have hnt : Nontrivial V := by
            by_contra hV'
            rw [not_nontrivial_iff_subsingleton] at hV'
            refine Simple.not_isZero V ((IsZero.iff_id_eq_zero _).2 ?_)
            ext x
            exact Subsingleton.elim _ _
          obtain ⟨v, hv⟩ := exists_ne (0 : V)
          let f : FGModuleCat.of ℚ ℚ ⟶ V := FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ V v)
          have hinj : Function.Injective (LinearMap.toSpanSingleton ℚ V v) :=
            smul_left_injective ℚ hv
          have : Mono f := (ModuleCat.isFG ℚ).ι.mono_of_mono_map
            ((ModuleCat.mono_iff_injective _).2 hinj)
          have hf : f ≠ 0 := fun h => hv (by
            have := congrArg (fun g : FGModuleCat.of ℚ ℚ ⟶ V => g.hom.hom (1 : ℚ)) h
            change LinearMap.toSpanSingleton ℚ V v 1 = 0 at this
            rwa [LinearMap.toSpanSingleton_apply, one_smul] at this)
          have := isIso_of_mono_of_nonzero hf
          exact ⟨(asIso f).symm⟩
        obtain ⟨e⟩ := iso_line x.out hx
        obtain ⟨e'⟩ := iso_line y.out hy
        calc x = _root_.Quotient.mk _ x.out := (_root_.Quotient.out_eq x).symm
          _ = _root_.Quotient.mk _ y.out := _root_.Quotient.sound ⟨e ≪≫ e'.symm⟩
          _ = y := _root_.Quotient.out_eq y⟩ }

section Realisation

attribute [local instance] Extension.monoidal

variable {k : Type} [Field k] {C : Type*} [Category C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [HasFiniteBiproducts C] {G : Type} [Group G] [Finite G]
  {D : Type*} [Category D] [Preadditive D] [Linear k D] [MonoidalCategory D]

def unitFunctor (E : Extension k C G D) : D ⥤ Restricted E.functor E.functor := E.functor

instance unitFunctorLeftLinear (E : Extension k C G D) : (unitFunctor E).LeftLinear D where
  μₗ c m := μ E.functor c m
  δₗ c m := δ E.functor c m
  μₗ_naturality_left f m := Functor.LaxMonoidal.μ_natural_left E.functor f m
  μₗ_naturality_right c _ _ f := Functor.LaxMonoidal.μ_natural_right E.functor c f
  μₗ_associativity c c' m := by
    change μ E.functor (c ⊗ c') m ≫ E.functor.map (α_ c c' m).hom =
      (δ E.functor c c' ▷ E.functor.obj m ≫ (α_ _ _ _).hom) ≫
        E.functor.obj c ◁ μ E.functor c' m ≫ μ E.functor c (c' ⊗ m)
    rw [Category.assoc, ← Functor.LaxMonoidal.associativity, ← comp_whiskerRight_assoc,
      Functor.Monoidal.δ_μ, id_whiskerRight, Category.id_comp]
  μₗ_unitality m := by
    change η E.functor ▷ E.functor.obj m ≫ (λ_ _).hom =
      μ E.functor _ m ≫ E.functor.map (λ_ m).hom
    simp
  δₗ_naturality_left f m := (Functor.OplaxMonoidal.δ_natural_left E.functor f m).symm
  δₗ_naturality_right c _ _ f := (Functor.OplaxMonoidal.δ_natural_right E.functor c f).symm
  δₗ_associativity c c' m := by
    change δ E.functor (c ⊗ c') m ≫
        (δ E.functor c c' ▷ E.functor.obj m ≫ (α_ _ _ _).hom) =
      E.functor.map (α_ c c' m).hom ≫ δ E.functor c (c' ⊗ m) ≫
        E.functor.obj c ◁ δ E.functor c' m
    simp
  δₗ_unitality_inv m := by
    change ((λ_ _).inv ≫ ε E.functor ▷ E.functor.obj m) =
      E.functor.map (λ_ m).inv ≫ δ E.functor _ m
    simp
  μₗ_comp_δₗ c m := Functor.Monoidal.μ_δ E.functor c m
  δₗ_comp_μₗ c m := Functor.Monoidal.δ_μ E.functor c m

instance unitFunctorRightLinear (E : Extension k C G D) : (unitFunctor E).RightLinear D where
  μᵣ m d := μ E.functor m d
  δᵣ m d := δ E.functor m d
  μᵣ_naturality_left f d := Functor.LaxMonoidal.μ_natural_left E.functor f d
  μᵣ_naturality_right m _ _ f := Functor.LaxMonoidal.μ_natural_right E.functor m f
  μᵣ_associativity m d d' := by
    change μ E.functor m (d ⊗ d') ≫ E.functor.map (α_ m d d').inv =
      (E.functor.obj m ◁ δ E.functor d d' ≫ (α_ _ _ _).inv) ≫
        μ E.functor m d ▷ E.functor.obj d' ≫ μ E.functor (m ⊗ d) d'
    rw [Category.assoc, ← Functor.LaxMonoidal.associativity_inv, ← whiskerLeft_comp_assoc,
      Functor.Monoidal.δ_μ, whiskerLeft_id, Category.id_comp]
  μᵣ_unitality m := by
    change E.functor.obj m ◁ η E.functor ≫ (ρ_ _).hom =
      μ E.functor m _ ≫ E.functor.map (ρ_ m).hom
    simp
  δᵣ_naturality_left f d := (Functor.OplaxMonoidal.δ_natural_left E.functor f d).symm
  δᵣ_naturality_right m _ _ f := (Functor.OplaxMonoidal.δ_natural_right E.functor m f).symm
  δᵣ_associativity m d d' := by
    change δ E.functor m (d ⊗ d') ≫
        (E.functor.obj m ◁ δ E.functor d d' ≫ (α_ _ _ _).inv) =
      E.functor.map (α_ m d d').inv ≫ δ E.functor (m ⊗ d) d' ≫
        δ E.functor m d ▷ E.functor.obj d'
    simp
  δᵣ_unitality_inv m := by
    change ((ρ_ _).inv ≫ E.functor.obj m ◁ ε E.functor) =
      E.functor.map (ρ_ m).inv ≫ δ E.functor m _
    simp
  μᵣ_comp_δᵣ m d := Functor.Monoidal.μ_δ E.functor m d
  δᵣ_comp_μᵣ m d := Functor.Monoidal.δ_μ E.functor m d

def unitBimoduleFunctor (E : Extension k C G D) :
    BimoduleFunctor D D D (Restricted E.functor E.functor) where
  functor := unitFunctor E
  μ_middleAssoc c m d := by
    change μ E.functor c m ▷ _ ≫ μ E.functor _ d ≫ _ =
      (α_ _ _ _).hom ≫ _ ◁ μ E.functor m d ≫ μ E.functor c _
    exact Functor.LaxMonoidal.associativity E.functor c m d

def unitRealisation (E : Extension k C G D) : E.ComponentRealisation 1 D where
  Φ := unitBimoduleFunctor E
  full := E.fullyFaithful.full
  faithful := E.fullyFaithful.faithful
  essImage_iff X := by
    change _ ↔ E.functor.essImage X
    rw [E.essImage_eq]

end Realisation

section VecZ2

open GradedObject

attribute [local instance] Abelian.hasFiniteBiproducts

abbrev Z2 : Type := Multiplicative (ZMod 2)

abbrev VecZ2 : Type 1 := GrFGModuleCat ℚ Z2

def homog (g : Z2) : ObjectProperty VecZ2 := fun X => ∀ a, a ≠ Additive.ofMul g → IsZero (X a)

theorem isZero_apply {X : VecZ2} (hX : IsZero X) (a : Additive Z2) : IsZero (X a) := by
  rw [IsZero.iff_id_eq_zero] at hX ⊢
  exact congrFun hX a

theorem isZero_tensor_left {A B : Vec} (hA : IsZero A) : IsZero (A ⊗ B) := by
  rw [IsZero.iff_id_eq_zero] at hA ⊢
  rw [← id_whiskerRight, hA, MonoidalPreadditive.zero_whiskerRight]

theorem isZero_tensor_right {A B : Vec} (hB : IsZero B) : IsZero (A ⊗ B) := by
  rw [IsZero.iff_id_eq_zero] at hB ⊢
  rw [← whiskerLeft_id, hB, MonoidalPreadditive.whiskerLeft_zero]

theorem homog_tensor {g h : Z2} {X Y : VecZ2} (hX : homog g X) (hY : homog h Y) :
    homog (g * h) (X ⊗ Y) := by
  intro a ha
  rw [IsZero.iff_id_eq_zero]
  refine Monoidal.tensorObj_ext _ _ fun i j hij => ?_
  have hz : IsZero (X i ⊗ Y j) := by
    by_cases hi : i = Additive.ofMul g
    · refine isZero_tensor_right (hY j fun hj => ha ?_)
      rw [← hij, hi, hj]; rfl
    · exact isZero_tensor_left (hX i hi)
  exact hz.eq_of_src _ _

instance homog_closed (g : Z2) : (homog g).IsClosedUnderIsomorphisms :=
  ⟨fun e hX a ha => (hX a ha).of_iso ((eval a).mapIso e).symm⟩

instance homog_one_isMonoidal : (homog 1).IsMonoidal where
  prop_unit a ha := (@Monoidal.isInitialTensorUnitApply (Additive Z2) _ Vec _ _
    (fun _ _ => Classical.propDecidable _) _ a ha).isZero
  prop_tensor X Y hX hY := by simpa using homog_tensor hX hY

noncomputable abbrev part (X : VecZ2) (g : Z2) : VecZ2 :=
  (single (Additive.ofMul g)).obj (X (Additive.ofMul g))

theorem homog_part (X : VecZ2) (g : Z2) : homog g (part X g) :=
  fun a ha => (isInitialSingleObjApply _ _ a ha).isZero

noncomputable def partι (X : VecZ2) (g : Z2) : part X g ⟶ X := fun a =>
  if h : a = Additive.ofMul g then
    (singleObjApplyIsoOfEq _ _ a h).hom ≫ eqToHom (congrArg X h.symm)
  else (isInitialSingleObjApply _ _ a h).to _

noncomputable def partπ (X : VecZ2) (g : Z2) : X ⟶ part X g := fun a =>
  if h : a = Additive.ofMul g then
    eqToHom (congrArg X h) ≫ (singleObjApplyIsoOfEq _ _ a h).inv
  else 0

noncomputable def partBicone (X : VecZ2) : Bicone (part X) where
  pt := X
  π := partπ X
  ι := partι X
  ι_π g g' := by
    refine GradedObject.hom_ext _ _ fun a => ?_
    change partι X g a ≫ partπ X g' a = _
    by_cases hg : g = g'
    · subst hg
      rw [dif_pos rfl, eqToHom_refl]
      by_cases ha : a = Additive.ofMul g
      · simp only [partι, partπ]
        rw [dif_pos ha, dif_pos ha]
        simp [singleObjApplyIsoOfEq]
      · exact (isInitialSingleObjApply _ _ a ha).hom_ext _ _
    · rw [dif_neg hg]
      by_cases ha : a = Additive.ofMul g
      · have ha' : a ≠ Additive.ofMul g' := fun h =>
          hg (Additive.ofMul.injective (ha.symm.trans h))
        simp [partπ, ha']
      · exact (isInitialSingleObjApply _ _ a ha).hom_ext _ _

noncomputable def partBiconeIsBilimit (X : VecZ2) : (partBicone X).IsBilimit :=
  isBilimitOfTotal _ (by
    refine GradedObject.hom_ext _ _ fun a => ?_
    change (∑ g, partπ X g ≫ partι X g) a = 𝟙 (X a)
    rw [Finset.sum_apply, Finset.sum_eq_single (Additive.toMul a)]
    · change partπ X _ a ≫ partι X _ a = _
      simp only [partι, partπ]
      split_ifs with h
      · simp [singleObjApplyIsoOfEq]
      · exact absurd rfl h
    · intro g _ hg
      have ha : a ≠ Additive.ofMul g := fun h => hg (by rw [h]; rfl)
      change partπ X _ a ≫ partι X _ a = _
      simp [partπ, ha]
    · simp)

theorem not_isZero_single (g : Z2) :
    ¬ IsZero ((single (Additive.ofMul g)).obj (FGModuleCat.of ℚ ℚ) : VecZ2) := fun h =>
  Simple.not_isZero (FGModuleCat.of ℚ ℚ)
    ((isZero_apply h (Additive.ofMul g)).of_iso (singleObjApplyIso _ _).symm)

noncomputable def degreeGrading : Grading VecZ2 Z2 where
  component := homog
  isClosedUnderIsomorphisms := homog_closed
  hom_eq_zero {g h} hgh {X Y} hX hY f := by
    refine GradedObject.hom_ext _ _ fun a => ?_
    by_cases ha : a = Additive.ofMul g
    · have : a ≠ Additive.ofMul h := fun h' => hgh (Additive.ofMul.injective (ha.symm.trans h'))
      exact (hY a this).eq_of_tgt _ _
    · exact (hX a ha).eq_of_src _ _
  exists_iso_biproduct X :=
    ⟨part X, homog_part X, ⟨biproduct.uniqueUpToIso _ (partBiconeIsBilimit X)⟩⟩
  tensor_mem hX hY := homog_tensor hX hY
  exists_not_isZero g :=
    ⟨_, fun a ha => (isInitialSingleObjApply _ _ a ha).isZero, not_isZero_single g⟩

abbrev VecZ2One : Type 1 := (homog 1).FullSubcategory

noncomputable def vecZ2Extension : Extension ℚ VecZ2 Z2 VecZ2One where
  toGrading := degreeGrading
  functor := (homog 1).ι
  fullyFaithful := (homog 1).fullyFaithfulι
  essImage_eq := funext fun X => propext
    ⟨fun ⟨Y, ⟨e⟩⟩ => (homog 1).prop_of_iso e Y.2,
      fun h => ⟨⟨X, h⟩, ⟨Iso.refl _⟩⟩⟩

noncomputable def vecZ2UnitRealisation :
    vecZ2Extension.ComponentRealisation 1 VecZ2One :=
  unitRealisation vecZ2Extension

theorem homog_one_mul {g : Z2} {X Y : VecZ2} (hX : homog 1 X) (hY : homog g Y) :
    homog g (X ⊗ Y) := by
  simpa using homog_tensor hX hY

theorem homog_mul_one {g : Z2} {X Y : VecZ2} (hX : homog g X) (hY : homog 1 Y) :
    homog g (X ⊗ Y) := by
  simpa using homog_tensor hX hY

abbrev Component (g : Z2) : Type 1 := (homog g).FullSubcategory

noncomputable instance componentLeftAction (g : Z2) :
    MonoidalLeftAction VecZ2One (Component g) where
  actionObj c m := ⟨c.obj ⊗ m.obj, homog_one_mul c.property m.property⟩
  actionHomLeft f m := ObjectProperty.homMk (f.hom ▷ m.obj)
  actionHomRight c _ _ f := ObjectProperty.homMk (c.obj ◁ f.hom)
  actionHom f f' := ObjectProperty.homMk (f.hom ⊗ₘ f'.hom)
  actionAssocIso c c' m := (homog g).isoMk (α_ c.obj c'.obj m.obj)
  actionUnitIso m := (homog g).isoMk (λ_ m.obj)
  actionHom_def := by intros; ext1; simp [MonoidalCategory.tensorHom_def]
  actionHom_comp := by intros; ext1; simp
  actionAssocIso_hom_naturality := by intros; ext1; simp
  actionUnitIso_hom_naturality := by intros; ext1; simp
  whiskerLeft_actionHomLeft := by intros; ext1; simp
  whiskerRight_actionHomLeft := by intros; ext1; simp
  associator_actionHom := by intros; ext1; simp
  leftUnitor_actionHom := by intros; ext1; simp
  rightUnitor_actionHom := by intros; ext1; simp

noncomputable instance componentRightAction (g : Z2) :
    MonoidalRightAction VecZ2One (Component g) where
  actionObj m c := ⟨m.obj ⊗ c.obj, homog_mul_one m.property c.property⟩
  actionHomLeft f c := ObjectProperty.homMk (f.hom ▷ c.obj)
  actionHomRight m _ _ f := ObjectProperty.homMk (m.obj ◁ f.hom)
  actionHom f f' := ObjectProperty.homMk (f.hom ⊗ₘ f'.hom)
  actionAssocIso m c c' := (homog g).isoMk (α_ m.obj c.obj c'.obj).symm
  actionUnitIso m := (homog g).isoMk (ρ_ m.obj)
  actionHom_def := by intros; ext1; simp [MonoidalCategory.tensorHom_def]
  actionHom_comp := by intros; ext1; simp
  actionAssocIso_hom_naturality := by intros; ext1; simp
  actionUnitIso_hom_naturality := by intros; ext1; simp
  actionHomRight_whiskerRight := by intros; ext1; simp
  whiskerRight_actionHomLeft := by intros; ext1; simp
  actionHom_associator := by intros; ext1; simp
  actionHom_leftUnitor := by intros; ext1; simp
  actionHom_rightUnitor := by intros; ext1; simp

section ComponentSimp

variable {g : Z2} {c c' : VecZ2One} {m m' : Component g}

@[simp] lemma component_actionObj_obj (c : VecZ2One) (m : Component g) :
    (c ⊙ₗ m).obj = c.obj ⊗ m.obj := rfl
@[simp] lemma component_actionHomLeft_hom (f : c ⟶ c') (m : Component g) :
    (f ⊵ₗ m).hom = f.hom ▷ m.obj := rfl
@[simp] lemma component_actionHomRight_hom (c : VecZ2One) (f : m ⟶ m') :
    (c ⊴ₗ f).hom = c.obj ◁ f.hom := rfl
@[simp] lemma component_actionAssocIso_hom_hom (c c' : VecZ2One) (m : Component g) :
    (αₗ c c' m).hom.hom = (α_ c.obj c'.obj m.obj).hom := rfl
@[simp] lemma component_actionUnitIso_hom_hom (m : Component g) :
    (λₗ[VecZ2One] m).hom.hom = (λ_ m.obj).hom := rfl
@[simp] lemma component_ractionObj_obj (m : Component g) (c : VecZ2One) :
    (m ⊙ᵣ c).obj = m.obj ⊗ c.obj := rfl
@[simp] lemma component_ractionHomLeft_hom (f : m ⟶ m') (c : VecZ2One) :
    (f ⊵ᵣ c).hom = f.hom ▷ c.obj := rfl
@[simp] lemma component_ractionHomRight_hom (m : Component g) (f : c ⟶ c') :
    (m ⊴ᵣ f).hom = m.obj ◁ f.hom := rfl
@[simp] lemma component_ractionAssocIso_hom_hom (m : Component g) (c c' : VecZ2One) :
    (αᵣ m c c').hom.hom = (α_ m.obj c.obj c'.obj).inv := rfl
@[simp] lemma component_ractionUnitIso_hom_hom (m : Component g) :
    (ρᵣ[VecZ2One] m).hom.hom = (ρ_ m.obj).hom := rfl

end ComponentSimp

noncomputable instance componentBimoduleAction (g : Z2) :
    BimoduleAction VecZ2One VecZ2One (Component g) where
  middleAssoc c m d := (homog g).isoMk (α_ c.obj m.obj d.obj)
  middleAssoc_naturality_left := by intros; ext1; simp
  middleAssoc_naturality_mid := by intros; ext1; simp
  middleAssoc_naturality_right := by intros; ext1; simp
  pentagon_left := by intros; ext1; simp
  pentagon_right := by intros; ext1; simp
  triangle_left := by intros; ext1; simp
  triangle_right := by intros; ext1; simp

attribute [local instance] Extension.monoidal

@[simp] lemma vecZ2Extension_δ (c c' : VecZ2One) : δ vecZ2Extension.functor c c' = 𝟙 _ := rfl
@[simp] lemma vecZ2Extension_η : η vecZ2Extension.functor = 𝟙 _ := rfl
@[simp] lemma vecZ2Extension_ε : ε vecZ2Extension.functor = 𝟙 _ := rfl

noncomputable def componentFunctor (g : Z2) :
    Component g ⥤ Restricted vecZ2Extension.functor vecZ2Extension.functor :=
  (homog g).ι

noncomputable instance componentFunctorLeftLinear (g : Z2) :
    (componentFunctor g).LeftLinear VecZ2One where
  μₗ c m := 𝟙 (c.obj ⊗ m.obj)
  δₗ c m := 𝟙 (c.obj ⊗ m.obj)
  μₗ_naturality_left f m := by
    change (f.hom ▷ m.obj) ≫ 𝟙 _ = 𝟙 _ ≫ f.hom ▷ m.obj
    simp
  μₗ_naturality_right c _ _ f := by
    change (c.obj ◁ f.hom) ≫ 𝟙 _ = 𝟙 _ ≫ c.obj ◁ f.hom
    simp
  μₗ_associativity c c' m := by
    change 𝟙 ((c.obj ⊗ c'.obj) ⊗ m.obj : VecZ2) ≫ (α_ c.obj c'.obj m.obj).hom =
      (𝟙 (c.obj ⊗ c'.obj : VecZ2) ▷ m.obj ≫ (α_ c.obj c'.obj m.obj).hom) ≫
        c.obj ◁ 𝟙 (c'.obj ⊗ m.obj : VecZ2) ≫ 𝟙 (c.obj ⊗ c'.obj ⊗ m.obj : VecZ2)
    simp
  μₗ_unitality m := by
    change 𝟙 (𝟙_ VecZ2) ▷ m.obj ≫ (λ_ m.obj).hom = 𝟙 (𝟙_ VecZ2 ⊗ m.obj) ≫ (λ_ m.obj).hom
    simp
  δₗ_naturality_left f m := by
    change 𝟙 _ ≫ (f.hom ▷ m.obj) = f.hom ▷ m.obj ≫ 𝟙 _
    simp
  δₗ_naturality_right c _ _ f := by
    change 𝟙 _ ≫ (c.obj ◁ f.hom) = c.obj ◁ f.hom ≫ 𝟙 _
    simp
  δₗ_associativity c c' m := by
    change 𝟙 ((c.obj ⊗ c'.obj) ⊗ m.obj : VecZ2) ≫
        (𝟙 (c.obj ⊗ c'.obj : VecZ2) ▷ m.obj ≫ (α_ c.obj c'.obj m.obj).hom) =
      (α_ c.obj c'.obj m.obj).hom ≫ 𝟙 (c.obj ⊗ c'.obj ⊗ m.obj : VecZ2) ≫
        c.obj ◁ 𝟙 (c'.obj ⊗ m.obj : VecZ2)
    simp
  δₗ_unitality_inv m := by
    change (λ_ m.obj).inv ≫ 𝟙 (𝟙_ VecZ2) ▷ m.obj = (λ_ m.obj).inv ≫ 𝟙 (𝟙_ VecZ2 ⊗ m.obj)
    simp
  μₗ_comp_δₗ c m := Category.id_comp _
  δₗ_comp_μₗ c m := Category.id_comp _

noncomputable instance componentFunctorRightLinear (g : Z2) :
    (componentFunctor g).RightLinear VecZ2One where
  μᵣ m d := 𝟙 (m.obj ⊗ d.obj)
  δᵣ m d := 𝟙 (m.obj ⊗ d.obj)
  μᵣ_naturality_left f d := by
    change (f.hom ▷ d.obj) ≫ 𝟙 _ = 𝟙 _ ≫ f.hom ▷ d.obj
    simp
  μᵣ_naturality_right m _ _ f := by
    change (m.obj ◁ f.hom) ≫ 𝟙 _ = 𝟙 _ ≫ m.obj ◁ f.hom
    simp
  μᵣ_associativity m d d' := by
    change 𝟙 (m.obj ⊗ d.obj ⊗ d'.obj : VecZ2) ≫ (α_ m.obj d.obj d'.obj).inv =
      (m.obj ◁ 𝟙 (d.obj ⊗ d'.obj : VecZ2) ≫ (α_ m.obj d.obj d'.obj).inv) ≫
        𝟙 (m.obj ⊗ d.obj : VecZ2) ▷ d'.obj ≫ 𝟙 ((m.obj ⊗ d.obj) ⊗ d'.obj : VecZ2)
    simp
  μᵣ_unitality m := by
    change m.obj ◁ 𝟙 (𝟙_ VecZ2) ≫ (ρ_ m.obj).hom = 𝟙 (m.obj ⊗ 𝟙_ VecZ2) ≫ (ρ_ m.obj).hom
    simp
  δᵣ_naturality_left f d := by
    change 𝟙 _ ≫ (f.hom ▷ d.obj) = f.hom ▷ d.obj ≫ 𝟙 _
    simp
  δᵣ_naturality_right m _ _ f := by
    change 𝟙 _ ≫ (m.obj ◁ f.hom) = m.obj ◁ f.hom ≫ 𝟙 _
    simp
  δᵣ_associativity m d d' := by
    change 𝟙 (m.obj ⊗ d.obj ⊗ d'.obj : VecZ2) ≫
        (m.obj ◁ 𝟙 (d.obj ⊗ d'.obj : VecZ2) ≫ (α_ m.obj d.obj d'.obj).inv) =
      (α_ m.obj d.obj d'.obj).inv ≫ 𝟙 ((m.obj ⊗ d.obj) ⊗ d'.obj : VecZ2) ≫
        𝟙 (m.obj ⊗ d.obj : VecZ2) ▷ d'.obj
    simp
  δᵣ_unitality_inv m := by
    change (ρ_ m.obj).inv ≫ m.obj ◁ 𝟙 (𝟙_ VecZ2) = (ρ_ m.obj).inv ≫ 𝟙 (m.obj ⊗ 𝟙_ VecZ2)
    simp
  μᵣ_comp_δᵣ m d := Category.id_comp _
  δᵣ_comp_μᵣ m d := Category.id_comp _

noncomputable def componentBimoduleFunctor (g : Z2) :
    BimoduleFunctor VecZ2One VecZ2One (Component g)
      (Restricted vecZ2Extension.functor vecZ2Extension.functor) where
  functor := componentFunctor g
  μ_middleAssoc c m d := by
    change 𝟙 _ ▷ d.obj ≫ 𝟙 _ ≫ (α_ c.obj m.obj d.obj).hom =
      (α_ c.obj m.obj d.obj).hom ≫ c.obj ◁ 𝟙 _ ≫ 𝟙 _
    simp

abbrev odd : Z2 := Multiplicative.ofAdd 1

theorem odd_ne_one : odd ≠ 1 := by decide

noncomputable def vecZ2OddRealisation :
    vecZ2Extension.ComponentRealisation odd (Component odd) where
  Φ := componentBimoduleFunctor odd
  full := (homog odd).full_ι
  faithful := (homog odd).faithful_ι
  essImage_iff X := by
    change homog odd X ↔ (homog odd).ι.essImage X
    exact ⟨fun h => ⟨⟨X, h⟩, ⟨Iso.refl _⟩⟩, fun ⟨Y, ⟨e⟩⟩ => (homog odd).prop_of_iso e Y.2⟩

theorem component_odd_nontrivial :
    ∃ X : Component odd, ¬ IsZero ((homog odd).ι.obj X) :=
  ⟨⟨_, fun a ha => (isInitialSingleObjApply _ _ a ha).isZero⟩, not_isZero_single odd⟩

end VecZ2

end RT.Witnesses.CategoryTheory.Monoidal.Fusion.BrauerPicard.Bimodule

namespace BrauerPicardBimoduleSanity

section IntegralInvertible

open RT.Witnesses.CategoryTheory.Monoidal.Fusion.BrauerPicard.Bimodule

abbrev EmptyBimod : Type := Discrete PEmpty.{1}

instance emptyBimodPreadditive : Preadditive EmptyBimod where
  homGroup X := X.as.elim
  add_comp X := X.as.elim
  comp_add X := X.as.elim

local instance emptyBimodLinear : Linear ℚ EmptyBimod where
  homModule X := X.as.elim
  smul_comp X := X.as.elim
  comp_smul X := X.as.elim

local instance emptyBimodLeft : MonoidalLeftAction Vec EmptyBimod where
  actionObj _ m := m
  actionHomLeft _ m := 𝟙 m
  actionHomRight _ _ _ g := g
  actionAssocIso _ _ m := Iso.refl m
  actionUnitIso m := Iso.refl m

local instance emptyBimodRight : MonoidalRightAction Vec EmptyBimod where
  actionObj m _ := m
  actionHomLeft g _ := g
  actionHomRight m _ _ _ := 𝟙 m
  actionAssocIso m _ _ := Iso.refl m
  actionUnitIso m := Iso.refl m

instance emptyBimodBimodule : BimoduleAction Vec Vec EmptyBimod where
  middleAssoc _ m _ := m.as.elim
  middleAssoc_naturality_left _ m := m.as.elim
  middleAssoc_naturality_mid := fun _ {m} _ _ _ => m.as.elim
  middleAssoc_naturality_right _ m := m.as.elim
  pentagon_left _ _ m := m.as.elim
  pentagon_right _ m := m.as.elim
  triangle_left m := m.as.elim
  triangle_right _ m := m.as.elim

theorem isZero_of_isInvertibleBimodule_of_forall_isZero {k : Type w} [Field k] {C : Type u₁}
    [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [IsSemisimpleCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M]
    [Linear k M] [MonoidalLeftAction C M] [MonoidalRightAction C M] [BimoduleAction C C M]
    (h : IsInvertibleBimodule k C C M) (hM : ∀ m : M, IsZero m) (c : C) : IsZero c := by
  obtain ⟨N, _, _, _, _, _, _, ι, κ, -, ⟨T⟩, -⟩ := h
  obtain ⟨θ, -, hθ⟩ := T.existsUnique_hom C (𝟭 C) (𝟭 C) (𝟙 _) (fun m d n => by simp)
  have hz : ∀ m n, IsZero ((ι.functor.obj m).obj n) := fun m n => by
    have := ι.additive
    have h := (IsZero.iff_id_eq_zero _).1 (ι.functor.map_isZero (hM m))
    rw [IsZero.iff_id_eq_zero]
    simpa using congr_arg (fun t => NatTrans.app t n) h
  have h10 : (𝟙 (𝟭 C) : 𝟭 C ⟶ 𝟭 C) = 0 :=
    (hθ _ (fun m n => (hz m n).eq_of_src _ _)).trans (hθ _ (fun m n => (hz m n).eq_of_src _ _)).symm
  rw [IsZero.iff_id_eq_zero]
  simpa using congr_arg (fun t => NatTrans.app t c) h10

theorem not_isZero_unit_vec : ¬ IsZero (𝟙_ Vec) := fun h => by
  have h' := (forget₂ Vec (ModuleCat.{0} ℚ)).map_isZero h
  rw [ModuleCat.isZero_iff_subsingleton] at h'
  exact zero_ne_one (@Subsingleton.elim ℚ h' 0 1)

theorem exists_isIntegralBimodule_not_isIntegralInvertibleBimodule :
    ∃ (M : Type) (_ : Category.{0} M) (_ : Preadditive M) (_ : Linear ℚ M)
      (_ : MonoidalLeftAction (FGModuleCat.{0} ℚ) M) (_ : MonoidalRightAction (FGModuleCat.{0} ℚ) M)
      (_ : BimoduleAction (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) M),
      IsIntegralBimodule ℚ (FGModuleCat.{0} ℚ) M ∧
        ¬ IsIntegralInvertibleBimodule ℚ (FGModuleCat.{0} ℚ) M :=
  ⟨EmptyBimod, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨fun m => m.as.elim, fun m _ => m.as.elim⟩, fun h =>
      not_isZero_unit_vec (isZero_of_isInvertibleBimodule_of_forall_isZero h.1
        (fun m => m.as.elim) _)⟩

theorem mem_integralBrauerPicard_iff_isIntegralInvertibleBimodule {k : Type w} [Field k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (P : PicardObj.{w, v₁, u₁, v₃, u₃} k C) :
    P ∈ integralBrauerPicard k C ↔ IsIntegralInvertibleBimodule k C P.carrier :=
  ⟨fun h => ⟨P.isInvertibleBimodule, h⟩, fun h => h.2⟩

theorem restrict_id_actionObj {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] (m e : C) :
    (letI := MonoidalRightAction.restrict (𝟭 C); m ⊙ᵣ e) = m ⊗ e :=
  rfl

theorem restrict_id_actionAssocIso {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    (m e e' : C) :
    (letI := MonoidalRightAction.restrict (𝟭 C); (αᵣ m e e').hom) = (α_ m e e').inv := by
  simp only [actionOfMonoidalFunctorToEndofunctor_actionObj, Functor.comp_obj, Functor.id_obj,
    actionOfMonoidalFunctorToEndofunctor_actionAssocIso_hom, comp_δ, id_δ,
    CategoryTheory.Functor.map_id, Category.id_comp, curriedActionMonoidal_δ_app,
    selRightfAction_actionObj, selRightfAction_actionAssocIso_hom]
  rfl

end IntegralInvertible

end BrauerPicardBimoduleSanity

namespace BrauerPicardBimoduleSanity

section FiniteRepresentatives

theorem not_finiteDimensional_end_real :
    ¬ FiniteDimensional ℚ (FGModuleCat.of ℝ ℝ ⟶ FGModuleCat.of ℝ ℝ) := by
  intro h
  have hc : Countable (FGModuleCat.of ℝ ℝ ⟶ FGModuleCat.of ℝ ℝ) :=
    (Module.finBasis ℚ (FGModuleCat.of ℝ ℝ ⟶ FGModuleCat.of ℝ ℝ)).equivFun.injective.countable
  have hinj : Function.Injective
      (fun r : ℝ => (r • 𝟙 (FGModuleCat.of ℝ ℝ) : FGModuleCat.of ℝ ℝ ⟶ FGModuleCat.of ℝ ℝ)) := by
    intro r s hrs
    have := congrArg (fun g : FGModuleCat.of ℝ ℝ ⟶ FGModuleCat.of ℝ ℝ => g.hom.hom (1 : ℝ)) hrs
    change r • (1 : ℝ) = s • (1 : ℝ) at this
    simpa using this
  have : Countable ℝ := hinj.countable
  exact Cardinal.not_countable_real Set.countable_univ

theorem not_exists_not_homFinite [MonoidalLinear ℚ (FGModuleCat.{0} ℝ)] :
    ¬ ∃ M : BimoduleCat.{0, 0, 1, 0, 1, 0, 1} ℚ (FGModuleCat.{0} ℝ) (FGModuleCat.{0} ℝ),
      ¬ Linear.HomFinite ℚ M.carrier :=
  fun ⟨M, hM⟩ => hM M.homFinite

theorem not_homFinite_vecR : ¬ Linear.HomFinite ℚ (FGModuleCat.{0} ℝ) :=
  fun h => not_finiteDimensional_end_real
    (h.finiteDimensional_hom (FGModuleCat.of ℝ ℝ) (FGModuleCat.of ℝ ℝ))

open RT.Witnesses.CategoryTheory.Monoidal.Fusion.BrauerPicard.Bimodule in
theorem exists_bimoduleCat_not_isZero :
    ∃ M : BimoduleCat.{0, 0, 1, 0, 1, 0, 1} ℚ Vec Vec, ∃ m : M.carrier, ¬ IsZero m :=
  ⟨regularBimoduleCat, 𝟙_ Vec, not_isZero_unit_vec⟩

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {D : Type u₂}
  [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D]
  [MonoidalLinear k D]

theorem equivalent_trans {M N P : BimoduleCat.{w, v₁, u₁, v₂, u₂, v₃, u₃} k C D}
    (h₁ : M.Equivalent N) (h₂ : N.Equivalent P) : M.Equivalent P := by
  obtain ⟨F, _, _, _⟩ := h₁
  obtain ⟨G, _, _, _⟩ := h₂
  exact ⟨F.comp G, show (F.functor ⋙ G.functor).Additive from inferInstance,
    show (F.functor ⋙ G.functor).Linear k from inferInstance,
    show (F.functor ⋙ G.functor).IsEquivalence from inferInstance⟩

end FiniteRepresentatives

end BrauerPicardBimoduleSanity

namespace BrauerPicardBimoduleSanity

section MergedSkew

def sympSkew : AddSubgroup.SkewBicharacter T3 (ZMod 3) :=
  ⟨symp, fun h => by
    show h.1.1 * h.1.2 - h.1.2 * h.1.1 = 0
    ring⟩

def K12 : AddSubgroup (ZMod 3 × ZMod 3 × ZMod 3) :=
  ((AddMonoidHom.snd (ZMod 3) (ZMod 3)).comp (AddMonoidHom.snd (ZMod 3) (ZMod 3 × ZMod 3))).ker

def K23 : AddSubgroup (ZMod 3 × ZMod 3 × ZMod 3) :=
  (AddMonoidHom.fst (ZMod 3) (ZMod 3 × ZMod 3)).ker

def skew12 : AddSubgroup.SkewBicharacter K12 (ZMod 3) :=
  ⟨AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => x.1.1 * y.1.2.1 - x.1.2.1 * y.1.1)
    (fun a b => by simp only [AddSubgroup.coe_add, Prod.fst_add, Prod.snd_add]; ring))
    (fun a b => by
      ext y
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, AddSubgroup.coe_add,
        Prod.fst_add, Prod.snd_add]
      ring), fun h => by
    show h.1.1 * h.1.2.1 - h.1.2.1 * h.1.1 = 0
    ring⟩

def skew23 : AddSubgroup.SkewBicharacter K23 (ZMod 3) :=
  ⟨AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => x.1.2.1 * y.1.2.2 - x.1.2.2 * y.1.2.1)
    (fun a b => by simp only [AddSubgroup.coe_add, Prod.fst_add, Prod.snd_add]; ring))
    (fun a b => by
      ext y
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, AddSubgroup.coe_add,
        Prod.fst_add, Prod.snd_add]
      ring), fun h => by
    show h.1.2.1 * h.1.2.2 - h.1.2.2 * h.1.2.1 = 0
    ring⟩

theorem not_skewBicharacter_fst_mul_snd :
    ¬ ∃ ψ : AddSubgroup.SkewBicharacter (⊤ : AddSubgroup (ZMod 2 × ZMod 2)) (ZMod 2),
      ∀ x y, ψ.1 x y = (x : ZMod 2 × ZMod 2).1 * (y : ZMod 2 × ZMod 2).2 := by
  rintro ⟨ψ, h⟩
  have h1 := ψ.2 ⟨(1, 1), AddSubgroup.mem_top _⟩
  rw [h] at h1
  exact absurd h1 (by decide)

theorem exists_skewBicharacter_symp :
    ∃ ψ : AddSubgroup.SkewBicharacter T3 (ZMod 3), ∀ x y : T3,
      ψ.1 x y = (x : ZMod 3 × ZMod 3).1 * (y : ZMod 3 × ZMod 3).2 -
        (x : ZMod 3 × ZMod 3).2 * (y : ZMod 3 × ZMod 3).1 :=
  ⟨sympSkew, fun _ _ => rfl⟩

theorem skewBicharacter_apply_self {H T : Type*} [AddCommGroup H] [AddCommGroup T]
    (ψ : AddSubgroup.SkewBicharacter H T) (h : H) : ψ.1 h h = 0 :=
  ψ.2 h

theorem mergedBicharacter_orthSum {A T : Type*} [AddCommGroup A] [AddCommGroup T]
    (H₁ H₂ : AddSubgroup A) (ψ₁ : AddSubgroup.SkewBicharacter H₁ T)
    (ψ₂ : AddSubgroup.SkewBicharacter H₂ T) (u v : AddSubgroup.antidiagonalOrthogonal H₁ H₂ ψ₁ ψ₂) :
    (AddSubgroup.mergedBicharacter H₁ H₂ ψ₁ ψ₂).1 (AddSubgroup.orthSum H₁ H₂ ψ₁ ψ₂ u)
      (AddSubgroup.orthSum H₁ H₂ ψ₁ ψ₂ v) = ψ₁.1 u.1.1 v.1.1 + ψ₂.1 u.1.2 v.1.2 := by
  simp only [AddSubgroup.mergedBicharacter, AddMonoidHom.liftOfSurjective,
    AddMonoidHom.liftOfRightInverse_comp_apply, AddMonoidHom.mk'_apply]
  rfl

theorem mergedBicharacter_eq_of_lifts {A T : Type*} [AddCommGroup A] [AddCommGroup T]
    (H₁ H₂ : AddSubgroup A) (ψ₁ : AddSubgroup.SkewBicharacter H₁ T)
    (ψ₂ : AddSubgroup.SkewBicharacter H₂ T) (x y : AddSubgroup.mergedSubgroup H₁ H₂ ψ₁ ψ₂)
    (u v : H₁ × H₂) (hu : u ∈ AddSubgroup.antidiagonalOrthogonal H₁ H₂ ψ₁ ψ₂)
    (hv : v ∈ AddSubgroup.antidiagonalOrthogonal H₁ H₂ ψ₁ ψ₂) (hux : (u.1 : A) + u.2 = x)
    (hvy : (v.1 : A) + v.2 = y) :
    (AddSubgroup.mergedBicharacter H₁ H₂ ψ₁ ψ₂).1 x y = ψ₁.1 u.1 v.1 + ψ₂.1 u.2 v.2 := by
  have ex : AddSubgroup.orthSum H₁ H₂ ψ₁ ψ₂ ⟨u, hu⟩ = x := Subtype.ext hux
  have ey : AddSubgroup.orthSum H₁ H₂ ψ₁ ψ₂ ⟨v, hv⟩ = y := Subtype.ext hvy
  rw [← ex, ← ey]
  exact mergedBicharacter_orthSum H₁ H₂ ψ₁ ψ₂ ⟨u, hu⟩ ⟨v, hv⟩

theorem mergedBicharacter_self {A T : Type*} [AddCommGroup A] [AddCommGroup T]
    (H₁ H₂ : AddSubgroup A) (ψ₁ : AddSubgroup.SkewBicharacter H₁ T)
    (ψ₂ : AddSubgroup.SkewBicharacter H₂ T) (x : AddSubgroup.mergedSubgroup H₁ H₂ ψ₁ ψ₂) :
    (AddSubgroup.mergedBicharacter H₁ H₂ ψ₁ ψ₂).1 x x = 0 :=
  (AddSubgroup.mergedBicharacter H₁ H₂ ψ₁ ψ₂).2 x

theorem mem_mergedSubgroup_sympSkew : ((1, 0) : ZMod 3 × ZMod 3) ∈
    AddSubgroup.mergedSubgroup T3 T3 sympSkew sympSkew := by
  refine AddSubgroup.mem_map.2
    ⟨(⟨(2, 0), AddSubgroup.mem_top _⟩, ⟨(2, 0), AddSubgroup.mem_top _⟩), ?_, ?_⟩
  · refine AddMonoidHom.mem_ker.2 (funext fun d => ?_)
    have hd : d.1.1 + d.1.2 = 0 := Subtype.ext (AddMonoidHom.mem_ker.1 d.2)
    show symp ⟨(2, 0), AddSubgroup.mem_top _⟩ d.1.1 +
      symp ⟨(2, 0), AddSubgroup.mem_top _⟩ d.1.2 = 0
    rw [← map_add, hd, map_zero]
  · rfl

theorem mergedBicharacter_symp :
    ∃ (hx : ((1, 0) : ZMod 3 × ZMod 3) ∈ AddSubgroup.mergedSubgroup T3 T3 sympSkew sympSkew)
      (hy : ((0, 1) : ZMod 3 × ZMod 3) ∈ AddSubgroup.mergedSubgroup T3 T3 sympSkew sympSkew),
      (AddSubgroup.mergedBicharacter T3 T3 sympSkew sympSkew).1 ⟨_, hx⟩ ⟨_, hy⟩ = 2 := by
  have diag : ∀ a : ZMod 3 × ZMod 3, ((⟨a, AddSubgroup.mem_top _⟩, ⟨a, AddSubgroup.mem_top _⟩) :
      T3 × T3) ∈ AddSubgroup.antidiagonalOrthogonal T3 T3 sympSkew sympSkew := by
    intro a
    refine AddMonoidHom.mem_ker.2 (funext fun d => ?_)
    have hd : d.1.1 + d.1.2 = 0 := Subtype.ext (AddMonoidHom.mem_ker.1 d.2)
    show symp ⟨a, AddSubgroup.mem_top _⟩ d.1.1 + symp ⟨a, AddSubgroup.mem_top _⟩ d.1.2 = 0
    rw [← map_add, hd, map_zero]
  refine ⟨AddSubgroup.mem_map.2 ⟨_, diag (2, 0), rfl⟩, AddSubgroup.mem_map.2 ⟨_, diag (0, 2), rfl⟩,
    ?_⟩
  rw [mergedBicharacter_eq_of_lifts T3 T3 sympSkew sympSkew _ _ _ _ (diag (2, 0)) (diag (0, 2))
    rfl rfl]
  decide

theorem mergedBicharacter_bot_skew {A T : Type*} [AddCommGroup A] [AddCommGroup T]
    (H₁ : AddSubgroup A) (ψ₁ : AddSubgroup.SkewBicharacter H₁ T)
    (x y : AddSubgroup.mergedSubgroup H₁ ⊥ ψ₁ ⟨0, fun _ => rfl⟩) (hx : (x : A) ∈ H₁)
    (hy : (y : A) ∈ H₁) :
    (AddSubgroup.mergedBicharacter H₁ ⊥ ψ₁ ⟨0, fun _ => rfl⟩).1 x y = ψ₁.1 ⟨x, hx⟩ ⟨y, hy⟩ := by
  have mem : ∀ (z : A) (hz : z ∈ H₁), ((⟨z, hz⟩, 0) : H₁ × (⊥ : AddSubgroup A)) ∈
      AddSubgroup.antidiagonalOrthogonal H₁ ⊥ ψ₁ ⟨0, fun _ => rfl⟩ := by
    intro z hz
    refine AddMonoidHom.mem_ker.2 (funext fun d => ?_)
    have hd : (d.1.1 : A) + d.1.2 = 0 := AddMonoidHom.mem_ker.1 d.2
    have h2 : (d.1.2 : A) = 0 := AddSubgroup.mem_bot.1 d.1.2.2
    have h1 : d.1.1 = 0 := Subtype.ext (by rw [h2, add_zero] at hd; exact hd)
    show ψ₁.1 ⟨z, hz⟩ d.1.1 + (0 : (⊥ : AddSubgroup A) →+ (⊥ : AddSubgroup A) →+ T) 0 d.1.2 = 0
    rw [h1, map_zero, AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, add_zero]
  rw [mergedBicharacter_eq_of_lifts H₁ ⊥ ψ₁ ⟨0, fun _ => rfl⟩ x y _ _ (mem x hx) (mem y hy)
    (add_zero (x : A)) (add_zero (y : A))]
  show ψ₁.1 ⟨x, hx⟩ ⟨y, hy⟩ + (0 : (⊥ : AddSubgroup A) →+ (⊥ : AddSubgroup A) →+ T) 0 0 =
    ψ₁.1 ⟨x, hx⟩ ⟨y, hy⟩
  rw [AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, add_zero]

theorem antidiagonalOrthogonal_radical :
    ((⟨(0, 2, 0), AddMonoidHom.mem_ker.2 rfl⟩, ⟨(0, 1, 0), AddMonoidHom.mem_ker.2 rfl⟩) :
      K12 × K23) ∈ AddSubgroup.antidiagonalOrthogonal K12 K23 skew12 skew23 := by
  refine AddMonoidHom.mem_ker.2 (funext fun d => ?_)
  have hd : (d.1.1 : ZMod 3 × ZMod 3 × ZMod 3) + d.1.2 = 0 := AddMonoidHom.mem_ker.1 d.2
  have h1 := congrArg (fun z : ZMod 3 × ZMod 3 × ZMod 3 => z.1) hd
  have hK : (d.1.2 : ZMod 3 × ZMod 3 × ZMod 3).1 = 0 := AddMonoidHom.mem_ker.1 d.1.2.2
  simp only [Prod.fst_add, Prod.fst_zero] at h1
  show (0 : ZMod 3) * (d.1.1 : ZMod 3 × ZMod 3 × ZMod 3).2.1 -
      2 * (d.1.1 : ZMod 3 × ZMod 3 × ZMod 3).1 +
    ((1 : ZMod 3) * (d.1.2 : ZMod 3 × ZMod 3 × ZMod 3).2.2 -
      0 * (d.1.2 : ZMod 3 × ZMod 3 × ZMod 3).2.1) = 0
  have hK' : (d.1.2 : ZMod 3 × ZMod 3 × ZMod 3).2.2 = 0 := by
    have h3 := congrArg (fun z : ZMod 3 × ZMod 3 × ZMod 3 => z.2.2) hd
    have hK1 : (d.1.1 : ZMod 3 × ZMod 3 × ZMod 3).2.2 = 0 := AddMonoidHom.mem_ker.1 d.1.1.2
    simp only [Prod.snd_add, Prod.snd_zero] at h3
    linear_combination h3 - hK1
  linear_combination (-2 : ZMod 3) * h1 + 2 * hK + hK'

theorem mergedBicharacter_radical :
    ∃ (hx : ((1, 0, 2) : ZMod 3 × ZMod 3 × ZMod 3) ∈
        AddSubgroup.mergedSubgroup K12 K23 skew12 skew23)
      (hy : ((0, 1, 0) : ZMod 3 × ZMod 3 × ZMod 3) ∈
        AddSubgroup.mergedSubgroup K12 K23 skew12 skew23),
      (AddSubgroup.mergedBicharacter K12 K23 skew12 skew23).1 ⟨_, hx⟩ ⟨_, hy⟩ = 1 := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  have mu : ((⟨(1, 0, 0), AddMonoidHom.mem_ker.2 rfl⟩, ⟨(0, 0, 2), AddMonoidHom.mem_ker.2 rfl⟩) :
      K12 × K23) ∈ AddSubgroup.antidiagonalOrthogonal K12 K23 skew12 skew23 := by
    refine AddMonoidHom.mem_ker.2 (funext fun d => ?_)
    have hd : (d.1.1 : ZMod 3 × ZMod 3 × ZMod 3) + d.1.2 = 0 := AddMonoidHom.mem_ker.1 d.2
    have h2 := congrArg (fun z : ZMod 3 × ZMod 3 × ZMod 3 => z.2.1) hd
    simp only [Prod.snd_add, Prod.fst_add, Prod.snd_zero, Prod.fst_zero] at h2
    show (1 : ZMod 3) * (d.1.1 : ZMod 3 × ZMod 3 × ZMod 3).2.1 -
        0 * (d.1.1 : ZMod 3 × ZMod 3 × ZMod 3).1 +
      ((0 : ZMod 3) * (d.1.2 : ZMod 3 × ZMod 3 × ZMod 3).2.2 -
        2 * (d.1.2 : ZMod 3 × ZMod 3 × ZMod 3).2.1) = 0
    linear_combination h2 - (d.1.2 : ZMod 3 × ZMod 3 × ZMod 3).2.1 * h3
  have mv : ((⟨(0, 1, 0), AddMonoidHom.mem_ker.2 rfl⟩, ⟨(0, 0, 0), AddMonoidHom.mem_ker.2 rfl⟩) :
      K12 × K23) ∈ AddSubgroup.antidiagonalOrthogonal K12 K23 skew12 skew23 := by
    refine AddMonoidHom.mem_ker.2 (funext fun d => ?_)
    have hd : (d.1.1 : ZMod 3 × ZMod 3 × ZMod 3) + d.1.2 = 0 := AddMonoidHom.mem_ker.1 d.2
    have h1 := congrArg (fun z : ZMod 3 × ZMod 3 × ZMod 3 => z.1) hd
    have hK : (d.1.2 : ZMod 3 × ZMod 3 × ZMod 3).1 = 0 := AddMonoidHom.mem_ker.1 d.1.2.2
    simp only [Prod.fst_add, Prod.fst_zero] at h1
    show (0 : ZMod 3) * (d.1.1 : ZMod 3 × ZMod 3 × ZMod 3).2.1 -
        1 * (d.1.1 : ZMod 3 × ZMod 3 × ZMod 3).1 +
      ((0 : ZMod 3) * (d.1.2 : ZMod 3 × ZMod 3 × ZMod 3).2.2 -
        0 * (d.1.2 : ZMod 3 × ZMod 3 × ZMod 3).2.1) = 0
    linear_combination -h1 + hK
  refine ⟨AddSubgroup.mem_map.2 ⟨_, mu, rfl⟩, AddSubgroup.mem_map.2 ⟨_, mv, rfl⟩, ?_⟩
  rw [mergedBicharacter_eq_of_lifts K12 K23 skew12 skew23 _ _ _ _ mu mv rfl rfl]
  decide

end MergedSkew

end BrauerPicardBimoduleSanity
