import Canon.CategoryTheory.Monoidal.Fusion.FrobeniusPerron
import Canon.RingTheory.WittVector.PTypical


universe w v u v' u' v₂ u₂ v₃ u₃ v₄ u₄ v₅ u₅

namespace CategoryTheory

open MonoidalCategory Limits

def MonoidalCategory.IsNondegenerate (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [Preadditive C] [Linear k C] [LeftRigidCategory C] : Prop :=
  ∀ p : End (𝟙_ C), IsIdempotentElem p → p ≠ 0 →
    (∀ e : End (𝟙_ C), IsIdempotentElem e → e * p = e → e = 0 ∨ e = p) →
    ∃ q : End (𝟙_ C), IsIdempotentElem q ∧ q ≠ 0 ∧
      (∀ e : End (𝟙_ C), IsIdempotentElem e → e * q = e → e = 0 ∨ e = q) ∧
      (∃ X : C, TensorCat.componentSubcategory p q X ∧ ¬ IsZero X) ∧ componentGlobalDim k q q ≠ 0

structure FusionCategoryOver (R : Type w) [CommRing R] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear R C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear R C] [RigidCategory C] [HasFiniteBiproducts C] where
  ι : Type
  [finite : Finite ι]
  X : ι → C
  one : ι
  nonempty_iso_unit : Nonempty (X one ≅ 𝟙_ C)
  bijective_smul_id (i : ι) : Function.Bijective fun c : R => c • 𝟙 (X i)
  subsingleton_hom (i j : ι) : i ≠ j → Subsingleton (X i ⟶ X j)
  exists_iso_biproduct (A : C) : ∃ (n : ℕ) (f : Fin n → ι), Nonempty (A ≅ ⨁ fun m => X (f m))

attribute [instance] FusionCategoryOver.finite

structure TensorFunctorOver (R : Type w) [CommRing R] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear R C] [MonoidalCategory C] (D : Type u') [Category.{v'} D]
    [Preadditive D] [Linear R D] [MonoidalCategory D] where
  toFunctor : C ⥤ D
  [monoidal : toFunctor.Monoidal]
  [additive : toFunctor.Additive]
  [linear : toFunctor.Linear R]

attribute [instance] TensorFunctorOver.monoidal TensorFunctorOver.additive
  TensorFunctorOver.linear

structure ModuleCategoryOver (R : Type w) [CommRing R] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear R C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear R C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear R M]
    [HasFiniteBiproducts M] [MonoidalLeftAction C M] where
  [isLinearLeftAction : IsLinearLeftAction R C M]
  ι : Type
  [finite : Finite ι]
  N : ι → M
  bijective_smul_id (i : ι) : Function.Bijective fun c : R => c • 𝟙 (N i)
  subsingleton_hom (i j : ι) : i ≠ j → Subsingleton (N i ⟶ N j)
  exists_iso_biproduct (A : M) : ∃ (n : ℕ) (f : Fin n → ι), Nonempty (A ≅ ⨁ fun m => N (f m))

attribute [instance] ModuleCategoryOver.finite

structure WittVectorLift (p : ℕ) [Fact p.Prime] (k : Type w) [Field k] [CharP k p]
    [PerfectRing k p] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] (C' : Type u') [Category.{v'} C'] [Preadditive C']
    [Linear (WittVector p k) C'] [MonoidalCategory C'] [MonoidalPreadditive C']
    [MonoidalLinear (WittVector p k) C'] [RigidCategory C'] [HasFiniteBiproducts C'] where
  fusion : FusionCategoryOver (WittVector p k) C'
  reduction : C' ⥤ C
  [monoidal : reduction.Monoidal]
  [additive : reduction.Additive]
  map_smul {X Y : C'} (c : WittVector p k) (f : X ⟶ Y) :
    reduction.map (c • f) = WittVector.constantCoeff c • reduction.map f
  [full : reduction.Full]
  [essSurj : reduction.EssSurj]
  map_eq_zero_iff {X Y : C'} (f : X ⟶ Y) :
    reduction.map f = 0 ↔ ∃ g : X ⟶ Y, f = (p : WittVector p k) • g

attribute [instance] WittVectorLift.monoidal WittVectorLift.additive WittVectorLift.full
  WittVectorLift.essSurj

variable {p : ℕ} [Fact p.Prime] {k : Type w} [Field k] [CharP k p] [PerfectRing k p]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear (WittVector p k) C']
  [MonoidalCategory C'] [MonoidalPreadditive C'] [MonoidalLinear (WittVector p k) C']
  [RigidCategory C'] [HasFiniteBiproducts C']
  {D' : Type u₃} [Category.{v₃} D'] [Preadditive D'] [Linear (WittVector p k) D']
  [MonoidalCategory D'] [MonoidalPreadditive D'] [MonoidalLinear (WittVector p k) D']
  [RigidCategory D'] [HasFiniteBiproducts D']

structure TensorFunctorOver.WittVectorLift (F : TensorFunctorOver k C D)
    (L : CategoryTheory.WittVectorLift p k C C') (M : CategoryTheory.WittVectorLift p k D D') where
  lift : TensorFunctorOver (WittVector p k) C' D'
  iso : lift.toFunctor ⋙ M.reduction ≅ L.reduction ⋙ F.toFunctor
  isMonoidal : NatTrans.IsMonoidal iso.hom

open MonoidalLeftAction in
structure ModuleCategoryOver.WittVectorLift (L : CategoryTheory.WittVectorLift p k C C')
    (M : Type u₄) [Category.{v₄} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
    (M' : Type u₅) [Category.{v₅} M'] [Preadditive M'] [Linear (WittVector p k) M']
    [HasFiniteBiproducts M'] [MonoidalLeftAction C' M'] where
  module : ModuleCategoryOver (WittVector p k) C' M'
  reduction : M' ⥤ M
  [additive : reduction.Additive]
  map_smul {N N' : M'} (c : WittVector p k) (f : N ⟶ N') :
    reduction.map (c • f) = WittVector.constantCoeff c • reduction.map f
  [full : reduction.Full]
  [essSurj : reduction.EssSurj]
  map_eq_zero_iff {N N' : M'} (f : N ⟶ N') :
    reduction.map f = 0 ↔ ∃ g : N ⟶ N', f = (p : WittVector p k) • g
  actionIso (X : C') (N : M') :
    reduction.obj (X ⊙ₗ N) ≅ L.reduction.obj X ⊙ₗ reduction.obj N
  actionIso_hom_naturality_left {X X' : C'} (f : X ⟶ X') (N : M') :
    reduction.map (f ⊵ₗ N) ≫ (actionIso X' N).hom =
      (actionIso X N).hom ≫ L.reduction.map f ⊵ₗ reduction.obj N
  actionIso_hom_naturality_right (X : C') {N N' : M'} (g : N ⟶ N') :
    reduction.map (X ⊴ₗ g) ≫ (actionIso X N').hom =
      (actionIso X N).hom ≫ L.reduction.obj X ⊴ₗ reduction.map g
  actionIso_hom_assoc (X Y : C') (N : M') :
    (actionIso (X ⊗ Y) N).hom ≫ Functor.OplaxMonoidal.δ L.reduction X Y ⊵ₗ reduction.obj N ≫
        (αₗ _ _ _).hom =
      reduction.map (αₗ X Y N).hom ≫ (actionIso X (Y ⊙ₗ N)).hom ≫
        L.reduction.obj X ⊴ₗ (actionIso Y N).hom
  actionIso_hom_unit (N : M') :
    reduction.map (λₗ N).hom = (actionIso (𝟙_ C') N).hom ≫
      Functor.OplaxMonoidal.η L.reduction ⊵ₗ reduction.obj N ≫ (λₗ (reduction.obj N)).hom

attribute [instance] ModuleCategoryOver.WittVectorLift.additive
  ModuleCategoryOver.WittVectorLift.full ModuleCategoryOver.WittVectorLift.essSurj

end CategoryTheory
