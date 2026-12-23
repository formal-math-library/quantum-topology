import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Endomorphisms of an object under pseudofunctors and equivalences

The category of endomorphisms of an object of a bicategory is monoidal under composition. A
pseudofunctor and conjugation by an adjoint equivalence give monoidal functors between such
categories. For the unit object of a monoidal bicategory the interchange of the tensor product
gives isomorphisms `f ≫ g ≅ g ≫ f`.

## Main definitions

* `CategoryTheory.Pseudofunctor.endFunctor`: the monoidal functor `End a ⥤ End (F a)`.
* `CategoryTheory.Bicategory.Equivalence.endFunctor`: conjugation `End b ⥤ End a`.
* `CategoryTheory.TensorUnit.endSwap`: the interchange `f ≫ g ≅ g ≫ f` on `End I`.
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace CategoryTheory.Pseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u} [Bicategory.{w, v} C]
  (F : B ⥤ᵖ C) (a : B)

/-- A pseudofunctor on the endomorphisms of an object. -/
def endFunctor : EndMonoidal a ⥤ EndMonoidal (F.obj a) where
  obj f := F.map f
  map η := F.map₂ η
  map_id f := F.map₂_id f
  map_comp η θ := F.map₂_comp η θ

/-- The monoidal structure of `endFunctor`: the composition and identity constraints. -/
instance endFunctorMonoidal : (F.endFunctor a).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (F.mapId a).symm
      μIso := fun f g => (F.mapComp f g).symm
      μIso_hom_natural_left := fun {f f'} η g => by
        change F.map₂ η ▷ F.map g ≫ (F.mapComp f' g).inv = (F.mapComp f g).inv ≫ F.map₂ (η ▷ g)
        rw [F.map₂_whisker_right]
        simp
      μIso_hom_natural_right := fun {g g'} f η => by
        change F.map f ◁ F.map₂ η ≫ (F.mapComp f g').inv = (F.mapComp f g).inv ≫ F.map₂ (f ◁ η)
        rw [F.map₂_whisker_left]
        simp
      associativity := fun f g h => by
        change (F.mapComp f g).inv ▷ F.map h ≫ (F.mapComp (f ≫ g) h).inv ≫
            F.map₂ (α_ f g h).hom =
          (α_ (F.map f) (F.map g) (F.map h)).hom ≫ F.map f ◁ (F.mapComp g h).inv ≫
            (F.mapComp f (g ≫ h)).inv
        rw [F.map₂_associator]
        simp
      left_unitality := fun f => by
        change (λ_ (F.map f)).hom =
          (F.mapId a).inv ▷ F.map f ≫ (F.mapComp (𝟙 a) f).inv ≫ F.map₂ (λ_ f).hom
        rw [F.map₂_left_unitor]
        simp
      right_unitality := fun f => by
        change (ρ_ (F.map f)).hom =
          F.map f ◁ (F.mapId a).inv ≫ (F.mapComp f (𝟙 a)).inv ≫ F.map₂ (ρ_ f).hom
        rw [F.map₂_right_unitor]
        simp }

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.Bicategory.Equivalence

variable {C : Type u} [Bicategory.{w, v} C] {a b : C} (e : Bicategory.Equivalence a b)

/-- Conjugation by an adjoint equivalence `e : a → b` on endomorphisms. -/
def endFunctor : EndMonoidal b ⥤ EndMonoidal a where
  obj f := e.hom ≫ f ≫ e.inv
  map η := e.hom ◁ η ▷ e.inv
  map_id f := by simp
  map_comp η θ := by simp

/-- The composition constraint of conjugation, which contracts `e⁻¹ ≫ e` by the counit. -/
def endFunctorCompIso (f g : b ⟶ b) :
    (e.hom ≫ f ≫ e.inv) ≫ e.hom ≫ g ≫ e.inv ≅ e.hom ≫ (f ≫ g) ≫ e.inv :=
  α_ _ _ _ ≪≫ whiskerLeftIso e.hom (α_ _ _ _ ≪≫
    whiskerLeftIso f ((α_ _ _ _).symm ≪≫ whiskerRightIso e.counit (g ≫ e.inv) ≪≫ λ_ _) ≪≫
      (α_ _ _ _).symm)

/-- The monoidal structure of conjugation. -/
instance endFunctorMonoidal : e.endFunctor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := e.unit ≪≫ whiskerLeftIso e.hom (λ_ e.inv).symm
      μIso := e.endFunctorCompIso
      μIso_hom_natural_left := fun {f f'} η g => by
        change (e.hom ◁ η ▷ e.inv) ▷ (e.hom ≫ g ≫ e.inv) ≫ (e.endFunctorCompIso f' g).hom =
          (e.endFunctorCompIso f g).hom ≫ e.hom ◁ (η ▷ g) ▷ e.inv
        calc _ = 𝟙 _ ⊗≫ e.hom ◁ (η ▷ (e.inv ≫ e.hom) ≫ f' ◁ e.counit.hom) ▷ g ▷ e.inv ⊗≫ 𝟙 _ := by
              simp only [endFunctorCompIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
                whiskerRightIso_hom]
              bicategory
          _ = 𝟙 _ ⊗≫ e.hom ◁ (f ◁ e.counit.hom ≫ η ▷ 𝟙 b) ▷ g ▷ e.inv ⊗≫ 𝟙 _ := by
              rw [← whisker_exchange]
          _ = _ := by
              simp only [endFunctorCompIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
                whiskerRightIso_hom]
              bicategory
      μIso_hom_natural_right := fun {g g'} f η => by
        change (e.hom ≫ f ≫ e.inv) ◁ (e.hom ◁ η ▷ e.inv) ≫ (e.endFunctorCompIso f g').hom =
          (e.endFunctorCompIso f g).hom ≫ e.hom ◁ (f ◁ η) ▷ e.inv
        calc _ = 𝟙 _ ⊗≫ e.hom ◁ f ◁ ((e.inv ≫ e.hom) ◁ η ≫ e.counit.hom ▷ g') ▷ e.inv ⊗≫ 𝟙 _ := by
              simp only [endFunctorCompIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
                whiskerRightIso_hom]
              bicategory
          _ = 𝟙 _ ⊗≫ e.hom ◁ f ◁ (e.counit.hom ▷ g ≫ 𝟙 b ◁ η) ▷ e.inv ⊗≫ 𝟙 _ := by
              rw [whisker_exchange]
          _ = _ := by
              simp only [endFunctorCompIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
                whiskerRightIso_hom]
              bicategory
      associativity := fun f g h => by
        change (e.endFunctorCompIso f g).hom ▷ (e.hom ≫ h ≫ e.inv) ≫
            (e.endFunctorCompIso (f ≫ g) h).hom ≫ e.hom ◁ (α_ f g h).hom ▷ e.inv =
          (α_ (e.hom ≫ f ≫ e.inv) (e.hom ≫ g ≫ e.inv) (e.hom ≫ h ≫ e.inv)).hom ≫
            (e.hom ≫ f ≫ e.inv) ◁ (e.endFunctorCompIso g h).hom ≫
            (e.endFunctorCompIso f (g ≫ h)).hom
        calc _ = 𝟙 _ ⊗≫ e.hom ◁ f ◁ (e.counit.hom ▷ (g ≫ e.inv ≫ e.hom) ≫
                𝟙 b ◁ g ◁ e.counit.hom) ▷ h ▷ e.inv ⊗≫ 𝟙 _ := by
              simp only [endFunctorCompIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
                whiskerRightIso_hom]
              bicategory
          _ = 𝟙 _ ⊗≫ e.hom ◁ f ◁ ((e.inv ≫ e.hom) ◁ g ◁ e.counit.hom ≫
                e.counit.hom ▷ (g ≫ 𝟙 b)) ▷ h ▷ e.inv ⊗≫ 𝟙 _ := by
              rw [← whisker_exchange]
          _ = _ := by
              simp only [endFunctorCompIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
                whiskerRightIso_hom]
              bicategory
      left_unitality := fun f => by
        change (λ_ (e.hom ≫ f ≫ e.inv)).hom =
          (e.unit ≪≫ whiskerLeftIso e.hom (λ_ e.inv).symm).hom ▷ (e.hom ≫ f ≫ e.inv) ≫
            (e.endFunctorCompIso (𝟙 b) f).hom ≫ e.hom ◁ (λ_ f).hom ▷ e.inv
        symm
        calc _ = 𝟙 _ ⊗≫ leftZigzag e.unit.hom e.counit.hom ▷ (f ≫ e.inv) ⊗≫ 𝟙 _ := by
              simp only [endFunctorCompIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
                whiskerRightIso_hom, leftZigzag]
              bicategory
          _ = _ := by
              rw [e.left_triangle_hom]
              bicategory
      right_unitality := fun f => by
        change (ρ_ (e.hom ≫ f ≫ e.inv)).hom =
          (e.hom ≫ f ≫ e.inv) ◁ (e.unit ≪≫ whiskerLeftIso e.hom (λ_ e.inv).symm).hom ≫
            (e.endFunctorCompIso f (𝟙 b)).hom ≫ e.hom ◁ (ρ_ f).hom ▷ e.inv
        symm
        calc _ = 𝟙 _ ⊗≫ (e.hom ≫ f) ◁ rightZigzag e.unit.hom e.counit.hom ⊗≫ 𝟙 _ := by
              simp only [endFunctorCompIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
                whiskerRightIso_hom, rightZigzag]
              bicategory
          _ = _ := by
              rw [e.right_triangle_hom]
              bicategory }

end CategoryTheory.Bicategory.Equivalence

namespace CategoryTheory.TensorUnit

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} (U : TensorUnit S)

variable (θ : U.lApp U.unit ≅ U.rApp U.unit) (f g : U.unit ⟶ U.unit)

/-- The composite `f ≫ g` read on `I ⊗ I`: `f` on the left factor, `g` on the right. -/
def endTensorLeftFirst : U.rApp U.unit ≫ f ≫ g ≅ S.tensorHom f g ≫ U.rApp U.unit :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (U.rNat f).symm g ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (whiskerRightIso θ.symm g ≪≫ (U.lNat g).symm ≪≫ whiskerLeftIso _ θ) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (tensorator S.tensor f (𝟙 _) (𝟙 _) g ≪≫ S.tensorHomIso (ρ_ f) (λ_ g)) _

/-- The composite `g ≫ f` read on `I ⊗ I`: `f` on the left factor, `g` on the right. -/
def endTensorRightFirst : U.rApp U.unit ≫ g ≫ f ≅ S.tensorHom f g ≫ U.rApp U.unit :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerRightIso θ.symm g ≪≫ (U.lNat g).symm ≪≫
    whiskerLeftIso _ θ) f ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (U.rNat f).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (tensorator S.tensor (𝟙 _) f g (𝟙 _) ≪≫ S.tensorHomIso (λ_ f) (ρ_ g)) _

/-- The interchange isomorphism `f ≫ g ≅ g ≫ f` of two endomorphisms of the unit object: both
composites are `f ⊗ g` carried along the right unitor of the unit, the left unitor being
identified with it by `θ`. -/
def endSwap : f ≫ g ≅ g ≫ f :=
  (λ_ _).symm ≪≫ whiskerRightIso (U.rCounitIso U.unit).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (U.endTensorLeftFirst θ f g ≪≫ (U.endTensorRightFirst θ f g).symm) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (U.rCounitIso U.unit) _ ≪≫ λ_ _

end CategoryTheory.TensorUnit
