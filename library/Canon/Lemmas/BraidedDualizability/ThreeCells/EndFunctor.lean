/-
Endomorphism categories of equivalent objects and of images under pseudofunctors.
-/
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Bicategory.Product
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Monoidal functors between endomorphism categories

A pseudofunctor is monoidal on the endomorphisms of an object; so is a pseudofunctor of two
variables, on pairs of endomorphisms. Conjugation along an equivalence is a monoidal equivalence.
-/

namespace BraidedDualizability.ThreeCells

open CategoryTheory Bicategory Category
open scoped CategoryTheory.Prod

universe w v u w' v' u' w'' v'' u''

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u'} [Bicategory.{w', v'} C]

/-- The action of a pseudofunctor on the endomorphisms of an object. -/
def endFunctor (F : B ⥤ᵖ C) (a : B) : (a ⟶ a) ⥤ (F.obj a ⟶ F.obj a) :=
  F.toPrelaxFunctor.mapFunctor a a

/-- A pseudofunctor is monoidal on the endomorphisms of an object. -/
@[reducible]
noncomputable def endFunctorMonoidal (F : B ⥤ᵖ C) (a : B) : (endFunctor F a).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (F.mapId a).symm
      μIso f g := (F.mapComp f g).symm
      μIso_hom_natural_left η g := by
        change F.map₂ η ▷ F.map g ≫ _ = _ ≫ F.map₂ (η ▷ g)
        simp [F.map₂_whisker_right]
      μIso_hom_natural_right f η := by
        change F.map f ◁ F.map₂ η ≫ _ = _ ≫ F.map₂ (f ◁ η)
        simp [F.map₂_whisker_left]
      associativity f g h := by
        change (F.mapComp f g).inv ▷ F.map h ≫ (F.mapComp (f ≫ g) h).inv ≫
          F.map₂ (α_ f g h).hom = (α_ _ _ _).hom ≫ F.map f ◁ (F.mapComp g h).inv ≫
            (F.mapComp f (g ≫ h)).inv
        simp [F.map₂_associator]
      left_unitality f := by
        change (λ_ (F.map f)).hom = (F.mapId a).inv ▷ F.map f ≫ (F.mapComp (𝟙 a) f).inv ≫
          F.map₂ (λ_ f).hom
        simp [F.map₂_left_unitor]
      right_unitality f := by
        change (ρ_ (F.map f)).hom = F.map f ◁ (F.mapId a).inv ≫ (F.mapComp f (𝟙 a)).inv ≫
          F.map₂ (ρ_ f).hom
        simp [F.map₂_right_unitor] }

section Conjugation

variable {a b : C} (e : a ≌ b)

/-- Conjugation along an equivalence. -/
def conjEndFunctor : (b ⟶ b) ⥤ (a ⟶ a) where
  obj f := e.hom ≫ f ≫ e.inv
  map η := e.hom ◁ η ▷ e.inv

/-- The comparison of a conjugated composite with the composite of the conjugates. -/
def conjEndComp (f g : b ⟶ b) :
    (e.hom ≫ f ≫ e.inv) ≫ e.hom ≫ g ≫ e.inv ≅ e.hom ≫ (f ≫ g) ≫ e.inv :=
  (α_ _ _ _) ≪≫ whiskerLeftIso e.hom ((α_ _ _ _) ≪≫ whiskerLeftIso f
    ((α_ _ _ _).symm ≪≫ whiskerRightIso e.counit _ ≪≫ λ_ _) ≪≫ (α_ _ _ _).symm)

/-- The comparison of the conjugated identity with the identity. -/
def conjEndId : 𝟙 a ≅ e.hom ≫ 𝟙 b ≫ e.inv :=
  e.unit ≪≫ whiskerLeftIso e.hom (λ_ e.inv).symm

/-- The comparison of conjugated composites is natural in the first factor. -/
theorem conjEndComp_natural_left {f f' : b ⟶ b} (η : f ⟶ f') (g : b ⟶ b) :
    (e.hom ◁ η ▷ e.inv) ▷ (e.hom ≫ g ≫ e.inv) ≫ (conjEndComp e f' g).hom =
      (conjEndComp e f g).hom ≫ e.hom ◁ (η ▷ g) ▷ e.inv := by
  simp only [conjEndComp, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ e.hom ◁ (η ▷ ((e.inv ≫ e.hom) ≫ g ≫ e.inv) ≫
        f' ◁ e.counit.hom ▷ (g ≫ e.inv)) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- The comparison of conjugated composites is natural in the second factor. -/
theorem conjEndComp_natural_right (f : b ⟶ b) {g g' : b ⟶ b} (η : g ⟶ g') :
    (e.hom ≫ f ≫ e.inv) ◁ (e.hom ◁ η ▷ e.inv) ≫ (conjEndComp e f g').hom =
      (conjEndComp e f g).hom ≫ e.hom ◁ (f ◁ η) ▷ e.inv := by
  simp only [conjEndComp, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ e.hom ◁ f ◁ ((e.inv ≫ e.hom) ◁ η ≫ e.counit.hom ▷ g') ▷ e.inv ⊗≫
        𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- The comparison of conjugated composites is associative. -/
theorem conjEndComp_assoc (f g h : b ⟶ b) :
    (conjEndComp e f g).hom ▷ (e.hom ≫ h ≫ e.inv) ≫ (conjEndComp e (f ≫ g) h).hom ≫
        e.hom ◁ (α_ f g h).hom ▷ e.inv =
      (α_ _ _ _).hom ≫ (e.hom ≫ f ≫ e.inv) ◁ (conjEndComp e g h).hom ≫
        (conjEndComp e f (g ≫ h)).hom := by
  simp only [conjEndComp, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ e.hom ◁ f ◁ (e.counit.hom ▷ (g ≫ e.inv ≫ e.hom) ≫
        𝟙 b ◁ g ◁ e.counit.hom) ▷ (h ≫ e.inv) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- The comparison of conjugated composites is unital on the left. -/
theorem conjEndComp_id_left (f : b ⟶ b) :
    (λ_ (e.hom ≫ f ≫ e.inv)).hom = (conjEndId e).hom ▷ (e.hom ≫ f ≫ e.inv) ≫
      (conjEndComp e (𝟙 b) f).hom ≫ e.hom ◁ (λ_ f).hom ▷ e.inv := by
  simp only [conjEndComp, conjEndId, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
    whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ ((λ_ e.hom).hom ≫ (ρ_ e.hom).inv) ▷ (f ≫ e.inv) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← e.left_triangle_hom, leftZigzag]; bicategory

/-- The comparison of conjugated composites is unital on the right. -/
theorem conjEndComp_id_right (f : b ⟶ b) :
    (ρ_ (e.hom ≫ f ≫ e.inv)).hom = (e.hom ≫ f ≫ e.inv) ◁ (conjEndId e).hom ≫
      (conjEndComp e f (𝟙 b)).hom ≫ e.hom ◁ (ρ_ f).hom ▷ e.inv := by
  simp only [conjEndComp, conjEndId, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
    whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ (e.hom ≫ f) ◁ ((ρ_ e.inv).hom ≫ (λ_ e.inv).inv) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← e.right_triangle_hom, rightZigzag]; bicategory

/-- Conjugation along an equivalence is monoidal. -/
@[reducible]
noncomputable def conjEndFunctorMonoidal : (conjEndFunctor e).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := conjEndId e
      μIso := conjEndComp e
      μIso_hom_natural_left := conjEndComp_natural_left e
      μIso_hom_natural_right f η := conjEndComp_natural_right e f η
      associativity := conjEndComp_assoc e
      left_unitality := conjEndComp_id_left e
      right_unitality := conjEndComp_id_right e }

/-- Conjugation along an equivalence is an equivalence. -/
theorem isEquivalence_conjEndFunctor : (conjEndFunctor e).IsEquivalence := by
  let α : ∀ f : b ⟶ b, e.inv ≫ (e.hom ≫ f ≫ e.inv) ≫ e.hom ≅ f := fun f =>
    (α_ _ _ _).symm ≪≫ whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso e.counit _ ≪≫ λ_ _) _
      ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso f e.counit ≪≫ ρ_ f
  let β : ∀ f : a ⟶ a, e.hom ≫ (e.inv ≫ f ≫ e.hom) ≫ e.inv ≅ f := fun f =>
    (α_ _ _ _).symm ≪≫ whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso e.unit.symm _ ≪≫ λ_ _) _
      ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso f e.unit.symm ≪≫ ρ_ f
  refine (CategoryTheory.Equivalence.mk (conjEndFunctor e)
    { obj := fun f => e.inv ≫ f ≫ e.hom, map := fun η => e.inv ◁ η ▷ e.hom }
    (NatIso.ofComponents (fun f => (α f).symm) fun {f g} η => ?_)
    (NatIso.ofComponents β fun {f g} η => ?_)).isEquivalence_functor
  · change η ≫ (α g).inv = (α f).inv ≫ e.inv ◁ (e.hom ◁ η ▷ e.inv) ▷ e.hom
    rw [Iso.eq_inv_comp, ← assoc, Iso.comp_inv_eq]
    simp only [α, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    symm
    calc _ = 𝟙 _ ⊗≫ ((e.inv ≫ e.hom) ◁ η ≫ e.counit.hom ▷ g) ▷ (e.inv ≫ e.hom) ⊗≫
          g ◁ e.counit.hom ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ e.counit.hom ▷ (f ≫ e.inv ≫ e.hom) ⊗≫
          (η ▷ (e.inv ≫ e.hom) ≫ g ◁ e.counit.hom) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; bicategory
      _ = _ := by rw [← whisker_exchange]; bicategory
  · change e.hom ◁ (e.inv ◁ η ▷ e.hom) ▷ e.inv ≫ (β g).hom = (β f).hom ≫ η
    simp only [β, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    calc _ = 𝟙 _ ⊗≫ ((e.hom ≫ e.inv) ◁ η ≫ e.unit.inv ▷ g) ▷ (e.hom ≫ e.inv) ⊗≫
          g ◁ e.unit.inv ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ e.unit.inv ▷ (f ≫ e.hom ≫ e.inv) ⊗≫
          (η ▷ (e.hom ≫ e.inv) ≫ g ◁ e.unit.inv) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; bicategory
      _ = _ := by rw [← whisker_exchange]; bicategory

end Conjugation

end BraidedDualizability.ThreeCells
