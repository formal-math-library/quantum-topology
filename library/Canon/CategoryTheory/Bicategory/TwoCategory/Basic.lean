/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Bicategory/InducedBicategory.lean
  Copyright (c) 2025 Calle Sönne. Authors: Calle Sönne
-/
import Canon.CategoryTheory.Bicategory.Basic
import Canon.CategoryTheory.Quotient.KrullSchmidt
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Bicategory.Opposites
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# 2-categories of categories with structure

The bicategories of additive, abelian, finite-length and triangulated categories, each with its own
1-morphisms and 2-morphisms, and some properties of pseudofunctors.

The 2-category of `k`-linear categories, in which neither a zero object nor direct sums are asked
for, is `CategoryTheory.LinearCat`, of `Canon.CategoryTheory.Presentable.LocallyFinitelyPresentable`.
-/

universe w v u u₁ w₁ v₁ w₂ v₂ u₂

namespace CategoryTheory

open Limits

namespace Bicategory

variable {B : Type u₁} {C : Type u} [Bicategory.{w, v} C]

variable (F : B → C) in
structure InducedHomClass where
  mem : ∀ {a b : B}, (F a ⟶ F b) → Prop
  id_mem : ∀ a : B, mem (𝟙 (F a))
  comp_mem : ∀ {a b c : B} {f : F a ⟶ F b} {g : F b ⟶ F c}, mem f → mem g → mem (f ≫ g)

@[nolint unusedArguments]
def LocallyInduced {F : B → C} (_W : InducedHomClass F) : Type u₁ := B

namespace LocallyInduced

variable {F : B → C} {W : InducedHomClass F}

@[ext]
structure Hom (X Y : LocallyInduced W) where
  hom : F X ⟶ F Y
  mem : W.mem hom

@[simps id_hom comp_hom]
instance categoryStruct : CategoryStruct (LocallyInduced W) where
  Hom := Hom
  id X := ⟨𝟙 (F X), W.id_mem X⟩
  comp f g := ⟨f.hom ≫ g.hom, W.comp_mem f.mem g.mem⟩

@[ext]
structure Hom₂ {X Y : LocallyInduced W} (f g : X ⟶ Y) where
  hom : f.hom ⟶ g.hom

@[simps!]
instance homCategory (X Y : LocallyInduced W) : Category (X ⟶ Y) where
  Hom f g := Hom₂ f g
  id f := ⟨𝟙 f.hom⟩
  comp η θ := ⟨η.hom ≫ θ.hom⟩



@[ext]
lemma hom₂_ext {X Y : LocallyInduced W} {f g : X ⟶ Y} {η θ : f ⟶ g} (h : η.hom = θ.hom) :
    η = θ :=
  Hom₂.ext h



@[simps!]
def isoMk {X Y : LocallyInduced W} {f g : X ⟶ Y} (e : f.hom ≅ g.hom) : f ≅ g where
  hom := ⟨e.hom⟩
  inv := ⟨e.inv⟩

@[simps!]
instance bicategory : Bicategory (LocallyInduced W) where
  whiskerLeft h g g' η := (⟨h.hom ◁ Hom₂.hom η⟩ : Hom₂ (h ≫ g) (h ≫ g'))
  whiskerRight {_ _ _} {f f'} η h := (⟨Hom₂.hom η ▷ h.hom⟩ : Hom₂ (f ≫ h) (f' ≫ h))
  associator {a b c d} x y z := isoMk (f := (x ≫ y) ≫ z) (g := x ≫ y ≫ z) (α_ x.hom y.hom z.hom)
  leftUnitor {a b} x := isoMk (f := 𝟙 a ≫ x) (g := x) (λ_ x.hom)
  rightUnitor {a b} x := isoMk (f := x ≫ 𝟙 b) (g := x) (ρ_ x.hom)
  whisker_exchange η θ := by ext; exact whisker_exchange (Hom₂.hom η) (Hom₂.hom θ)
  id_whiskerLeft η := by ext; exact id_whiskerLeft (Hom₂.hom η)
  comp_whiskerLeft f g _ _ η := by ext; exact comp_whiskerLeft f.hom g.hom (Hom₂.hom η)
  whiskerRight_id η := by ext; exact whiskerRight_id (Hom₂.hom η)

end LocallyInduced

structure Co (B : Type u₁) where
  unco : B

instance Co.bicategory : Bicategory.{w, v} (Co C) where
  Hom a b := (a.unco ⟶ b.unco)ᵒᵖ
  id a := .op (𝟙 a.unco)
  comp f g := .op (f.unop ≫ g.unop)
  homCategory a b := inferInstanceAs (Category (a.unco ⟶ b.unco)ᵒᵖ)
  whiskerLeft f _ _ η := (f.unop ◁ η.unop).op
  whiskerRight η h := (η.unop ▷ h.unop).op
  associator f g h := (α_ f.unop g.unop h.unop).symm.op
  leftUnitor f := (λ_ f.unop).symm.op
  rightUnitor f := (ρ_ f.unop).symm.op
  whiskerLeft_id _ _ := Quiver.Hom.unop_inj (by simp only [unop_id, whiskerLeft_id, op_id])
  whiskerLeft_comp _ _ _ _ _ _ := Quiver.Hom.unop_inj (by
    simp only [unop_comp, whiskerLeft_comp, op_comp, Quiver.Hom.unop_op])
  id_whiskerLeft _ := Quiver.Hom.unop_inj (by
    simp only [id_whiskerLeft, op_comp, Opposite.op_unop, Quiver.Hom.op_unop, Category.assoc,
      unop_comp, Quiver.Hom.unop_op, Iso.op_symm, Iso.symm_hom, Iso.op_inv, Iso.symm_inv,
      Iso.op_hom])
  comp_whiskerLeft _ _ _ _ _ := Quiver.Hom.unop_inj (by
    simp only [comp_whiskerLeft, op_comp, Category.assoc, unop_comp, Quiver.Hom.unop_op,
      Iso.op_symm, Iso.symm_hom, Iso.op_inv, Iso.symm_inv, Iso.op_hom])
  id_whiskerRight _ _ := Quiver.Hom.unop_inj (by simp only [unop_id, id_whiskerRight, op_id])
  comp_whiskerRight _ _ _ := Quiver.Hom.unop_inj (by
    simp only [unop_comp, comp_whiskerRight, op_comp, Quiver.Hom.unop_op])
  whiskerRight_id _ := Quiver.Hom.unop_inj (by
    simp only [whiskerRight_id, op_comp, Opposite.op_unop, Quiver.Hom.op_unop, Category.assoc,
      unop_comp, Quiver.Hom.unop_op, Iso.op_symm, Iso.symm_hom, Iso.op_inv, Iso.symm_inv,
      Iso.op_hom])
  whiskerRight_comp _ _ _ := Quiver.Hom.unop_inj (by
    simp only [whiskerRight_comp, op_comp, Category.assoc, unop_comp, Quiver.Hom.unop_op,
      Iso.op_symm, Iso.symm_inv, Iso.op_hom, Iso.symm_hom, Iso.op_inv])
  whisker_assoc _ _ _ _ _ := Quiver.Hom.unop_inj (by
    simp only [Quiver.Hom.unop_op, whisker_assoc, op_comp, Category.assoc, unop_comp,
      Iso.op_symm, Iso.symm_hom, Iso.op_inv, Iso.symm_inv, Iso.op_hom])
  whisker_exchange _ _ := Quiver.Hom.unop_inj (by
    simp only [unop_comp, Quiver.Hom.unop_op, whisker_exchange])
  pentagon _ _ _ _ := Quiver.Hom.unop_inj (by
    simp only [Iso.op_symm, Iso.symm_hom, Iso.op_inv, Quiver.Hom.unop_op, unop_comp,
      Category.assoc, pentagon_inv])
  triangle _ _ := Quiver.Hom.unop_inj (by
    simp only [Iso.op_symm, Iso.symm_hom, Iso.op_inv, Opposite.op_unop, Quiver.Hom.unop_op,
      unop_comp, triangle_assoc_comp_left_inv])

structure HomotopyCategory (B : Type u₁) where
  as : B

instance HomotopyCategory.category : Category.{v} (HomotopyCategory C) where
  Hom a b := _root_.Quotient (isIsomorphicSetoid (a.as ⟶ b.as))
  id a := _root_.Quotient.mk _ (𝟙 a.as)
  comp := _root_.Quotient.map₂ (· ≫ ·) (by
    rintro _ _ ⟨e⟩ _ _ ⟨e'⟩; exact ⟨whiskerRightIso e _ ≪≫ whiskerLeftIso _ e'⟩)
  id_comp := by rintro _ _ ⟨f⟩; exact _root_.Quotient.sound ⟨λ_ f⟩
  comp_id := by rintro _ _ ⟨f⟩; exact _root_.Quotient.sound ⟨ρ_ f⟩
  assoc := by rintro _ _ _ _ ⟨f⟩ ⟨g⟩ ⟨h⟩; exact _root_.Quotient.sound ⟨α_ f g h⟩

def HomotopyCategory.homMk {a b : C} (f : a ⟶ b) :
    (⟨a⟩ : HomotopyCategory C) ⟶ ⟨b⟩ :=
  _root_.Quotient.mk _ f

end Bicategory

structure AdditiveCat where
  carrier : Cat.{v, u}
  [preadditive : Preadditive carrier]
  [hasFiniteBiproducts : HasFiniteBiproducts carrier]

attribute [instance] AdditiveCat.preadditive AdditiveCat.hasFiniteBiproducts

@[nolint unusedArguments]
def Functor.IsSplitExact {A : Type u₁} {B : Type u₂} [Category.{v₁} A] [Category.{v₂} B]
    [Preadditive A] [Preadditive B] [HasFiniteBiproducts A] [HasFiniteBiproducts B]
    (F : A ⥤ B) : Prop :=
  ∃ _ : F.PreservesZeroMorphisms,
    ∀ S : ShortComplex A, Nonempty S.Splitting → Nonempty (S.map F).Splitting

theorem Functor.isSplitExact_iff_additive {A : Type u₁} {B : Type u₂} [Category.{v₁} A]
    [Category.{v₂} B] [Preadditive A] [Preadditive B] [HasFiniteBiproducts A]
    [HasFiniteBiproducts B] (F : A ⥤ B) : F.IsSplitExact ↔ F.Additive := by
  have := hasBinaryBiproducts_of_finite_biproducts A
  have := hasBinaryBiproducts_of_finite_biproducts B
  constructor
  · rintro ⟨_, hF⟩
    have : PreservesBinaryBiproducts F := ⟨fun {X Y} => by
      obtain ⟨σ⟩ := hF _ ⟨ShortComplex.Splitting.ofHasBinaryBiproduct X Y⟩
      let r : F.obj (X ⊞ Y) ⟶ F.obj X := σ.r
      let s : F.obj Y ⟶ F.obj (X ⊞ Y) := σ.s
      have hσ : r ≫ F.map (biprod.inl : X ⟶ X ⊞ Y) + F.map (biprod.snd : X ⊞ Y ⟶ Y) ≫ s =
          𝟙 _ := σ.id
      clear_value r s
      have : Mono (biprodComparison F X Y) := by
        refine Preadditive.mono_of_cancel_zero _ fun {Z} h hh => ?_
        have h1 : h ≫ F.map biprod.fst = 0 := by
          simpa using hh =≫ biprod.fst
        have h2 : h ≫ F.map biprod.snd = 0 := by
          simpa using hh =≫ biprod.snd
        have hid : h ≫ r ≫ F.map (biprod.inl : X ⟶ X ⊞ Y) = h := by
          have e := congrArg (fun φ => h ≫ φ) hσ
          simp only [Preadditive.comp_add, Category.comp_id] at e
          rw [reassoc_of% h2, zero_comp, add_zero] at e
          exact e
        have hr : h ≫ r = 0 := by
          calc h ≫ r = h ≫ r ≫ F.map (biprod.inl : X ⟶ X ⊞ Y) ≫ F.map biprod.fst := by
                rw [← F.map_comp, biprod.inl_fst, F.map_id, Category.comp_id]
            _ = 0 := by rw [reassoc_of% hid, h1]
        rw [← hid, reassoc_of% hr, zero_comp]
      exact preservesBinaryBiproduct_of_mono_biprodComparison F⟩
    exact Functor.additive_of_preservesBinaryBiproducts F
  · intro _
    exact ⟨inferInstance, fun S ⟨σ⟩ => ⟨σ.map F⟩⟩

def AdditiveCat.homClass : Bicategory.InducedHomClass AdditiveCat.carrier.{v, u} where
  mem f := f.toFunctor.Additive
  id_mem a := inferInstanceAs (Functor.Additive (𝟭 a.carrier))
  comp_mem {_ _ _ f g} _ _ := inferInstanceAs (Functor.Additive (f.toFunctor ⋙ g.toFunctor))

theorem AdditiveCat.homClass_mem_iff {a b : AdditiveCat.{v, u}} (f : a.carrier ⟶ b.carrier) :
    AdditiveCat.homClass.mem f ↔ f.toFunctor.IsSplitExact :=
  (Functor.isSplitExact_iff_additive f.toFunctor).symm

@[simps! id_hom comp_hom homCategory_id_hom homCategory_comp_hom whiskerLeft_hom whiskerRight_hom
  associator_hom_hom associator_inv_hom leftUnitor_hom_hom leftUnitor_inv_hom rightUnitor_hom_hom
  rightUnitor_inv_hom]
instance AdditiveCat.bicategory : Bicategory AdditiveCat.{v, u} :=
  inferInstanceAs (Bicategory (Bicategory.LocallyInduced AdditiveCat.homClass.{v, u}))



@[ext]
lemma AdditiveCat.hom_ext {A B : AdditiveCat.{v, u}} {f g : A ⟶ B} (h : f.hom = g.hom) : f = g :=
  Bicategory.LocallyInduced.Hom.ext h

@[ext]
lemma AdditiveCat.hom₂_ext {A B : AdditiveCat.{v, u}} {f g : A ⟶ B} {η θ : f ⟶ g}
    (h : Bicategory.LocallyInduced.Hom₂.hom η = Bicategory.LocallyInduced.Hom₂.hom θ) : η = θ :=
  Bicategory.LocallyInduced.Hom₂.ext h



structure AbelianCat where
  carrier : Cat.{v, u}
  [abelian : Abelian carrier]

attribute [instance] AbelianCat.abelian

def AbelianCat.homClass : Bicategory.InducedHomClass AbelianCat.carrier.{v, u} where
  mem f := PreservesFiniteLimits f.toFunctor ∧ PreservesFiniteColimits f.toFunctor
  id_mem a := ⟨⟨fun _ _ _ => inferInstanceAs (PreservesLimitsOfShape _ (𝟭 a.carrier))⟩,
    ⟨fun _ _ _ => inferInstanceAs (PreservesColimitsOfShape _ (𝟭 a.carrier))⟩⟩
  comp_mem {_ _ _ f g} := fun ⟨_, _⟩ ⟨_, _⟩ =>
    ⟨comp_preservesFiniteLimits f.toFunctor g.toFunctor,
      comp_preservesFiniteColimits f.toFunctor g.toFunctor⟩

@[simps! id_hom comp_hom homCategory_id_hom homCategory_comp_hom whiskerLeft_hom whiskerRight_hom
  associator_hom_hom associator_inv_hom leftUnitor_hom_hom leftUnitor_inv_hom rightUnitor_hom_hom
  rightUnitor_inv_hom]
instance AbelianCat.bicategory : Bicategory AbelianCat.{v, u} :=
  inferInstanceAs (Bicategory (Bicategory.LocallyInduced AbelianCat.homClass.{v, u}))



@[ext]
lemma AbelianCat.hom_ext {A B : AbelianCat.{v, u}} {f g : A ⟶ B} (h : f.hom = g.hom) : f = g :=
  Bicategory.LocallyInduced.Hom.ext h

@[ext]
lemma AbelianCat.hom₂_ext {A B : AbelianCat.{v, u}} {f g : A ⟶ B} {η θ : f ⟶ g}
    (h : Bicategory.LocallyInduced.Hom₂.hom η = Bicategory.LocallyInduced.Hom₂.hom θ) : η = θ :=
  Bicategory.LocallyInduced.Hom₂.ext h



structure FiniteLengthCat (k : Type w) [Field k] where
  carrier : Cat.{v, u}
  [abelian : Abelian carrier]
  [linear : Linear k carrier]
  [isJordanHolder : IsJordanHolderCategory carrier]
  endo_simple : ∀ (V : carrier) [Simple V] (f : V ⟶ V), ∃! c : k, f = c • 𝟙 V

attribute [instance] FiniteLengthCat.abelian FiniteLengthCat.linear FiniteLengthCat.isJordanHolder

def FiniteLengthCat.homClass (k : Type w) [Field k] :
    Bicategory.InducedHomClass (FiniteLengthCat.carrier.{w, v, u} (k := k)) where
  mem f := (f.toFunctor.Additive ∧ f.toFunctor.Linear k) ∧
    PreservesFiniteLimits f.toFunctor ∧ PreservesFiniteColimits f.toFunctor
  id_mem a := ⟨⟨inferInstanceAs (Functor.Additive (𝟭 a.carrier)),
    inferInstanceAs (Functor.Linear k (𝟭 a.carrier))⟩,
    ⟨fun _ _ _ => inferInstanceAs (PreservesLimitsOfShape _ (𝟭 a.carrier))⟩,
    ⟨fun _ _ _ => inferInstanceAs (PreservesColimitsOfShape _ (𝟭 a.carrier))⟩⟩
  comp_mem {_ _ _ f g} := fun ⟨⟨_, _⟩, _, _⟩ ⟨⟨_, _⟩, _, _⟩ =>
    ⟨⟨inferInstanceAs (Functor.Additive (f.toFunctor ⋙ g.toFunctor)),
      inferInstanceAs (Functor.Linear k (f.toFunctor ⋙ g.toFunctor))⟩,
      comp_preservesFiniteLimits f.toFunctor g.toFunctor,
      comp_preservesFiniteColimits f.toFunctor g.toFunctor⟩

@[simps! id_hom comp_hom homCategory_id_hom homCategory_comp_hom whiskerLeft_hom whiskerRight_hom
  associator_hom_hom associator_inv_hom leftUnitor_hom_hom leftUnitor_inv_hom rightUnitor_hom_hom
  rightUnitor_inv_hom]
instance FiniteLengthCat.bicategory (k : Type w) [Field k] :
    Bicategory (FiniteLengthCat.{w, v, u} k) :=
  inferInstanceAs (Bicategory (Bicategory.LocallyInduced (FiniteLengthCat.homClass.{w, v, u} k)))



@[ext]
lemma FiniteLengthCat.hom_ext {k : Type w} [Field k] {A B : FiniteLengthCat.{w, v, u} k}
    {f g : A ⟶ B} (h : f.hom = g.hom) : f = g :=
  Bicategory.LocallyInduced.Hom.ext h

@[ext]
lemma FiniteLengthCat.hom₂_ext {k : Type w} [Field k] {A B : FiniteLengthCat.{w, v, u} k}
    {f g : A ⟶ B} {η θ : f ⟶ g}
    (h : Bicategory.LocallyInduced.Hom₂.hom η = Bicategory.LocallyInduced.Hom₂.hom θ) : η = θ :=
  Bicategory.LocallyInduced.Hom₂.ext h



structure TriangulatedCat where
  carrier : Cat.{v, u}
  [preadditive : Preadditive carrier]
  [hasZeroObject : HasZeroObject carrier]
  [hasShift : HasShift carrier ℤ]
  [shiftFunctor_additive : ∀ n : ℤ, (shiftFunctor carrier n).Additive]
  [pretriangulated : Pretriangulated carrier]
  [isTriangulated : IsTriangulated carrier]

attribute [instance] TriangulatedCat.preadditive TriangulatedCat.hasZeroObject
  TriangulatedCat.hasShift TriangulatedCat.shiftFunctor_additive TriangulatedCat.pretriangulated
  TriangulatedCat.isTriangulated

namespace TriangulatedCat

open _root_.CategoryTheory.Bicategory

structure Hom (A B : TriangulatedCat.{v, u}) where
  hom : A.carrier ⟶ B.carrier
  [commShift : hom.toFunctor.CommShift ℤ]
  [isTriangulated : hom.toFunctor.IsTriangulated]

attribute [instance] Hom.commShift Hom.isTriangulated

@[ext]
structure Hom₂ {A B : TriangulatedCat.{v, u}} (F G : Hom A B) where
  hom : F.hom ⟶ G.hom
  [commShift : NatTrans.CommShift hom.toNatTrans ℤ]

attribute [instance] Hom₂.commShift

@[simps id_hom comp_hom]
instance categoryStruct : CategoryStruct TriangulatedCat.{v, u} where
  Hom := Hom
  id A :=
    { hom := 𝟙 A.carrier
      commShift := inferInstanceAs ((𝟭 A.carrier).CommShift ℤ)
      isTriangulated := inferInstanceAs (𝟭 A.carrier).IsTriangulated }
  comp F G :=
    { hom := F.hom ≫ G.hom
      commShift := inferInstanceAs ((F.hom.toFunctor ⋙ G.hom.toFunctor).CommShift ℤ)
      isTriangulated := inferInstanceAs (F.hom.toFunctor ⋙ G.hom.toFunctor).IsTriangulated }

@[simps id_hom comp_hom]
instance homCategory (A B : TriangulatedCat.{v, u}) : Category (A ⟶ B) where
  Hom F G := Hom₂ F G
  id F := { hom := 𝟙 F.hom, commShift := NatTrans.CommShift.id F.hom.toFunctor ℤ }
  comp η θ :=
    { hom := η.hom ≫ θ.hom
      commShift := inferInstanceAs (NatTrans.CommShift (η.hom.toNatTrans ≫ θ.hom.toNatTrans) ℤ) }
  id_comp η := Hom₂.ext (Category.id_comp η.hom)
  comp_id η := Hom₂.ext (Category.comp_id η.hom)
  assoc η θ ι := Hom₂.ext (Category.assoc η.hom θ.hom ι.hom)



@[ext]
lemma hom₂_ext {A B : TriangulatedCat.{v, u}} {F G : A ⟶ B} {η θ : F ⟶ G}
    (h : Hom₂.hom η = Hom₂.hom θ) : η = θ :=
  Hom₂.ext h



@[simps!]
def isoMk {A B : TriangulatedCat.{v, u}} {F G : A ⟶ B} (e : F.hom ≅ G.hom)
    [hc : NatTrans.CommShift e.hom.toNatTrans ℤ] : F ≅ G where
  hom := { hom := e.hom }
  inv :=
    { hom := e.inv
      commShift :=
        haveI : NatTrans.CommShift (Cat.Hom.toNatIso e).hom ℤ := ‹_›
        NatTrans.CommShift.of_iso_inv (Cat.Hom.toNatIso e) ℤ }
  hom_inv_id := Hom₂.ext e.hom_inv_id
  inv_hom_id := Hom₂.ext e.inv_hom_id

@[simps! id_hom comp_hom homCategory_id_hom homCategory_comp_hom whiskerLeft_hom whiskerRight_hom
  associator_hom_hom associator_inv_hom leftUnitor_hom_hom leftUnitor_inv_hom rightUnitor_hom_hom
  rightUnitor_inv_hom]
instance bicategory : Bicategory TriangulatedCat.{v, u} where
  whiskerLeft F G H η :=
    haveI η' : Hom₂ G H := η
    (Hom₂.mk (F.hom ◁ η'.hom) (commShift := inferInstanceAs
      (NatTrans.CommShift (Functor.whiskerLeft F.hom.toFunctor η'.hom.toNatTrans) ℤ)) :
        Hom₂ (F ≫ G) (F ≫ H))
  whiskerRight {_ _ _} {F G} η H :=
    haveI η' : Hom₂ F G := η
    (Hom₂.mk (η'.hom ▷ H.hom) (commShift := inferInstanceAs
      (NatTrans.CommShift (Functor.whiskerRight η'.hom.toNatTrans H.hom.toFunctor) ℤ)) :
        Hom₂ (F ≫ H) (G ≫ H))
  associator F G H := isoMk (F := (F ≫ G) ≫ H) (G := F ≫ G ≫ H) (α_ F.hom G.hom H.hom)
    (hc := inferInstanceAs
      (NatTrans.CommShift (F.hom.toFunctor.associator G.hom.toFunctor H.hom.toFunctor).hom ℤ))
  leftUnitor {a _} F := isoMk (F := 𝟙 a ≫ F) (G := F) (λ_ F.hom)
    (hc := inferInstanceAs (NatTrans.CommShift F.hom.toFunctor.leftUnitor.hom ℤ))
  rightUnitor {_ b} F := isoMk (F := F ≫ 𝟙 b) (G := F) (ρ_ F.hom)
    (hc := inferInstanceAs (NatTrans.CommShift F.hom.toFunctor.rightUnitor.hom ℤ))
  whiskerLeft_id F G := Hom₂.ext (whiskerLeft_id F.hom G.hom)
  whiskerLeft_comp F _ _ _ η θ := Hom₂.ext (whiskerLeft_comp F.hom (Hom₂.hom η) (Hom₂.hom θ))
  id_whiskerLeft η := Hom₂.ext (id_whiskerLeft (Hom₂.hom η))
  comp_whiskerLeft F G _ _ η := Hom₂.ext (comp_whiskerLeft F.hom G.hom (Hom₂.hom η))
  id_whiskerRight F G := Hom₂.ext (id_whiskerRight F.hom G.hom)
  comp_whiskerRight η θ H := Hom₂.ext (comp_whiskerRight (Hom₂.hom η) (Hom₂.hom θ) H.hom)
  whiskerRight_id η := Hom₂.ext (whiskerRight_id (Hom₂.hom η))
  whiskerRight_comp η G H := Hom₂.ext (whiskerRight_comp (Hom₂.hom η) G.hom H.hom)
  whisker_assoc F _ _ η H := Hom₂.ext (whisker_assoc F.hom (Hom₂.hom η) H.hom)
  whisker_exchange η θ := Hom₂.ext (whisker_exchange (Hom₂.hom η) (Hom₂.hom θ))
  pentagon F G H I := Hom₂.ext (pentagon F.hom G.hom H.hom I.hom)
  triangle F G := Hom₂.ext (triangle F.hom G.hom)

end TriangulatedCat

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

def PrelaxFunctor.IsLocally
    (P : ∀ {X : Type v₁} {Y : Type v₂} [Category.{w₁} X] [Category.{w₂} Y], (X ⥤ Y) → Prop)
    (F : PrelaxFunctor B C) : Prop :=
  ∀ a b : B, P (F.mapFunctor a b)

def Pseudofunctor.EssSurj (F : Pseudofunctor B C) : Prop :=
  ∀ c : C, ∃ b : B, Bicategory.Equivalent C (F.obj b) c

def Pseudofunctor.LocallyFullyFaithful (F : Pseudofunctor B C) : Prop :=
  F.toPrelaxFunctor.IsLocally fun G => G.Full ∧ G.Faithful

def Pseudofunctor.IsFullyFaithful (F : Pseudofunctor B C) : Prop :=
  F.toPrelaxFunctor.IsLocally fun G => G.IsEquivalence

end CategoryTheory
