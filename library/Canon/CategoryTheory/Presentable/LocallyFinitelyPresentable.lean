import Canon.CategoryTheory.Linear.LocallyPresentable
import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid

universe w v v' u u'

namespace CategoryTheory

open Limits

section Prod

variable (R : Type w) [CommRing R]
variable (C : Type u) (B : Type u')
variable [Category.{v} C] [Category.{v'} B]

instance Preadditive.prod [Preadditive C] [Preadditive B] :
    Preadditive (C × B) where
  homGroup X Y := inferInstanceAs (AddCommGroup ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  add_comp := by
    intros
    exact Prod.ext (Preadditive.add_comp _ _ _ _ _ _) (Preadditive.add_comp _ _ _ _ _ _)
  comp_add := by
    intros
    exact Prod.ext (Preadditive.comp_add _ _ _ _ _ _) (Preadditive.comp_add _ _ _ _ _ _)

instance Linear.prod
    [Preadditive C] [Preadditive B] [Linear R C] [Linear R B] : Linear R (C × B) where
  homModule X Y := inferInstanceAs (Module R ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  smul_comp := by
    intros
    exact Prod.ext (Linear.smul_comp _ _ _ _ _ _) (Linear.smul_comp _ _ _ _ _ _)
  comp_smul := by
    intros
    exact Prod.ext (Linear.comp_smul _ _ _ _ _ _) (Linear.comp_smul _ _ _ _ _ _)

end Prod

def Functor.IsCompact
    {A : Type u} {B : Type u'} [Category.{v} A] [Category.{v'} B] (F : A ⥤ B) : Prop :=
  ∀ a : A, IsFinitelyPresentable.{w} a → IsFinitelyPresentable.{w} (F.obj a)

set_option hygiene false in
local macro
    "functor_bicategory_coherence" : tactic => `(tactic| (
    intros
    refine NatTrans.ext (funext fun _ => ?_)
    first
    | exact Functor.map_id _ _
    | exact Functor.map_comp _ _ _
    | (repeat erw [NatTrans.comp_app]
       repeat erw [NatTrans.id_app]
       try simp only [categoryStruct_id_functor,
         categoryStruct_comp_functor, Hom.isoMk_hom, Functor.comp_obj,
         Functor.id_obj, Functor.id_map, Functor.comp_map, Functor.whiskerLeft_app,
         Functor.whiskerRight_app, Functor.whiskerLeft_twice, Functor.whiskerRight_twice,
         NatTrans.comp_app, NatTrans.naturality, Functor.associator_hom_app,
         Functor.associator_inv_app, Functor.rightUnitor_hom_app, Functor.map_id,
         Category.comp_id, Category.id_comp])))

set_option linter.checkUnivs false in structure LinearCat
    (k : Type w) [CommRing k] where
  carrier : Type u
  [str : Category.{v} carrier] [preadditive : Preadditive carrier]
  [linear : Linear k carrier]

namespace LinearCat

attribute [instance] LinearCat.str LinearCat.preadditive LinearCat.linear

variable {k : Type w} [CommRing k]

instance : CoeSort (LinearCat.{w, v, u} k) (Type u) :=
  ⟨carrier⟩

structure Hom (C D : LinearCat.{w, v, u} k) where
  functor : C ⥤ D
  [additive : functor.Additive]
  [linear : functor.Linear k]

attribute [instance] Hom.additive
attribute [instance] Hom.linear

instance Hom.category (A B : LinearCat.{w, v, u} k) :
    Category (Hom A B) where
  Hom F G := F.functor ⟶ G.functor
  id F := 𝟙 F.functor
  comp η θ := η ≫ θ

@[simps]
def Hom.isoMk {A B : LinearCat.{w, v, u} k} {F G : Hom A B}
    (i : F.functor ≅ G.functor) : F ≅ G where
  hom := i.hom
  inv := i.inv
  hom_inv_id := i.hom_inv_id
  inv_hom_id := i.inv_hom_id

@[simps]
instance categoryStruct :
    CategoryStruct.{max u v} (LinearCat.{w, v, u} k) where
  Hom := Hom
  id X := { functor := 𝟭 X }
  comp F G := { functor := F.functor.comp G.functor }

instance bicategory :
    Bicategory.{max u v, max u v} (LinearCat.{w, v, u} k) where
  homCategory X Y := Hom.category X Y
  whiskerLeft P _ _ α := P.functor.whiskerLeft α
  whiskerRight η F := Functor.whiskerRight η F.functor
  associator P Q S := Hom.isoMk (P.functor.associator Q.functor S.functor)
  leftUnitor P := Hom.isoMk P.functor.leftUnitor
  rightUnitor P := Hom.isoMk P.functor.rightUnitor
  whiskerLeft_id _ := by functor_bicategory_coherence
  whiskerLeft_comp _ := by functor_bicategory_coherence
  id_whiskerLeft _ := by functor_bicategory_coherence
  comp_whiskerLeft _ := by functor_bicategory_coherence
  id_whiskerRight _ := by functor_bicategory_coherence
  comp_whiskerRight _ := by functor_bicategory_coherence
  whiskerRight_id _ := by functor_bicategory_coherence
  whiskerRight_comp _ := by functor_bicategory_coherence
  whisker_assoc _ := by functor_bicategory_coherence
  whisker_exchange _ := by functor_bicategory_coherence
  pentagon _ := by functor_bicategory_coherence
  triangle _ := by functor_bicategory_coherence

variable (k) in
def prod (C B : LinearCat.{w, v, u} k) : LinearCat.{w, v, u} k :=
  ⟨C × B⟩

variable (k) in
def pt : LinearCat.{w, v, u} k :=
  ⟨InducedCategory (ModuleCat.{v} k)
    (fun _ : PUnit.{u + 1} => ModuleCat.of k PUnit.{v + 1})⟩

def fst (A B : LinearCat.{w, v, u} k) :
    prod k A B ⟶ A where
  functor := Prod.fst A B
  additive := ⟨rfl⟩
  linear := ⟨fun _ _ => rfl⟩

def snd (A B : LinearCat.{w, v, u} k) :
    prod k A B ⟶ B where
  functor := Prod.snd A B
  additive := ⟨rfl⟩
  linear := ⟨fun _ _ => rfl⟩

def lift {A D X : LinearCat.{w, v, u} k}
    (F : X ⟶ A) (G : X ⟶ D) : X ⟶ prod k A D where
  functor := F.functor.prod' G.functor
  additive := ⟨Prod.ext F.functor.map_add G.functor.map_add⟩
  linear := ⟨fun f r => Prod.ext (F.functor.map_smul r f) (G.functor.map_smul r f)⟩

def toPt (A : LinearCat.{w, v, u} k) :
    A ⟶ pt k where
  functor := (Functor.const A).obj (PUnit.unit : pt.{w, v, u} k)
  additive := ⟨by
    refine InducedCategory.homEquiv.injective
      (ModuleCat.hom_ext (LinearMap.ext fun _ => ?_))
    exact Subsingleton.elim _ _⟩
  linear := ⟨fun _ _ => by
    refine InducedCategory.homEquiv.injective
      (ModuleCat.hom_ext (LinearMap.ext fun _ => ?_))
    exact Subsingleton.elim _ _⟩

end LinearCat

set_option linter.checkUnivs false in abbrev LinearCatPith
    (R : Type w) [CommRing R] :=
  Bicategory.Pith (LinearCat.{w, v, u} R)

set_option linter.checkUnivs false in structure LFPCat
    (k : Type w) [CommRing k]
    extends LinearCat.{w, v, u} k where
  [isLocallyFinitelyPresentable :
    IsLocallyFinitelyPresentable.{v} carrier]

namespace LFPCat

attribute [instance] LFPCat.isLocallyFinitelyPresentable

variable {R : Type w} [CommRing R]

instance : CoeSort (LFPCat.{w, v, u} R) (Type u) :=
  ⟨fun X => X.carrier⟩

structure Hom (A D : LFPCat.{w, v, u} R)
    extends LinearCat.Hom A.toLinearCat D.toLinearCat where
  [preservesColimits :
    PreservesColimitsOfSize.{v, v} functor]
  isCompact : functor.IsCompact.{v}

attribute [instance] LFPCat.Hom.preservesColimits

instance Hom.category (A B : LFPCat.{w, v, u} R) :
    Category (Hom A B) where
  Hom F G := F.functor ⟶ G.functor
  id F := 𝟙 F.functor
  comp η θ := η ≫ θ

@[simps]
def Hom.isoMk {A B : LFPCat.{w, v, u} R} {F G : Hom A B}
    (i : F.functor ≅ G.functor) : F ≅ G where
  hom := i.hom
  inv := i.inv
  hom_inv_id := i.hom_inv_id
  inv_hom_id := i.inv_hom_id

@[simps]
instance categoryStruct :
    CategoryStruct.{max u v} (LFPCat.{w, v, u} R) where
  Hom := Hom
  id X := { functor := 𝟭 X, isCompact := fun _ h => h }
  comp F G :=
    { functor := F.functor ⋙ G.functor
      isCompact := fun x h => G.isCompact _ (F.isCompact x h) }

instance bicategory :
    Bicategory.{max u v, max u v} (LFPCat.{w, v, u} R) where
  homCategory X Y := Hom.category X Y
  whiskerLeft P _ _ α := P.functor.whiskerLeft α
  whiskerRight η F := Functor.whiskerRight η F.functor
  associator P Q S := Hom.isoMk (P.functor.associator Q.functor S.functor)
  leftUnitor P := Hom.isoMk P.functor.leftUnitor
  rightUnitor P := Hom.isoMk P.functor.rightUnitor
  whiskerLeft_id _ := by functor_bicategory_coherence
  whiskerLeft_comp _ := by functor_bicategory_coherence
  id_whiskerLeft _ := by functor_bicategory_coherence
  comp_whiskerLeft _ := by functor_bicategory_coherence
  id_whiskerRight _ := by functor_bicategory_coherence
  comp_whiskerRight _ := by functor_bicategory_coherence
  whiskerRight_id _ := by functor_bicategory_coherence
  whiskerRight_comp _ := by functor_bicategory_coherence
  whisker_assoc _ := by functor_bicategory_coherence
  whisker_exchange _ := by functor_bicategory_coherence
  pentagon _ := by functor_bicategory_coherence
  triangle _ := by functor_bicategory_coherence

end LFPCat

set_option linter.checkUnivs false in abbrev LFPCatPith
    (R : Type w) [CommRing R] :=
  Bicategory.Pith (LFPCat.{w, v, u} R)

def Pr.Hom.IsDominant {R : Type w} [CommRing R]
    {A B : Pr.{w, v, u} R} (F : Pr.Hom A B) : Prop :=
  ∃ (G : B ⥤ A) (_ : F.functor ⊣ G), G.Faithful ∧ PreservesColimitsOfSize.{v, v} G

end CategoryTheory
