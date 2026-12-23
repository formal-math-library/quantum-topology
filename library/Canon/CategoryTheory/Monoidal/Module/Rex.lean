import Canon.CategoryTheory.Linear.LocallyPresentable
import Canon.CategoryTheory.Presentable.LocallyFinitelyPresentable
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.ObjectProperty.ColimitsClosure

universe w v u

namespace CategoryTheory

open Limits

-- Each bicategory law below is an equation of natural transformations, tested on objects.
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
       try simp only [
         categoryStruct_id_functor, categoryStruct_comp_functor,
         Hom.isoMk_hom, Functor.id_obj, Functor.comp_obj,
         Functor.id_map, Functor.comp_map, Functor.map_id,
         Functor.whiskerLeft_app, Functor.whiskerRight_app,
         Functor.whiskerLeft_twice, Functor.whiskerRight_twice,
         Functor.associator_hom_app, Functor.associator_inv_app,
         Functor.rightUnitor_hom_app, NatTrans.comp_app,
         NatTrans.naturality, Category.id_comp, Category.comp_id])))

structure RexCat (R : Type w) [CommRing R]
    extends LinearCat.{w, v, u} R where
  [hasFiniteColimits :
    HasFiniteColimits carrier]
  [essentiallySmall :
    EssentiallySmall.{v} carrier]

namespace RexCat

attribute [instance] hasFiniteColimits
attribute [instance] essentiallySmall

variable {k : Type w}
  [CommRing k]

instance :
    CoeSort (RexCat.{w, v, u} k) (Type u) where
  coe X := X.carrier

structure Hom (X D : RexCat.{w, v, u} k)
    extends LinearCat.Hom X.toLinearCat D.toLinearCat where
  [preservesFiniteColimits :
    PreservesFiniteColimits functor]

attribute [instance] RexCat.Hom.preservesFiniteColimits

instance Hom.category (X Y : RexCat.{w, v, u} k) :
    Category (Hom X Y) where
  Hom S T := S.functor ⟶ T.functor
  id S := 𝟙 S.functor
  comp σ τ := σ ≫ τ

@[simps]
def Hom.isoMk {X Y : RexCat.{w, v, u} k} {F G : Hom X Y}
    (α : F.functor ≅ G.functor) : F ≅ G where
  hom := α.hom
  inv := α.inv
  hom_inv_id := α.hom_inv_id
  inv_hom_id := α.inv_hom_id

@[simps]
instance categoryStruct :
    CategoryStruct.{max u v} (RexCat.{w, v, u} k) where
  Hom := Hom
  id X :=
    { functor := 𝟭 X, preservesFiniteColimits := ⟨fun _ _ _ => inferInstance⟩ }
  comp S T :=
    { functor := S.functor ⋙ T.functor, preservesFiniteColimits := ⟨fun _ _ _ => inferInstance⟩ }

instance bicategory :
    Bicategory.{max u v, max u v} (RexCat.{w, v, u} k) where
  homCategory X Y := Hom.category X Y
  whiskerLeft S _ _ τ := Functor.whiskerLeft S.functor τ
  whiskerRight τ S := Functor.whiskerRight τ S.functor
  associator S T U := Hom.isoMk (Functor.associator S.functor T.functor U.functor)
  leftUnitor S := Hom.isoMk (Functor.leftUnitor S.functor)
  rightUnitor S := Hom.isoMk (Functor.rightUnitor S.functor)
  -- whiskering on the left
  whiskerLeft_id _ := by functor_bicategory_coherence
  whiskerLeft_comp _ := by functor_bicategory_coherence
  id_whiskerLeft _ := by functor_bicategory_coherence
  comp_whiskerLeft _ := by functor_bicategory_coherence
  -- whiskering on the right
  id_whiskerRight _ := by functor_bicategory_coherence
  comp_whiskerRight _ := by functor_bicategory_coherence
  whiskerRight_id _ := by functor_bicategory_coherence
  whiskerRight_comp _ := by functor_bicategory_coherence
  -- interaction of the two sides, then the coherence diagrams
  whisker_assoc _ := by functor_bicategory_coherence
  whisker_exchange _ := by functor_bicategory_coherence
  pentagon _ := by functor_bicategory_coherence
  triangle _ := by functor_bicategory_coherence

def isLinearIndObject (Y : RexCat.{w, v, u} k) :
    ObjectProperty (Yᵒᵖ ⥤ ModuleCat.{v} k) :=
  fun P =>
    P.Additive ∧
      (∀ {y z : Y} (g : y ⟶ z) (r : k), P.map (r • g).op = r • P.map g.op) ∧
      PreservesFiniteLimits P

abbrev LinearInd (Y : RexCat.{w, v, u} k) :=
  ObjectProperty.FullSubcategory (isLinearIndObject Y)

structure RightExactProfunctor
    (C D : RexCat.{w, v, u} k) where
  functor :
    C ⥤ LinearInd D
  [additive : functor.Additive]
  [linear :
    functor.Linear k]
  [preservesFiniteColimits :
    PreservesFiniteColimits functor]

variable (k) in def IsBilinear
    {C D E : RexCat.{w, v, u} k} (B : C ⥤ D ⥤ E) : Prop :=
  (∀ x : C,
    (B.obj x).Additive ∧ (B.obj x).Linear k ∧ PreservesFiniteColimits (B.obj x)) ∧
  ∀ y : D,
    (B.flip.obj y).Additive ∧ (B.flip.obj y).Linear k ∧ PreservesFiniteColimits (B.flip.obj y)

abbrev Bilin (X Y Z : RexCat.{w, v, u} k) :=
  Core (ObjectProperty.FullSubcategory
    (IsBilinear k : ObjectProperty (X ⥤ Y ⥤ Z)))

@[simps]
def precomp {C D T : RexCat.{w, v, u} k} (β : C ⥤ D ⥤ T)
    (Z : RexCat.{w, v, u} k) : (T ⟶ Z) ⥤ (C ⥤ D ⥤ Z) where
  obj S := β ⋙ (Functor.whiskeringRight _ _ _).obj S.functor
  map τ := Functor.whiskerLeft β ((Functor.whiskeringRight _ _ _).map τ)

structure DeligneKellyTensor (X D : RexCat.{w, v, u} k) where
  pt :
    RexCat.{w, v, u} k
  ι : X ⥤ D ⥤ pt
  isBilinear :
    IsBilinear k ι
  core_full : ∀ Z : RexCat.{w, v, u} k, (precomp ι Z).core.Full
  core_faithful : ∀ Z : RexCat.{w, v, u} k, (precomp ι Z).core.Faithful
  exists_iso : ∀ (Z : RexCat.{w, v, u} k) (B : X ⥤ D ⥤ Z), IsBilinear k B →
    ∃ S : pt ⟶ Z, Nonempty ((precomp ι Z).obj S ≅ B)

end RexCat

abbrev RexCatPith (R : Type w) [CommRing R] :=
  Bicategory.Pith (RexCat.{w, v, u} R)

def EnoughCompactProjectives (R : Type w) [CommRing R] (A : Type u)
    [Category.{v} A] [Preadditive A] [Linear R A] : Prop :=
  HasColimitsOfSize.{v, v} A ∧
    ∃ P : ObjectProperty A,
      ObjectProperty.Small.{v} P ∧
        (∀ X, P X → IsCompactProjective R X) ∧
          P.colimitsClosure (fun J : Cat.{v, v} => J) = ⊤

end CategoryTheory
