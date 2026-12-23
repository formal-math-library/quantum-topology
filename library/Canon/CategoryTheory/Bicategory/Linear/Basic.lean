import Canon.CategoryTheory.Bicategory.Basic
import Canon.CategoryTheory.Monoidal.Fusion.GlobalDimension
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.RingQuot
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Skeleton
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

universe w w' w₂ v v₂ u u'

namespace CategoryTheory

open Limits MonoidalCategory

class Linear.HomFinite (k : Type w) [Field k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] : Prop where
  finiteDimensional_hom (M N : C) : FiniteDimensional k (M ⟶ N)

namespace Bicategory

variable (k : Type w) [Field k]
variable (B : Type u) [Bicategory.{w', v} B]

/-- A bicategory whose categories of 1-morphisms are `k`-linear is locally linear if both
compositions of its 2-morphisms are bilinear and each of its spaces of 2-morphisms has finite
dimension: it is enriched in finite-dimensional vector spaces. The general notion,
`BicategoryLinear`, does not ask for finite dimension, and this is the only difference, by
`LocallyLinear.iff_bicategoryLinear`: the delooping of finite-dimensional vector spaces is locally
linear, that of all vector spaces is not (`locallyLinear_vect`; see also
`not_locallyLinear_polynomial`). The semisimple and fusion 2-categories that rest on this class have
finite-dimensional spaces of 2-morphisms by their own definition.

See more: standard textbooks
See more: douglas-reutter-fusion-2-categories-4-manifolds p.11
Convention: each space of 2-morphisms is finite-dimensional, as the source enriches in finite-dimensional vector spaces; horizontal composition is given by the two whiskerings. -/
class LocallyLinear
    [∀ x y : B, Preadditive (x ⟶ y)] [∀ x y : B, Linear k (x ⟶ y)] : Prop where
  homFinite (x y : B) : Linear.HomFinite k (x ⟶ y)
  whiskerLeft_add {x y z : B} (p : x ⟶ y) {q r : y ⟶ z}
    (σ τ : q ⟶ r) : p ◁ (σ + τ) = p ◁ σ + p ◁ τ
  whiskerLeft_smul {x y z : B} (p : x ⟶ y) {q r : y ⟶ z}
    (t : k) (σ : q ⟶ r) : p ◁ (t • σ) = t • (p ◁ σ)
  add_whiskerRight {x y z : B} {p q : x ⟶ y}
    (σ τ : p ⟶ q) (r : y ⟶ z) : (σ + τ) ▷ r = σ ▷ r + τ ▷ r
  smul_whiskerRight {x y z : B} {p q : x ⟶ y}
    (t : k) (σ : p ⟶ q) (r : y ⟶ z) : (t • σ) ▷ r = t • (σ ▷ r)

class LocallyPointed : Prop where
  hasZeroObject (x y : B) : HasZeroObject (x ⟶ y)

def IsZeroObject {E : Type u} [Bicategory.{w', v} E] (o : E) : Prop :=
  Nonempty ((o ⟶ o) ≌ Discrete PUnit.{1})

class HasZeroObject : Prop
    extends LocallyPointed B where
  exists_isZeroObject : ∃ z : B, IsZeroObject z

end Bicategory

class Pseudofunctor.LocallyLinear
    (k : Type w) [Field k]
    {E : Type u} [Bicategory.{w', v} E] {E' : Type u'} [Bicategory.{w₂, v₂} E']
    [∀ x y : E, Preadditive (x ⟶ y)] [∀ x y : E, Linear k (x ⟶ y)]
    [∀ x y : E', Preadditive (x ⟶ y)] [∀ x y : E', Linear k (x ⟶ y)]
    (Φ : Pseudofunctor E E') : Prop where
  map₂_add : ∀ {x y : E} {p q : x ⟶ y} (σ τ : p ⟶ q),
    Φ.map₂ (σ + τ) = Φ.map₂ σ + Φ.map₂ τ
  map₂_smul : ∀ {x y : E} {p q : x ⟶ y} (t : k) (σ : p ⟶ q),
    Φ.map₂ (t • σ) = t • Φ.map₂ σ

structure FinSemisimpleLinCat
    (k : Type w) [Field k] where
  (carrier : Type u) [str : Category.{v} carrier]
  [preadditive : Preadditive carrier] [linear : Linear k carrier]
  [homFinite : Linear.HomFinite k carrier] [finiteSemisimple : IsFiniteSemisimpleCategory carrier]

namespace FinSemisimpleLinCat

attribute [instance] str preadditive linear
attribute [instance] homFinite finiteSemisimple

variable {k : Type w}
variable [Field k]

instance : CoeSort (FinSemisimpleLinCat.{w, v, u} k) (Type u) where
  coe := carrier

structure Hom
    (C D : FinSemisimpleLinCat.{w, v, u} k) where
  (functor : C ⥤ D) [additive : functor.Additive] [linear : functor.Linear k]

attribute [instance] Hom.additive
attribute [instance] Hom.linear

instance Hom.category (X Y : FinSemisimpleLinCat.{w, v, u} k) : Category (Hom X Y) where
  Hom P Q := P.functor ⟶ Q.functor
  id P := 𝟙 P.functor
  comp σ τ := σ ≫ τ

@[simps]
def Hom.isoMk {X Y : FinSemisimpleLinCat.{w, v, u} k} {F G : Hom X Y}
    (i : F.functor ≅ G.functor) : F ≅ G where
  hom := i.hom
  inv := i.inv
  hom_inv_id := i.hom_inv_id
  inv_hom_id := i.inv_hom_id

@[simps]
instance categoryStruct :
    CategoryStruct.{max u v} (FinSemisimpleLinCat.{w, v, u} k) where
  Hom := Hom
  id X := { functor := 𝟭 X }
  comp P Q := { functor := P.functor ⋙ Q.functor }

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
           try simp only [Hom.isoMk_hom, categoryStruct_id_functor,
             categoryStruct_comp_functor, Functor.id_obj, Functor.comp_obj,
             Functor.id_map, Functor.comp_map, Functor.map_id,
             Functor.whiskerLeft_app, Functor.whiskerLeft_twice,
             Functor.whiskerRight_app, Functor.whiskerRight_twice,
             Functor.associator_hom_app, Functor.associator_inv_app,
             Functor.rightUnitor_hom_app, NatTrans.comp_app,
             NatTrans.naturality, Category.id_comp, Category.comp_id])))

instance bicategory :
    Bicategory.{max u v, max u v} (FinSemisimpleLinCat.{w, v, u} k) := by
  refine
    { homCategory := fun X Y => Hom.category X Y
      whiskerLeft := fun P _ _ σ => Functor.whiskerLeft P.functor σ
      whiskerRight := fun σ Q => Functor.whiskerRight σ Q.functor
      associator := fun P Q R =>
        Hom.isoMk (Functor.associator P.functor Q.functor R.functor)
      leftUnitor := fun P => Hom.isoMk (Functor.leftUnitor P.functor)
      rightUnitor := fun P => Hom.isoMk (Functor.rightUnitor P.functor)
      whiskerLeft_id := ?_, whiskerLeft_comp := ?_, id_whiskerLeft := ?_,
      comp_whiskerLeft := ?_, id_whiskerRight := ?_, comp_whiskerRight := ?_,
      whiskerRight_id := ?_, whiskerRight_comp := ?_, whisker_assoc := ?_,
      whisker_exchange := ?_, pentagon := ?_, triangle := ?_ } <;>
  functor_bicategory_coherence

instance homPreadditive (X Y : FinSemisimpleLinCat.{w, v, u} k) : Preadditive (X ⟶ Y) where
  homGroup P Q := inferInstanceAs (AddCommGroup (P.functor ⟶ Q.functor))
  add_comp := fun _ _ _ _ _ _ =>
    Preadditive.add_comp (C := X.carrier ⥤ Y.carrier) _ _ _ _ _ _
  comp_add := fun _ _ _ _ _ _ =>
    Preadditive.comp_add (C := X.carrier ⥤ Y.carrier) _ _ _ _ _ _

instance homLinear (X Y : FinSemisimpleLinCat.{w, v, u} k) : Linear k (X ⟶ Y) where
  homModule P Q := inferInstanceAs (Module k (P.functor ⟶ Q.functor))
  smul_comp := fun _ _ _ _ _ _ =>
    Linear.smul_comp (C := X.carrier ⥤ Y.carrier) _ _ _ _ _ _
  comp_smul := fun _ _ _ _ _ _ =>
    Linear.comp_smul (C := X.carrier ⥤ Y.carrier) _ _ _ _ _ _

@[ext]
theorem hom₂_ext {X Y : FinSemisimpleLinCat.{w, v, u} k} {P Q : X ⟶ Y} {σ τ : P ⟶ Q}
    (happ : ∀ M : X, NatTrans.app σ M = NatTrans.app τ M) : σ = τ :=
  NatTrans.ext <| funext fun M => happ M

end FinSemisimpleLinCat

variable (A : Type u) [Category.{v} A] [Preadditive A]

abbrev SkeletalSplitGrothendieckGroup [HasBinaryBiproducts A] : Type u :=
  FreeAbelianGroup (Skeleton A) ⧸
    AddSubgroup.closure (Set.range fun p : A × A =>
      FreeAbelianGroup.of (toSkeleton (p.1 ⊞ p.2)) -
        FreeAbelianGroup.of (toSkeleton p.1) -
        FreeAbelianGroup.of (toSkeleton p.2))

variable [HasBinaryBiproducts A]

variable {A} in
def SkeletalSplitGrothendieckGroup.mk (M : A) : SkeletalSplitGrothendieckGroup A :=
  QuotientAddGroup.mk (FreeAbelianGroup.of (toSkeleton M))

variable [MonoidalCategory A]

def splitGrothendieckRel [MonoidalPreadditive A]
    (s t : MonoidAlgebra ℤ (Skeleton A)) : Prop :=
  ∃ M N : A,
    s = MonoidAlgebra.of ℤ _ (toSkeleton (M ⊞ N)) ∧
      t = MonoidAlgebra.of ℤ _ (toSkeleton M) + MonoidAlgebra.of ℤ _ (toSkeleton N)

abbrev SplitGrothendieckRing [MonoidalPreadditive A] : Type u :=
  RingQuot (splitGrothendieckRel A)

variable {A} in
noncomputable def SplitGrothendieckRing.mk [MonoidalPreadditive A]
    (M : A) : SplitGrothendieckRing A :=
  RingQuot.mkRingHom _ (MonoidAlgebra.of ℤ _ (toSkeleton M))

end CategoryTheory
