import Canon.CategoryTheory.Linear.CompactProjective
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Bicategory.InducedBicategory
import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.ObjectProperty.ColimitsClosure
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Simple

/-!
# Bicategories of locally presentable linear categories

We work over a commutative ring `k`. A linear category is one whose hom-sets are modules over
this ring and whose composition is bilinear.

Locally presentable linear categories, cocontinuous linear functors and natural transformations
make up a bicategory, constructed here. Two variants from the literature follow: in one, only the
invertible 2-cells are kept; in the other, only the objects with enough compact projectives. We
also state the universal property of the Deligne–Kelly tensor product, which represents functors
of two variables that are linear and cocontinuous in each of them.

## Main definitions

* `CategoryTheory.Pr k`: the objects, with 1-cells `CategoryTheory.Pr.Hom` and bicategory structure
  `CategoryTheory.Pr.bicategory`.
* `CategoryTheory.PrPith k`: the variant with natural isomorphisms as 2-cells.
* `CategoryTheory.PrCirc k`: the full sub-bicategory `Pr°` on the objects with enough compact
  projectives.
* `CategoryTheory.Pr.IsBilinearCocontinuous`: the condition on functors of two variables.
* `CategoryTheory.Pr.DeligneKellyTensor`: an object representing such functors.
-/

universe w v u

namespace CategoryTheory

open Limits

set_option linter.checkUnivs false

variable (k : Type w) [CommRing k]

/-- An object `X` of a `k`-linear category is compact projective when the module-valued functor
of morphisms out of `X` preserves small colimits. This is `Linear.IsCompactProjective k X`, made
available outside the namespace `Linear`.

See more: brochier-jordan-snyder-dualizability p.20 -/
abbrev IsCompactProjective {A : Type u} [Category.{v} A] [Preadditive A]
    [Linear k A] (X : A) : Prop := Linear.IsCompactProjective k X

/-- Semisimplicity of a category `A`, in the sense that each object is a small coproduct of simple
objects. -/
def IsCoproductSemisimple (A : Type u) [Category.{v} A]
    [Preadditive A] : Prop :=
  ∀ x : A, ∃ (I : Type v) (s : I → A) (_ : ∀ i, Simple (s i)) (c : Cofan s),
    Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ x)

/-- The objects of the bicategory `Pr`: bundled `k`-linear categories that are locally presentable,
that is, cocomplete and accessible. Cocontinuous linear functors (`Pr.Hom`) serve as 1-cells and
all natural transformations as 2-cells; see `Pr.bicategory`.

Convention: the name `Pr k` stands for the type of objects, the higher cells being given by `Pr.Hom` and by the instance `Pr.bicategory`; `k` is any commutative ring.

See more: bzbj-integrating-quantum-groups p.20
See more: bzbj-integrating-quantum-groups p.19
See more: brochier-jordan-snyder-dualizability p.21
See more: brochier-jordan-snyder-dualizability p.21
See more: brochier-jordan-snyder-dualizability p.20 -/
structure Pr where
  /-- The underlying type of objects. -/
  carrier : Type u
  /-- Morphisms and their composition. -/
  [str :
    Category.{v} carrier]
  /-- Addition of morphisms. -/
  [preadditive :
    Preadditive carrier]
  /-- Scalar multiplication of morphisms. -/
  [linear :
    Linear k carrier]
  /-- Local presentability of the category. -/
  [isLocallyPresentable :
    IsLocallyPresentable.{v} carrier]

namespace Pr

attribute [instance] str preadditive
attribute [instance] linear isLocallyPresentable

variable {k}
variable {C D E : Pr.{w, v, u} k}

instance : CoeSort (Pr.{w, v, u} k) (Type u) where
  coe := Pr.carrier

/-- A 1-cell of `Pr k`: a `k`-linear functor preserving all small colimits.

See more: brochier-jordan-snyder-dualizability p.21
See more: brochier-jordan-snyder-dualizability p.20 -/
structure Hom
    (C D : Pr.{w, v, u} k) where
  /-- The functor itself. -/
  functor :
    C ⥤ D
  /-- Compatibility with addition of morphisms. -/
  [additive :
    functor.Additive]
  /-- Compatibility with scalar multiplication. -/
  [linear :
    functor.Linear k]
  /-- Cocontinuity. -/
  [preservesColimits :
    PreservesColimitsOfSize.{v, v} functor]

attribute [instance] Hom.additive Hom.linear
attribute [instance] Hom.preservesColimits

namespace Hom

/-- The category of 1-cells between two fixed objects; a morphism is a natural transformation of
the functors involved. -/
instance category (A B : Pr.{w, v, u} k) :
    Category (Hom A B) where
  Hom P Q := P.functor ⟶ Q.functor
  id P := 𝟙 P.functor
  comp f g := f ≫ g

variable {F G S : Hom C D}

@[simp]
lemma id_app (P : Hom C D) (x : C) :
    NatTrans.app (𝟙 P) x = 𝟙 (P.functor.obj x) := rfl

@[simp]
lemma comp_app (f : F ⟶ G) (g : G ⟶ S) (x : C) :
    NatTrans.app (f ≫ g) x =
      NatTrans.app f x ≫ NatTrans.app g x := rfl

/-- An isomorphism of 1-cells, built from a natural isomorphism of their functors. -/
@[simps]
def mkIso (i : F.functor ≅ G.functor) :
    F ≅ G where
  hom := i.hom
  inv := i.inv
  hom_inv_id := i.hom_inv_id
  inv_hom_id := i.inv_hom_id

end Hom

/-- Composition and identities for 1-cells, inherited from functors. -/
instance categoryStruct :
    CategoryStruct.{max u v} (Pr.{w, v, u} k) where
  Hom := Pr.Hom
  id A := { functor := 𝟭 A }
  comp P Q :=
    { functor := P.functor ⋙ Q.functor }

@[simp]
lemma id_functor (A : Pr.{w, v, u} k) :
    (𝟙 A : Hom A A).functor = 𝟭 A := rfl

@[simp]
lemma comp_functor (P : C ⟶ D) (Q : D ⟶ E) :
    (P ≫ Q).functor = P.functor ⋙ Q.functor := rfl

/-- The bicategory of locally presentable `k`-linear categories. All structure comes from the
underlying functors, and the axioms are verified one component at a time. -/
instance bicategory :
    Bicategory.{max u v, max u v} (Pr.{w, v, u} k) where
  homCategory A B := Hom.category A B
  whiskerLeft P _ _ f := P.functor.whiskerLeft f
  whiskerRight f Q := Functor.whiskerRight f Q.functor
  associator P Q S := Hom.mkIso (P.functor.associator Q.functor S.functor)
  leftUnitor P := Hom.mkIso P.functor.leftUnitor
  rightUnitor P := Hom.mkIso P.functor.rightUnitor
  whiskerLeft_id := by
    intros
    exact rfl
  whiskerLeft_comp := by
    intros
    rfl
  id_whiskerLeft := by
    intros
    refine NatTrans.ext (funext fun x => ?_)
    exact (Category.comp_id _).symm.trans (Category.id_comp _).symm
  comp_whiskerLeft := by
    intros
    refine NatTrans.ext (funext fun x => ?_)
    exact (Category.comp_id _).symm.trans (Category.id_comp _).symm
  id_whiskerRight := by
    intro _ _ _ P Q
    refine NatTrans.ext (funext fun x => ?_)
    exact Q.functor.map_id (P.functor.obj x)
  comp_whiskerRight := by
    intro _ _ _ _ _ _ f g Q
    refine NatTrans.ext (funext fun x => ?_)
    exact Q.functor.map_comp (NatTrans.app f x) (NatTrans.app g x)
  whiskerRight_id := by
    intros
    refine NatTrans.ext (funext fun x => ?_)
    exact (Category.comp_id _).symm.trans (Category.id_comp _).symm
  whiskerRight_comp := by
    intros
    refine NatTrans.ext (funext fun x => ?_)
    exact (Category.comp_id _).symm.trans (Category.id_comp _).symm
  whisker_assoc := by
    intros
    refine NatTrans.ext (funext fun x => ?_)
    exact (Category.comp_id _).symm.trans (Category.id_comp _).symm
  whisker_exchange := by
    intro _ _ _ _ _ _ _ f g
    refine NatTrans.ext (funext fun x => ?_)
    exact (NatTrans.naturality g (NatTrans.app f x)).symm
  pentagon := by
    intros
    refine NatTrans.ext (funext fun x => ?_)
    exact (congrArg₂ (· ≫ ·) (Functor.map_id _ _) rfl).trans (Category.id_comp _)
  triangle := by
    intro _ _ _ P Q
    refine NatTrans.ext (funext fun x => ?_)
    refine (Category.comp_id _).trans ?_
    exact (Q.functor.map_id (P.functor.obj x)).symm

variable (k)

/-- A functor `K` of two variables is bilinear and cocontinuous when, with either variable held
fixed, the resulting functor `K(x, -)` or `K(-, y)` is `k`-linear and preserves small colimits.

See more: brochier-jordan-snyder-dualizability p.22 -/
def IsBilinearCocontinuous (K : C ⥤ D ⥤ E) : Prop :=
  (∀ x : C, ∃ _ : (K.obj x).Additive,
      (K.obj x).Linear k ∧ PreservesColimitsOfSize.{v, v} (K.obj x)) ∧
  ∀ y : D, ∃ _ : (K.flip.obj y).Additive,
      (K.flip.obj y).Linear k ∧ PreservesColimitsOfSize.{v, v} (K.flip.obj y)

variable {k}

/-- Restriction along a functor `j` of two variables with values in `T`: a 1-cell `P : T ⟶ N` goes
to `(x, y) ↦ P(j(x, y))`, and 2-cells are whiskered. When `j` is bilinear and cocontinuous in each
variable, so are all the functors obtained. On invertible 2-cells this gives the comparison used
in `DeligneKellyTensor`.

Convention: the functor is defined for an arbitrary `ι`, on all 2-cells, with values in all functors of two arguments; restricting to the groupoids of the universal property is left to `DeligneKellyTensor`.

See more: brochier-jordan-snyder-dualizability p.22 -/
@[simps]
def precomp {T : Pr.{w, v, u} k} (j : C ⥤ D ⥤ T) (N : Pr.{w, v, u} k) :
    (T ⟶ N) ⥤ (C ⥤ D ⥤ N) where
  obj P := j ⋙ (Functor.whiskeringRight _ _ _).obj P.functor
  map f := Functor.whiskerLeft j ((Functor.whiskeringRight _ _ _).map f)

/-- A Deligne–Kelly tensor product `C ⊠ D`: an object `pt` of `Pr k` and a functor `ι` of two
variables into it, bilinear and cocontinuous in each variable, that is universal among these.
Universality says that, for each `N`, restriction along `ι` is an equivalence from the groupoid of
1-cells `pt ⟶ N` to the groupoid of functors `C ⥤ D ⥤ N` of the same kind. The last three fields
spell this out as fullness, faithfulness and essential surjectivity.

See more: brochier-jordan-snyder-dualizability p.22 -/
structure DeligneKellyTensor
    (C D : Pr.{w, v, u} k) where
  /-- The object `C ⊠ D`. -/
  pt :
    Pr.{w, v, u} k
  /-- The universal functor `(x, y) ↦ x ⊠ y`. -/
  ι :
    C ⥤ D ⥤ pt
  /-- The universal functor is bilinear and cocontinuous in each variable. -/
  isBilinearCocontinuous :
    IsBilinearCocontinuous k ι
  /-- Isomorphisms between restricted 1-cells lift to isomorphisms of the 1-cells. -/
  core_full : ∀ N : Pr.{w, v, u} k, (precomp ι N).core.Full
  /-- Isomorphisms of 1-cells with equal restrictions are equal. -/
  core_faithful : ∀ N : Pr.{w, v, u} k, (precomp ι N).core.Faithful
  /-- Up to isomorphism, each bilinear functor that is cocontinuous in each variable is the
  restriction of a 1-cell. -/
  exists_iso : ∀ (N : Pr.{w, v, u} k) (G : C ⥤ D ⥤ N),
    IsBilinearCocontinuous k G →
      ∃ P : pt ⟶ N, Nonempty ((precomp ι N).obj P ≅ G)

variable (k)

/-- Having enough compact projectives: some small class of compact projective objects of `A`
generates all of `A` under small colimits. Objects of `Pr k` are cocomplete already, so this is not
repeated here. -/
def HasEnoughCompactProjectives (A : Pr.{w, v, u} k) : Prop :=
  ∃ W : ObjectProperty A, ObjectProperty.Small.{v} W ∧
    (∀ x, W x → Linear.IsCompactProjective k x) ∧
      W.colimitsClosure (fun I : Cat.{v, v} => I) = ⊤

end Pr

/-- The pith of `Pr k`, with the same objects and 1-cells as `Pr k` but only the natural
isomorphisms as 2-cells.

Convention: the value pairs the type of objects with its bicategory structure, which `PrPith.instBicategory` registers; `k` is any commutative ring, the source fixing a field.

See more: bzbj-integrating-quantum-groups p.20
See more: bzbj-integrating-quantum-groups p.19 -/
def PrPith : (X : Type (max (max (u + 1) (v + 1)) w)) ×
    Bicategory.{max u v, max u v} X :=
  ⟨Bicategory.Pith (Pr.{w, v, u} k),
    inferInstance⟩

/-- The bicategory structure contained in `PrPith k`, as an instance. -/
instance PrPith.instBicategory :
    Bicategory.{max u v, max u v} (PrPith.{w, v, u} k).fst :=
  (PrPith.{w, v, u} k).snd

/-- `Pr°`, the full sub-bicategory of `Pr k` on the objects with enough compact projectives. Every
1-cell and every 2-cell between such objects is kept, whether or not it is invertible.

Convention: the value pairs the type of objects with its bicategory structure; `k` is any commutative ring, as the entry allows, the source working over a field of characteristic zero.

See more: brochier-jordan-snyder-dualizability p.21
See more: brochier-jordan-snyder-dualizability p.20
See more: brochier-jordan-snyder-dualizability p.21 -/
def PrCirc : (X : Type (max (max (u + 1) (v + 1)) w)) ×
    Bicategory.{max u v, max u v} X :=
  ⟨Bicategory.InducedBicategory
      (Pr.{w, v, u} k)
      (Subtype.val :
        {A : Pr.{w, v, u} k // Pr.HasEnoughCompactProjectives k A} → Pr.{w, v, u} k),
    inferInstance⟩

/-- The bicategory structure contained in `PrCirc k`, as an instance. -/
instance PrCirc.instBicategory :
    Bicategory.{max u v, max u v} (PrCirc.{w, v, u} k).fst :=
  (PrCirc.{w, v, u} k).snd

end CategoryTheory
