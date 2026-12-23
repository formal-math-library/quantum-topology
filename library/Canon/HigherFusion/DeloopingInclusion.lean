import Canon.CategoryTheory.Bicategory.IdempotentCompletion.Inclusion
import Canon.CategoryTheory.Bicategory.MonoidalDelooping
import Canon.Lemmas.TensorCat.Suspension.RegularHom
import Mathlib.CategoryTheory.Bicategory.SingleObj

/-!
# The inclusion of a delooping into its module categories

The delooping of a multifusion category `A` maps to the 2-category of its finite semisimple right
module categories by sending the point to `A`, the regular module category.

## Main definitions

* `HigherFusion.Suspension.mulLeftHom`: the module functor `a ↦ x ⊗ a`.
* `FurtherTheory.deloopingInclusion`: the pseudofunctor.
* `HigherFusion.Suspension.inclusion`: the same for `A = Cᴹᵒᵖ`, read on the one-object bicategory
  of `C`.
* `HigherFusion.Suspension.completionInclusion`: the inclusion of the delooping into its
  idempotent completion.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalOpposite Bicategory

open scoped MonoidalRightAction

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace HigherFusion.Suspension

open TensorCat CategoryTheory.SemisimpleModuleCat

variable (k : Type w) [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [IsFiniteAbelian k A]
  [IsSemisimple A]

/-- The module functor `a ↦ x ⊗ a` of the regular module category. -/
def mulLeftHom (x : A) : TensorCat.Suspension.regular k A ⟶ TensorCat.Suspension.regular k A :=
  homMk ((curriedTensor A).obj x) (fun m c => (α_ x m c).symm)
    (fun (m : A) {c c'} f => (associator_inv_naturality_right x m f))
    (fun {m m' : A} f c => (associator_inv_naturality_middle x f c))
    (fun (m c c' : A) => by
      change (α_ x m (c ⊗ c')).inv ≫ (α_ (x ⊗ m) c c').inv =
        x ◁ (α_ m c c').inv ≫ (α_ x (m ⊗ c) c').inv ≫ (α_ x m c).inv ▷ c'
      monoidal)
    (fun (m : A) => by
      change (α_ x m (𝟙_ A)).inv ≫ (ρ_ (x ⊗ m)).hom = x ◁ (ρ_ m).hom
      monoidal)
    (fun {a b : A} f g r => by
      change x ◁ (f + r • g) = x ◁ f + r • x ◁ g
      rw [MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul])

/-- A morphism of objects as a transformation of the functors `a ↦ x ⊗ a`. -/
def mulLeftMap {x y : A} (f : x ⟶ y) : mulLeftHom k x ⟶ mulLeftHom k y :=
  hom₂Mk { app := fun a => f ▷ a, naturality := fun _ _ g => (whisker_exchange f g) } fun m c =>
    associator_inv_naturality_left f m c

/-- Acting by the unit is the identity. -/
def mulLeftOne : mulLeftHom k (𝟙_ A) ≅ 𝟙 (TensorCat.Suspension.regular k A) :=
  TensorCat.Suspension.homIsoMk
    (NatIso.ofComponents (fun a => λ_ a) fun {a b : A} f => by
      change 𝟙_ A ◁ f ≫ (λ_ b).hom = (λ_ a).hom ≫ f
      simp)
    fun (m c : A) => by
      change (λ_ (m ⊗ c)).hom ≫ 𝟙 _ = (α_ (𝟙_ A) m c).inv ≫ (λ_ m).hom ▷ c
      monoidal

/-- Acting by `x` and then by `y` is acting by `y ⊗ x`. -/
def mulLeftComp (x y : A) : mulLeftHom k (y ⊗ x) ≅ mulLeftHom k x ≫ mulLeftHom k y :=
  TensorCat.Suspension.homIsoMk
    (NatIso.ofComponents (fun a => α_ y x a) fun f => associator_naturality_right y x f)
    fun (m c : A) => by
      change (α_ y x (m ⊗ c)).hom ≫ y ◁ (α_ x m c).inv ≫ (α_ y (x ⊗ m) c).inv =
        (α_ (y ⊗ x) m c).inv ≫ (α_ y x m).hom ▷ c
      monoidal

/-- Whiskering a morphism by `x` on the right is letting `x` act first. -/
theorem mulLeftMap_whiskerRight {y y' : A} (g : y ⟶ y') (x : A) :
    mulLeftMap k (g ▷ x) = (mulLeftComp k x y).hom ≫
      Bicategory.whiskerLeft (mulLeftHom k x) (mulLeftMap k g) ≫ (mulLeftComp k x y').inv :=
  Subtype.ext (NatTrans.ext (funext fun (a : A) => by
    change (g ▷ x) ▷ a = (α_ y x a).hom ≫ g ▷ (x ⊗ a) ≫ (α_ y' x a).inv
    simp))

/-- Whiskering a morphism by `y` on the left is letting `y` act afterwards. -/
theorem mulLeftMap_whiskerLeft {x x' : A} (f : x ⟶ x') (y : A) :
    mulLeftMap k (y ◁ f) = (mulLeftComp k x y).hom ≫
      Bicategory.whiskerRight (mulLeftMap k f) (mulLeftHom k y) ≫ (mulLeftComp k x' y).inv :=
  Subtype.ext (NatTrans.ext (funext fun (a : A) => by
    change (y ◁ f) ▷ a = (α_ y x a).hom ≫ y ◁ (f ▷ a) ≫ (α_ y x' a).inv
    simp))

/-- The two ways of comparing the action of `z ⊗ y ⊗ x` with three successive actions agree. -/
theorem mulLeftMap_associator_inv (x y z : A) :
    mulLeftMap k (α_ z y x).inv = (mulLeftComp k (y ⊗ x) z).hom ≫
      Bicategory.whiskerRight (mulLeftComp k x y).hom (mulLeftHom k z) ≫
        (Bicategory.associator _ _ _).hom ≫
          Bicategory.whiskerLeft (mulLeftHom k x) (mulLeftComp k y z).inv ≫
            (mulLeftComp k x (z ⊗ y)).inv :=
  Subtype.ext (NatTrans.ext (funext fun (a : A) => by
    change (α_ z y x).inv ▷ a = (α_ z (y ⊗ x) a).hom ≫ z ◁ (α_ y x a).hom ≫ 𝟙 _ ≫
      (α_ z y (x ⊗ a)).inv ≫ (α_ (z ⊗ y) x a).inv
    monoidal))

/-- Letting the unit act first changes nothing. -/
theorem mulLeftMap_rightUnitor (x : A) :
    mulLeftMap k (ρ_ x).hom = (mulLeftComp k (𝟙_ A) x).hom ≫
      Bicategory.whiskerRight (mulLeftOne k).hom (mulLeftHom k x) ≫
        (Bicategory.leftUnitor _).hom :=
  Subtype.ext (NatTrans.ext (funext fun (a : A) => by
    change (ρ_ x).hom ▷ a = (α_ x (𝟙_ A) a).hom ≫ x ◁ (λ_ a).hom ≫ 𝟙 _
    simp))

/-- Letting the unit act afterwards changes nothing. -/
theorem mulLeftMap_leftUnitor (x : A) :
    mulLeftMap k (λ_ x).hom = (mulLeftComp k x (𝟙_ A)).hom ≫
      Bicategory.whiskerLeft (mulLeftHom k x) (mulLeftOne k).hom ≫
        (Bicategory.rightUnitor _).hom :=
  Subtype.ext (NatTrans.ext (funext fun (a : A) => by
    change (λ_ x).hom ▷ a = (α_ (𝟙_ A) x a).hom ≫ (λ_ (x ⊗ a)).hom ≫ 𝟙 _
    simp))

end HigherFusion.Suspension

namespace FurtherTheory

open TensorCat HigherFusion.Suspension

/-- The inclusion of the delooping of a multifusion category `A` into the 2-category `Mod(A)` of its
finite semisimple right module categories: the point goes to `A` as a right module category over
itself, a 1-morphism `X` to the module functor `a ↦ X ⊗ a` and a morphism of `A` to the
transformation that it induces.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.25 -/
def deloopingInclusion (k : Type w) [Field k] (A : Type u) [Category.{v} A] [Preadditive A]
    [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
    [IsMultifusion k A] : MonoidalDelooping A ⥤ᵖ SemisimpleModuleCat.{v, u} k A where
  obj _ := TensorCat.Suspension.regular k A
  map (X : Aᴹᵒᵖ) := mulLeftHom k (unmop X)
  map₂ {_ _ _ _} f := mulLeftMap k (Quiver.Hom.unmop (C := A) f)
  map₂_id _ := Subtype.ext (NatTrans.ext (funext fun _ => id_whiskerRight _ _))
  map₂_comp _ _ := Subtype.ext (NatTrans.ext (funext fun _ => comp_whiskerRight _ _ _))
  mapId _ := mulLeftOne k
  mapComp (X Y : Aᴹᵒᵖ) := mulLeftComp k (unmop X) (unmop Y)
  map₂_whisker_left (X : Aᴹᵒᵖ) _ _ g :=
    mulLeftMap_whiskerRight k (Quiver.Hom.unmop (C := A) g) (unmop X)
  map₂_whisker_right f (Y : Aᴹᵒᵖ) :=
    mulLeftMap_whiskerLeft k (Quiver.Hom.unmop (C := A) f) (unmop Y)
  map₂_associator (X Y Z : Aᴹᵒᵖ) := mulLeftMap_associator_inv k (unmop X) (unmop Y) (unmop Z)
  map₂_left_unitor (X : Aᴹᵒᵖ) := mulLeftMap_rightUnitor k (unmop X)
  map₂_right_unitor (X : Aᴹᵒᵖ) := mulLeftMap_leftUnitor k (unmop X)

section SingleObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type*} [Bicategory D]

/-- A morphism of `C` as a 2-morphism of the delooping of `Cᴹᵒᵖ`. -/
abbrev toDelooping {X Y : C} (f : X ⟶ Y) :
    Quiver.Hom (V := MonoidalDelooping.star Cᴹᵒᵖ ⟶ .star Cᴹᵒᵖ) (mop (mop X)) (mop (mop Y)) :=
  f.mop.mop

/-- A pseudofunctor out of the delooping of `Cᴹᵒᵖ`, read on the one-object bicategory of `C`: in
both, `X` and then `Y` is `X ⊗ Y`. -/
def onSingleObj (F : MonoidalDelooping Cᴹᵒᵖ ⥤ᵖ D) : MonoidalSingleObj C ⥤ᵖ D where
  obj _ := F.obj (.star _)
  map (X : C) := F.map (mop (mop X))
  map₂ {_ _} {X Y : C} (f : X ⟶ Y) := F.map₂ (toDelooping f)
  map₂_id _ := F.map₂_id _
  map₂_comp {_ _} {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :=
    F.map₂_comp (toDelooping f) (toDelooping g)
  mapId _ := F.mapId _
  mapComp (X Y : C) := F.mapComp (mop (mop X)) (mop (mop Y))
  map₂_whisker_left {_ _ _} (X : C) {Y Z : C} (g : Y ⟶ Z) :=
    F.map₂_whisker_left (mop (mop X)) (toDelooping g)
  map₂_whisker_right {_ _ _} {X Y : C} (f : X ⟶ Y) (Z : C) :=
    F.map₂_whisker_right (toDelooping f) (mop (mop Z))
  map₂_associator (X Y Z : C) := F.map₂_associator (mop (mop X)) (mop (mop Y)) (mop (mop Z))
  map₂_left_unitor (X : C) := F.map₂_left_unitor (mop (mop X))
  map₂_right_unitor (X : C) := F.map₂_right_unitor (mop (mop X))

end SingleObj

end FurtherTheory

namespace HigherFusion.Suspension

open TensorCat CategoryTheory.SemisimpleModuleCat

section Inclusion

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [Preadditive Cᴹᵒᵖ] [Linear k Cᴹᵒᵖ] [MonoidalPreadditive Cᴹᵒᵖ] [MonoidalLinear k Cᴹᵒᵖ]

/-- The inclusion of the delooping of a multifusion category `C` into the 2-category of its finite
semisimple left module categories: the point goes to `C` as a module over itself, a 1-morphism `X`
to the module functor `c ↦ c ⊗ X` and a morphism of `C` to the transformation that it induces. It is
`FurtherTheory.deloopingInclusion`, the inclusion of the delooping of the multifusion category
`Cᴹᵒᵖ`, read on the one-object bicategory of `C`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.25
Convention: the source's construction for the tensor opposite, as composing `X` then `Y` in the delooping gives `X ⊗ Y`: the point goes to the regular left module, `C` as a right one over `Cᴹᵒᵖ`, which is multifusion exactly when `C` is. -/
def inclusion [IsMultifusion k Cᴹᵒᵖ] :
    MonoidalSingleObj C ⥤ᵖ SemisimpleModuleCat.{v, u} k Cᴹᵒᵖ :=
  FurtherTheory.onSingleObj (FurtherTheory.deloopingInclusion k Cᴹᵒᵖ)

end Inclusion

open MonadBimod in
/-- The inclusion of the delooping of `C` into its idempotent completion: the point goes to its
identity monad, and 1-morphisms and 2-morphisms to themselves as bimodules and bimodule maps
between identity monads.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.102
Convention: the fully faithful 2-functor of the source for a one-object 2-category: the delooping of a monoidal category whose idempotents split; the completion is by separable monads. -/
def completionInclusion (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [∀ a b : MonoidalSingleObj C, IsIdempotentComplete (a ⟶ b)] :
    MonoidalSingleObj C ⥤ᵖ SeparableMonad (MonoidalSingleObj C) where
  obj s := .trivial s
  map X := ofHom X
  map₂ f := ofHomMap f
  map₂_id := (IdempotentCompletion.inclusion _).map₂_id
  map₂_comp := (IdempotentCompletion.inclusion _).map₂_comp
  mapId s := isoMk (ofHomIdHom s) (𝟙 (𝟙 s)) (Category.id_comp _) (Category.id_comp _)
  mapComp X Y := IdempotentCompletion.ofHomCompIso X Y
  map₂_whisker_left := (IdempotentCompletion.inclusion _).map₂_whisker_left
  map₂_whisker_right := (IdempotentCompletion.inclusion _).map₂_whisker_right
  map₂_associator := (IdempotentCompletion.inclusion _).map₂_associator
  map₂_left_unitor := (IdempotentCompletion.inclusion _).map₂_left_unitor
  map₂_right_unitor := (IdempotentCompletion.inclusion _).map₂_right_unitor

end HigherFusion.Suspension

end
