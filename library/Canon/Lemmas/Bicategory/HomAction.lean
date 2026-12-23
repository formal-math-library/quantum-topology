import Canon.TensorCat.ModuleEnd
import Canon.Lemmas.TensorCat.Functor
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Endomorphisms of an object of a bicategory acting on morphism categories

Let `a` and `b` be objects of a bicategory. The monoidal category `a ⟶ a` of endomorphisms of
`a` acts on the category `a ⟶ b` by composition, and composition on the right with an
endomorphism of `b` commutes with this action.

* `TensorCat.homLeftAction a b`: the action `c ⊙ₗ m = c ≫ m` of `a ⟶ a` on `a ⟶ b`, with the
  associativity and unit constraints of the bicategory. It is not a global instance: for
  `b = a` it would compete with the action of a monoidal category on itself.
* `TensorCat.postcompLeftLinear P`: the module structure of `m ↦ m ≫ P`, the associativity
  constraint.
* `TensorCat.postcompEnd k a P`, `TensorCat.postcompFunctor k a b`: when `a ⟶ b` is `k`-linear
  and composition with `P` is `k`-linear and right exact, `m ↦ m ≫ P` is a module endofunctor,
  and `P ↦ (- ≫ P)` is a functor from `b ⟶ b` to the monoidal opposite of the dual category
  `TensorCat.ModuleEnd k (a ⟶ a) (a ⟶ b)`; it is monoidal (`TensorCat.postcompMonoidal`), and
  additive and linear when composition is bilinear.

For a bicategory with one object this is right multiplication in a monoidal category, see
`Canon/Lemmas/TensorCat/ModuleEndRegular.lean`.
-/

namespace TensorCat

open CategoryTheory Bicategory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

universe w₁ w v u

section Action

variable {B : Type u} [Bicategory.{w, v} B] (a b : B)

/-- The monoidal category of endomorphisms of an object `a` of a bicategory acts on the
category of morphisms from `a` to `b` by composition. -/
@[instance_reducible]
def homLeftAction : MonoidalLeftAction (a ⟶ a) (a ⟶ b) where
  actionObj c m := c ≫ m
  actionHomLeft f m := f ▷ m
  actionHomRight c _ _ f := c ◁ f
  actionAssocIso c c' m := α_ c c' m
  actionUnitIso m := Bicategory.leftUnitor m
  actionHom_def := by intros; rfl
  actionHomRight_id := by intros; simp
  id_actionHomLeft := by intros; simp
  actionHom_comp := by
    intros
    simp [Bicategory.whisker_exchange_assoc]
  actionAssocIso_hom_naturality := by
    intros
    simp [MonoidalCategory.tensorHom_def]
  actionUnitIso_hom_naturality := by intros; simp
  whiskerLeft_actionHomLeft := by intros; simp
  whiskerRight_actionHomLeft := by intros; simp
  associator_actionHom := by intros; simp
  leftUnitor_actionHom := by intros; simp
  rightUnitor_actionHom := by intros; simp

end Action

attribute [local instance] homLeftAction

section Postcomp

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

/-- Composition on the right with a morphism `P : b ⟶ b` commutes with the action of the
endomorphisms of `a` through the associativity constraint. -/
@[instance_reducible]
def postcompLeftLinear (P : b ⟶ b) : (postcomp a P).LeftLinear (a ⟶ a) where
  μₗ c m := (α_ c m P).inv
  δₗ c m := (α_ c m P).hom
  μₗ_naturality_left := by
    intro c c' f m
    change f ▷ (m ≫ P) ≫ (α_ c' m P).inv = (α_ c m P).inv ≫ (f ▷ m) ▷ P
    simp
  μₗ_naturality_right := by
    intro c m m' f
    change c ◁ (f ▷ P) ≫ (α_ c m' P).inv = (α_ c m P).inv ≫ (c ◁ f) ▷ P
    simp
  μₗ_associativity := by
    intro c c' m
    change (α_ (c ≫ c') m P).inv ≫ (α_ c c' m).hom ▷ P =
      (α_ c c' (m ≫ P)).hom ≫ c ◁ (α_ c' m P).inv ≫ (α_ c (c' ≫ m) P).inv
    bicategory
  μₗ_unitality := by
    intro m
    change (Bicategory.leftUnitor (m ≫ P)).hom =
      (α_ (𝟙 a) m P).inv ≫ (Bicategory.leftUnitor m).hom ▷ P
    bicategory
  δₗ_naturality_left := by
    intro c c' f m
    change (f ▷ m) ▷ P ≫ (α_ c' m P).hom = (α_ c m P).hom ≫ f ▷ (m ≫ P)
    simp
  δₗ_naturality_right := by
    intro c m m' f
    change (c ◁ f) ▷ P ≫ (α_ c m' P).hom = (α_ c m P).hom ≫ c ◁ (f ▷ P)
    simp
  δₗ_associativity := by
    intro c c' m
    change (α_ (c ≫ c') m P).hom ≫ (α_ c c' (m ≫ P)).hom =
      (α_ c c' m).hom ▷ P ≫ (α_ c (c' ≫ m) P).hom ≫ c ◁ (α_ c' m P).hom
    bicategory
  δₗ_unitality_inv := by
    intro m
    change (Bicategory.leftUnitor (m ≫ P)).inv =
      (Bicategory.leftUnitor m).inv ▷ P ≫ (α_ (𝟙 a) m P).hom
    bicategory
  μₗ_comp_δₗ c m := (Bicategory.associator c m P).inv_hom_id
  δₗ_comp_μₗ c m := (Bicategory.associator c m P).hom_inv_id

end Postcomp

section Functor

variable (k : Type w₁) [Ring k] {B : Type u} [Bicategory.{w, v} B] (a b : B)
  [Preadditive (a ⟶ b)] [Linear k (a ⟶ b)]
  [∀ P : b ⟶ b, (postcomp a P).Additive] [∀ P : b ⟶ b, (postcomp a P).Linear k]
  [∀ P : b ⟶ b, Limits.PreservesFiniteColimits (postcomp a P)]

variable {b} in
/-- Composition on the right with `P : b ⟶ b`, as a module endofunctor of the category of
morphisms `a ⟶ b` over the endomorphisms of `a`. -/
def postcompEnd (P : b ⟶ b) : ModuleEnd k (a ⟶ a) (a ⟶ b) where
  toFunctor := postcomp a P
  additive := inferInstance
  linear := inferInstance
  preservesFiniteColimits := inferInstance
  leftLinear := postcompLeftLinear P

variable {a b}

@[simp]
theorem postcompEnd_toFunctor_obj (P : b ⟶ b) (m : a ⟶ b) :
    (postcompEnd k a P).toFunctor.obj m = m ≫ P := rfl

@[simp]
theorem postcompEnd_toFunctor_map (P : b ⟶ b) {m m' : a ⟶ b} (f : m ⟶ m') :
    (postcompEnd k a P).toFunctor.map f = f ▷ P := rfl

/-- A morphism `φ : P ⟶ Q` gives the morphism of module endofunctors with components
`m ◁ φ`. -/
def postcompEndMap {P Q : b ⟶ b} (φ : P ⟶ Q) : postcompEnd k a P ⟶ postcompEnd k a Q :=
  ⟨{ app := fun m => m ◁ φ
     naturality := fun m m' f => by
      change f ▷ P ≫ m' ◁ φ = m ◁ φ ≫ f ▷ Q
      exact (Bicategory.whisker_exchange f φ).symm },
    fun c m => by
      change (α_ c m P).hom ≫ c ◁ m ◁ φ = (c ≫ m) ◁ φ ≫ (α_ c m Q).hom
      simp⟩

@[simp]
theorem natTrans_postcompEndMap_app {P Q : b ⟶ b} (φ : P ⟶ Q) (m : a ⟶ b) :
    (ModuleEnd.natTrans (postcompEndMap k (a := a) φ)).app m = m ◁ φ := rfl

theorem postcompEndMap_id (P : b ⟶ b) :
    postcompEndMap k (a := a) (𝟙 P) = 𝟙 (postcompEnd k a P) := by
  ext m
  simp

theorem postcompEndMap_comp {P Q R : b ⟶ b} (φ : P ⟶ Q) (ψ : Q ⟶ R) :
    postcompEndMap k (a := a) (φ ≫ ψ) = postcompEndMap k φ ≫ postcompEndMap k ψ := by
  ext m
  simp

variable (a b)

/-- Composition on the right, as a functor from the endomorphisms of `b` to the monoidal
opposite of the dual category of the category of morphisms `a ⟶ b`. -/
def postcompFunctor : (b ⟶ b) ⥤ (ModuleEnd k (a ⟶ a) (a ⟶ b))ᴹᵒᵖ where
  obj P := mop (postcompEnd k a P)
  map φ := (postcompEndMap k φ).mop
  map_id P := Quiver.Hom.unmop_inj (postcompEndMap_id k P)
  map_comp φ ψ := Quiver.Hom.unmop_inj (postcompEndMap_comp k φ ψ)

variable {a b}

@[simp]
theorem postcompFunctor_obj (P : b ⟶ b) :
    (postcompFunctor k a b).obj P = mop (postcompEnd k a P) := rfl

@[simp]
theorem postcompFunctor_map {P Q : b ⟶ b} (φ : P ⟶ Q) :
    (postcompFunctor k a b).map φ = (postcompEndMap k φ).mop := rfl

variable (a b)

/-- The identity functor is composition with the identity morphism of `b`. -/
def postcompUnitIso : 𝟙_ (ModuleEnd k (a ⟶ a) (a ⟶ b)) ≅ postcompEnd k a (𝟙 b) :=
  ModuleEnd.isoMk (NatIso.ofComponents (fun m => (Bicategory.rightUnitor m).symm) (by
    intro m m' f
    change f ≫ (Bicategory.rightUnitor m').inv = (Bicategory.rightUnitor m).inv ≫ f ▷ 𝟙 b
    simp)) (fun c m => by
      change 𝟙 _ ≫ c ◁ (Bicategory.rightUnitor m).inv =
        (Bicategory.rightUnitor (c ≫ m)).inv ≫ (α_ c m (𝟙 b)).hom
      simp)

variable {a b}

/-- Composition with `P` followed by composition with `Q` is composition with `P ≫ Q`. -/
def postcompTensorIso (P Q : b ⟶ b) :
    postcompEnd k a Q ⊗ postcompEnd k a P ≅ postcompEnd k a (P ≫ Q) :=
  ModuleEnd.isoMk (NatIso.ofComponents (fun m => α_ m P Q) (by
    intro m m' f
    change (f ▷ P) ▷ Q ≫ (α_ m' P Q).hom = (α_ m P Q).hom ≫ f ▷ (P ≫ Q)
    simp)) (fun c m => by
      change ((α_ c m P).hom ▷ Q ≫ (α_ c (m ≫ P) Q).hom) ≫ c ◁ (α_ m P Q).hom =
        (α_ (c ≫ m) P Q).hom ≫ (α_ c m (P ≫ Q)).hom
      simp)

@[simp]
theorem natTrans_postcompUnitIso_hom_app (m : a ⟶ b) :
    (ModuleEnd.natTrans (postcompUnitIso k a b).hom).app m = (Bicategory.rightUnitor m).inv :=
  rfl

@[simp]
theorem natTrans_postcompUnitIso_inv_app (m : a ⟶ b) :
    (ModuleEnd.natTrans (postcompUnitIso k a b).inv).app m = (Bicategory.rightUnitor m).hom :=
  rfl

@[simp]
theorem natTrans_postcompTensorIso_hom_app (P Q : b ⟶ b) (m : a ⟶ b) :
    (ModuleEnd.natTrans (postcompTensorIso k (a := a) P Q).hom).app m = (α_ m P Q).hom := rfl

@[simp]
theorem natTrans_postcompTensorIso_inv_app (P Q : b ⟶ b) (m : a ⟶ b) :
    (ModuleEnd.natTrans (postcompTensorIso k (a := a) P Q).inv).app m = (α_ m P Q).inv := rfl

variable (a b)

/-- The monoidal structure of composition on the right. -/
def postcompCoreMonoidal : (postcompFunctor k a b).CoreMonoidal where
  εIso := (postcompUnitIso k a b).mop
  μIso P Q := (postcompTensorIso k P Q).mop
  μIso_hom_natural_left := by
    intro P Q φ R
    apply Quiver.Hom.unmop_inj
    ext m
    simp
  μIso_hom_natural_right := by
    intro P Q R φ
    apply Quiver.Hom.unmop_inj
    ext m
    simp
  associativity := by
    intro P Q R
    apply Quiver.Hom.unmop_inj
    ext m
    simp
  left_unitality := by
    intro P
    apply Quiver.Hom.unmop_inj
    ext m
    simp
  right_unitality := by
    intro P
    apply Quiver.Hom.unmop_inj
    ext m
    simp

instance postcompMonoidal : (postcompFunctor k a b).Monoidal :=
  (postcompCoreMonoidal k a b).toMonoidal

end Functor

section Linear

variable (k : Type w₁) [Ring k] {B : Type u} [Bicategory.{w, v} B] (a b : B)
  [Preadditive (a ⟶ a)] [Linear k (a ⟶ a)] [Preadditive (a ⟶ b)] [Linear k (a ⟶ b)]
  [Preadditive (b ⟶ b)] [Linear k (b ⟶ b)] [ActionLinear k (a ⟶ a) (a ⟶ b)]
  [∀ P : b ⟶ b, (postcomp a P).Additive] [∀ P : b ⟶ b, (postcomp a P).Linear k]
  [∀ P : b ⟶ b, Limits.PreservesFiniteColimits (postcomp a P)]
  [∀ m : a ⟶ b, (precomp b m).Additive] [∀ m : a ⟶ b, (precomp b m).Linear k]

instance postcompFunctor_additive : (postcompFunctor k a b).Additive where
  map_add := by
    intro P Q φ ψ
    apply Quiver.Hom.unmop_inj
    ext m
    exact (precomp b m).map_add

instance postcompFunctor_linear : (postcompFunctor k a b).Linear k where
  map_smul := by
    intro P Q φ r
    apply Quiver.Hom.unmop_inj
    ext m
    exact (precomp b m).map_smul r φ

end Linear

end TensorCat
