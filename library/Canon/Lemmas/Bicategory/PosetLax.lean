/-
Strictly unitary lax functors out of a partial order.
-/
import Mathlib.CategoryTheory.Bicategory.Functor.StrictlyUnitary
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Order.Fin.Basic

/-!
# Strictly unitary lax functors out of a partial order

Let `P` be a partial order, seen as a category and then as a locally discrete bicategory, and
let `B` be any bicategory. A strictly unitary lax functor from `P` to `B` amounts to much less
than its definition asks for (Lawson, Lipshitz, Sarkar, *Khovanov homotopy type, Burnside
category, and products*, Lemma 4.4, where `P` is the cube and `B` the Burnside category): an
object for every element, a 1-morphism for every strict inequality `a < b`, and a 2-morphism
from the composite of the 1-morphisms of `a < b` and `b < c` to the 1-morphism of `a < c`,
subject to one associativity condition for every chain `a < b < c < d`.

This file proves the half of that lemma which constructs functors.

## Main definitions

* `PosetLax.Data P B`: the data above.
* `PosetLax.Data.toFunctor`: the strictly unitary lax functor that they determine.
* `PosetLax.arrowFunctor A`: the functor from the chain `0 < 1` that picks the 1-morphism `A`.

## Main results

* `PosetLax.Data.toFunctor_obj`, `PosetLax.Data.toFunctor_map_of_lt`,
  `PosetLax.Data.toFunctor_mapComp_of_lt`: the functor has the given objects, the given
  1-morphisms on strict inequalities, and the given 2-morphisms on pairs of strict
  inequalities.

## Implementation notes

A morphism of `P` is either an identity or a strict inequality. The inductive family
`PosetLax.Witness` records which, so that the identity can be sent to the identity on the nose
and all verifications are case distinctions on witnesses. Two parallel morphisms of `P` are
equal proofs of an inequality, so the functor sends all 2-morphisms to identities.
-/

open CategoryTheory Bicategory

universe w v u u'

namespace PosetLax

section Aux

variable {B : Type u} [Bicategory.{w, v} B] {x y z : B}

/-- The left unitor is compatible with any 2-morphism out of a composite. -/
theorem leftUnitor_whisker_comp {f : x ⟶ y} {g : y ⟶ z} {k : x ⟶ z} (η : f ≫ g ⟶ k) :
    (λ_ f).hom ▷ g ≫ η = (α_ (𝟙 x) f g).hom ≫ 𝟙 x ◁ η ≫ (λ_ k).hom := by
  rw [leftUnitor_naturality, leftUnitor_comp]
  simp

/-- The triangle identity, followed by any 2-morphism out of a composite. -/
theorem rightUnitor_whisker_comp (f : x ⟶ y) (g : y ⟶ z) {k : x ⟶ z} (η : f ≫ g ⟶ k) :
    (ρ_ f).hom ▷ g ≫ η = (α_ f (𝟙 y) g).hom ≫ f ◁ (λ_ g).hom ≫ η := by
  rw [← Category.assoc, triangle]

/-- The right unitor is compatible with any 2-morphism out of a composite. -/
theorem whisker_rightUnitor_comp {f : x ⟶ y} {g : y ⟶ z} {k : x ⟶ z} (η : f ≫ g ⟶ k) :
    η ▷ 𝟙 z ≫ (ρ_ k).hom = (α_ f g (𝟙 z)).hom ≫ f ◁ (ρ_ g).hom ≫ η := by
  rw [rightUnitor_naturality, rightUnitor_comp, Category.assoc]

/-- The left unitor and its inverse cancel across a trivial transport. -/
theorem leftUnitor_inv_eqToHom_hom (f : x ⟶ y) (e : 𝟙 x ≫ f = 𝟙 x ≫ f) :
    (λ_ f).inv ≫ eqToHom e ≫ (λ_ f).hom = 𝟙 f := by
  simp

/-- The right unitor and its inverse cancel across a trivial transport. -/
theorem rightUnitor_inv_eqToHom_hom (f : x ⟶ y) (e : f ≫ 𝟙 y = f ≫ 𝟙 y) :
    (ρ_ f).inv ≫ eqToHom e ≫ (ρ_ f).hom = 𝟙 f := by
  simp

/-- Transporting a morphism along equalities of its source and target does not change it, as
a heterogeneous equality. -/
theorem eqToHom_comp_comp_eqToHom_heq {C : Type u} [Category.{v} C] {X X' Y Y' : C}
    (f : X ⟶ Y) (e₁ : X' = X) (e₂ : Y = Y') : HEq (eqToHom e₁ ≫ f ≫ eqToHom e₂) f := by
  subst e₁ e₂
  simp

end Aux

/-- The data that determine a strictly unitary lax functor from a partial order `P` to a
bicategory `B`: objects, 1-morphisms for the strict inequalities, and 2-morphisms for the
pairs of composable strict inequalities, associative along chains `a < b < c < d`. -/
structure Data (P : Type u') [PartialOrder P] (B : Type u) [Bicategory.{w, v} B] where
  /-- The object attached to an element. -/
  obj : P → B
  /-- The 1-morphism attached to a strict inequality. -/
  map : ∀ {a b : P}, a < b → (obj a ⟶ obj b)
  /-- The 2-morphism attached to a pair of composable strict inequalities. -/
  mapComp : ∀ {a b c : P} (h₁ : a < b) (h₂ : b < c), map h₁ ≫ map h₂ ⟶ map (h₁.trans h₂)
  /-- The two ways of composing along a chain `a < b < c < d` agree. -/
  assoc : ∀ {a b c d : P} (h₁ : a < b) (h₂ : b < c) (h₃ : c < d),
    mapComp h₁ h₂ ▷ map h₃ ≫ mapComp (h₁.trans h₂) h₃ =
      (α_ (map h₁) (map h₂) (map h₃)).hom ≫ map h₁ ◁ mapComp h₂ h₃ ≫
        mapComp h₁ (h₂.trans h₃)

variable {P : Type u'} [PartialOrder P] {B : Type u} [Bicategory.{w, v} B]

/-- The two ways in which `a ≤ b` can hold in a partial order: `a` and `b` are the same
element, or `a < b`. -/
inductive Witness : P → P → Type u'
  /-- The two elements are the same. -/
  | refl (a : P) : Witness a a
  /-- The first element is strictly below the second. -/
  | lt {a b : P} (h : a < b) : Witness a b

namespace Witness

variable {a b c : P}

/-- There is at most one witness between two elements. -/
instance subsingleton : Subsingleton (Witness a b) := by
  constructor
  intro x y
  cases x with
  | refl =>
    cases y with
    | refl => rfl
    | lt h => exact absurd h (lt_irrefl _)
  | lt h =>
    cases y with
    | refl => exact absurd h (lt_irrefl _)
    | lt h' => rfl

/-- Composition of witnesses, mirroring transitivity of the order. -/
def comp : Witness a b → Witness b c → Witness a c
  | refl _, w => w
  | lt h, refl _ => lt h
  | lt h₁, lt h₂ => lt (h₁.trans h₂)

/-- The witness of an inequality. -/
noncomputable def ofLE (h : a ≤ b) : Witness a b := by
  classical
  exact if e : a = b then e ▸ refl a else lt (lt_of_le_of_ne h e)

end Witness

namespace Data

variable (D : Data P B) {a b c d : P}

/-- The 1-morphism of a witness: the identity, or the given 1-morphism. -/
def mapW : ∀ {a b : P}, Witness a b → (D.obj a ⟶ D.obj b)
  | _, _, .refl _ => 𝟙 _
  | _, _, .lt h => D.map h

/-- The 2-morphism of two composable witnesses: a unitor if one of them is an identity, and
the given 2-morphism otherwise. -/
def mapCompW : ∀ {a b c : P} (w₁ : Witness a b) (w₂ : Witness b c),
    D.mapW w₁ ≫ D.mapW w₂ ⟶ D.mapW (w₁.comp w₂)
  | _, _, _, .refl _, w₂ => (λ_ (D.mapW w₂)).hom
  | _, _, _, .lt h, .refl _ => (ρ_ (D.map h)).hom
  | _, _, _, .lt h₁, .lt h₂ => D.mapComp h₁ h₂

/-- The 2-morphism of two composable witnesses, with any witness for their composite as
target. -/
def mapCompW' (w₁ : Witness a b) (w₂ : Witness b c) (w₁₂ : Witness a c) :
    D.mapW w₁ ≫ D.mapW w₂ ⟶ D.mapW w₁₂ :=
  D.mapCompW w₁ w₂ ≫ eqToHom (congrArg D.mapW (Subsingleton.elim _ _))

/-- With the composite witness as target, `mapCompW'` is `mapCompW`. -/
theorem mapCompW'_self (w₁ : Witness a b) (w₂ : Witness b c) :
    D.mapCompW' w₁ w₂ (w₁.comp w₂) = D.mapCompW w₁ w₂ := by
  simp [mapCompW']

/-- On strict inequalities, `mapCompW'` is the given 2-morphism. -/
theorem mapCompW'_lt (h₁ : a < b) (h₂ : b < c) :
    D.mapCompW' (Witness.lt h₁) (Witness.lt h₂) (Witness.lt (h₁.trans h₂)) = D.mapComp h₁ h₂ :=
  D.mapCompW'_self _ _

/-- The 2-morphisms of witnesses are associative. -/
theorem assocW (w₁ : Witness a b) (w₂ : Witness b c) (w₃ : Witness c d)
    (w₁₂ : Witness a c) (w₂₃ : Witness b d) (w₁₂₃ : Witness a d) :
    D.mapCompW' w₁ w₂ w₁₂ ▷ D.mapW w₃ ≫ D.mapCompW' w₁₂ w₃ w₁₂₃ =
      (α_ (D.mapW w₁) (D.mapW w₂) (D.mapW w₃)).hom ≫ D.mapW w₁ ◁ D.mapCompW' w₂ w₃ w₂₃ ≫
        D.mapCompW' w₁ w₂₃ w₁₂₃ := by
  obtain rfl := Subsingleton.elim w₁₂ (w₁.comp w₂)
  obtain rfl := Subsingleton.elim w₂₃ (w₂.comp w₃)
  obtain rfl := Subsingleton.elim w₁₂₃ ((w₁.comp w₂).comp w₃)
  rw [D.mapCompW'_self, D.mapCompW'_self, D.mapCompW'_self]
  cases w₁ with
  | refl =>
    have e : D.mapCompW' (Witness.refl a) (w₂.comp w₃) (((Witness.refl a).comp w₂).comp w₃) =
        (λ_ _).hom := D.mapCompW'_self _ _
    rw [e]
    exact leftUnitor_whisker_comp (D.mapCompW w₂ w₃)
  | lt h₁ =>
    cases w₂ with
    | refl =>
      have e : D.mapCompW' (Witness.lt h₁) ((Witness.refl b).comp w₃)
          (((Witness.lt h₁).comp (Witness.refl b)).comp w₃) =
            D.mapCompW (Witness.lt h₁) w₃ := D.mapCompW'_self _ _
      rw [e]
      exact rightUnitor_whisker_comp (D.map h₁) (D.mapW w₃) (D.mapCompW (Witness.lt h₁) w₃)
    | lt h₂ =>
      cases w₃ with
      | refl =>
        have e : D.mapCompW' (Witness.lt h₁) ((Witness.lt h₂).comp (Witness.refl c))
            (((Witness.lt h₁).comp (Witness.lt h₂)).comp (Witness.refl c)) =
              D.mapComp h₁ h₂ := D.mapCompW'_self _ _
        rw [e]
        exact whisker_rightUnitor_comp (D.mapComp h₁ h₂)
      | lt h₃ =>
        have e : D.mapCompW' (Witness.lt h₁) ((Witness.lt h₂).comp (Witness.lt h₃))
            (((Witness.lt h₁).comp (Witness.lt h₂)).comp (Witness.lt h₃)) =
              D.mapComp h₁ (h₂.trans h₃) := D.mapCompW'_self _ _
        rw [e]
        exact D.assoc h₁ h₂ h₃

/-- Composing with an identity on the left is the left unitor. -/
theorem mapCompW'_refl_left (w₀ : Witness a a) (w : Witness a b)
    (e : 𝟙 _ ≫ D.mapW w = D.mapW w₀ ≫ D.mapW w) :
    (λ_ (D.mapW w)).inv ≫ eqToHom e ≫ D.mapCompW' w₀ w w = 𝟙 _ := by
  obtain rfl := Subsingleton.elim w₀ (Witness.refl a)
  have e₁ : D.mapCompW' (Witness.refl a) w w = (λ_ (D.mapW w)).hom := D.mapCompW'_self _ _
  rw [e₁]
  exact leftUnitor_inv_eqToHom_hom (D.mapW w) e

/-- Composing with an identity on the right is the right unitor. -/
theorem mapCompW'_refl_right (w : Witness a b) (w₀ : Witness b b)
    (e : D.mapW w ≫ 𝟙 _ = D.mapW w ≫ D.mapW w₀) :
    (ρ_ (D.mapW w)).inv ≫ eqToHom e ≫ D.mapCompW' w w₀ w = 𝟙 _ := by
  obtain rfl := Subsingleton.elim w₀ (Witness.refl b)
  cases w with
  | refl =>
    have e₁ : D.mapCompW' (Witness.refl a) (Witness.refl a) (Witness.refl a) =
        (ρ_ (𝟙 _)).hom := (D.mapCompW'_self _ _).trans unitors_equal
    rw [e₁]
    exact rightUnitor_inv_eqToHom_hom (𝟙 _) e
  | lt h =>
    have e₁ : D.mapCompW' (Witness.lt h) (Witness.refl b) (Witness.lt h) =
        (ρ_ (D.map h)).hom := D.mapCompW'_self _ _
    rw [e₁]
    exact rightUnitor_inv_eqToHom_hom (D.map h) e

/-- On witnesses of strict inequalities, `mapCompW'` is the given 2-morphism up to
transport. -/
theorem mapCompW'_eq_of_lt (w₁ : Witness a b) (w₂ : Witness b c) (w₁₂ : Witness a c)
    (h₁ : a < b) (h₂ : b < c) (e₁ : w₁ = Witness.lt h₁) (e₂ : w₂ = Witness.lt h₂)
    (e₁₂ : w₁₂ = Witness.lt (h₁.trans h₂)) :
    D.mapCompW' w₁ w₂ w₁₂ =
      eqToHom (congrArg₂ (fun x y => D.mapW x ≫ D.mapW y) e₁ e₂) ≫ D.mapComp h₁ h₂ ≫
        eqToHom (congrArg D.mapW e₁₂).symm := by
  subst e₁ e₂ e₁₂
  rw [D.mapCompW'_lt]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The strictly unitary lax functor determined by the data, before the unit 2-morphisms are
filled in. Parallel morphisms of `P` are equal proofs, so all 2-morphisms go to identities. -/
noncomputable def core : StrictlyUnitaryLaxFunctorCore (LocallyDiscrete P) B where
  obj a := D.obj a.as
  map f := D.mapW (Witness.ofLE (leOfHom f.as))
  map_id a := congrArg D.mapW (Subsingleton.elim _ (Witness.refl a.as))
  map₂ _ := 𝟙 _
  map₂_id _ := rfl
  map₂_comp _ _ := (Category.comp_id _).symm
  mapComp f g := D.mapCompW' (Witness.ofLE (leOfHom f.as)) (Witness.ofLE (leOfHom g.as))
    (Witness.ofLE (leOfHom (f ≫ g).as))
  mapComp_naturality_left _ _ :=
    (Category.comp_id _).trans ((Category.id_comp _).symm.trans
      (congrArg (· ≫ _) (id_whiskerRight _ _).symm))
  mapComp_naturality_right _ _ _ _ :=
    (Category.comp_id _).trans ((Category.id_comp _).symm.trans
      (congrArg (· ≫ _) (whiskerLeft_id _ _).symm))
  map₂_leftUnitor _ := (D.mapCompW'_refl_left _ _ _).symm
  map₂_rightUnitor _ := (D.mapCompW'_refl_right _ _ _).symm
  map₂_associator _ _ _ :=
    (congrArg (_ ≫ ·) (Category.comp_id _)).trans (D.assocW _ _ _ _ _ _)

/-- **Lemma 4.4 of Lawson, Lipshitz and Sarkar, for any partial order and any bicategory.**
The strictly unitary lax functor determined by objects, 1-morphisms on strict inequalities and
associative 2-morphisms on pairs of strict inequalities. -/
noncomputable def toFunctor : StrictlyUnitaryLaxFunctor (LocallyDiscrete P) B :=
  StrictlyUnitaryLaxFunctor.mk' D.core

/-- The functor has the given objects. -/
@[simp]
theorem toFunctor_obj (a : LocallyDiscrete P) : D.toFunctor.obj a = D.obj a.as :=
  rfl

/-- The functor sends every morphism over a strict inequality to the given 1-morphism. -/
theorem toFunctor_map_of_lt {a b : LocallyDiscrete P} (f : a ⟶ b) (h : a.as < b.as) :
    D.toFunctor.map f = D.map h :=
  congrArg D.mapW (Subsingleton.elim _ (Witness.lt h))

/-- On a pair of morphisms over strict inequalities, the composition 2-morphism of the
functor is the given 2-morphism, up to the identifications of `toFunctor_map_of_lt`. -/
theorem toFunctor_mapComp_of_lt {a b c : LocallyDiscrete P} (f : a ⟶ b) (g : b ⟶ c)
    (h₁ : a.as < b.as) (h₂ : b.as < c.as) :
    D.toFunctor.mapComp f g =
      eqToHom (congrArg₂ (· ≫ ·) (D.toFunctor_map_of_lt f h₁) (D.toFunctor_map_of_lt g h₂)) ≫
        D.mapComp h₁ h₂ ≫ eqToHom (D.toFunctor_map_of_lt (f ≫ g) (h₁.trans h₂)).symm :=
  D.mapCompW'_eq_of_lt _ _ _ h₁ h₂ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    (Subsingleton.elim _ _)

/-- On a pair of morphisms over strict inequalities, the composition 2-morphism of the
functor is the given 2-morphism, as a heterogeneous equality. -/
theorem toFunctor_mapComp_heq {a b c : LocallyDiscrete P} (f : a ⟶ b) (g : b ⟶ c)
    (h₁ : a.as < b.as) (h₂ : b.as < c.as) :
    HEq (D.toFunctor.mapComp f g) (D.mapComp h₁ h₂) := by
  rw [D.toFunctor_mapComp_of_lt f g h₁ h₂]
  exact eqToHom_comp_comp_eqToHom_heq _ _ _

end Data

section Arrow

variable {B : Type u} [Bicategory.{w, v} B] {X Y : B}

/-- The objects of the data of one 1-morphism. -/
def arrowObj (X Y : B) (i : Fin 2) : B :=
  if i.val = 0 then X else Y

/-- The data, on the chain `0 < 1`, of a single 1-morphism: there are no composable pairs of
strict inequalities, so nothing more is needed. -/
def arrowData (A : X ⟶ Y) : Data (Fin 2) B where
  obj := arrowObj X Y
  map {a b} h :=
    match a, b, h with
    | ⟨0, _⟩, ⟨1, _⟩, _ => A
    | ⟨0, _⟩, ⟨0, _⟩, h => absurd h (lt_irrefl _)
    | ⟨1, _⟩, ⟨0, _⟩, h => absurd (show (1 : ℕ) < 0 from h) (by omega)
    | ⟨1, _⟩, ⟨1, _⟩, h => absurd h (lt_irrefl _)
  mapComp {a b c} h₁ h₂ := absurd (show a.val + 2 ≤ c.val from by
    have h₁' : a.val < b.val := h₁
    have h₂' : b.val < c.val := h₂
    omega) (by have := c.isLt; omega)
  assoc {a b c d} h₁ h₂ h₃ := absurd (show a.val + 2 ≤ c.val from by
    have h₁' : a.val < b.val := h₁
    have h₂' : b.val < c.val := h₂
    omega) (by have := c.isLt; omega)

/-- The strictly unitary lax functor from the chain `0 < 1` that picks a 1-morphism. -/
noncomputable def arrowFunctor (A : X ⟶ Y) :
    StrictlyUnitaryLaxFunctor (LocallyDiscrete (Fin 2)) B :=
  (arrowData A).toFunctor

/-- The functor of a 1-morphism sends the morphism from `0` to `1` to that 1-morphism. -/
theorem arrowFunctor_map (A : X ⟶ Y)
    (f : (⟨0⟩ : LocallyDiscrete (Fin 2)) ⟶ ⟨1⟩) : (arrowFunctor A).map f = A :=
  (arrowData A).toFunctor_map_of_lt f (by decide)

end Arrow

end PosetLax
