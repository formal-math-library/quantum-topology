/-
The bicategory of a category with scalars as 2-morphisms, and the orbit category of the group
with two elements.
-/
import Canon.CategoryTheory.Bicategory.Linear.Additive
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
import Mathlib.Data.ZMod.Basic

/-!
# The linearisation of a category, as a bicategory

For a commutative ring `R` and a category `C`, the bicategory `Linearisation R C` has the objects
of `C` as objects and the morphisms of `C` as 1-morphisms, composed as in `C`; the 2-morphisms
from `f` to `g` are the elements of `R` when `f = g`, and only zero otherwise.  Vertical
composition is the multiplication of `R`, whiskering does nothing and all constraints are `1`.

For a nontrivial ring `R`:

* `CategoryTheory.Linearisation.not_isZero`: no 1-morphism is a zero object of its category of
  1-morphisms, so two objects are joined by a non-zero 1-morphism as soon as `C` has a morphism
  between them;
* `CategoryTheory.Linearisation.mono_of_isFullyFaithful`: a fully faithful 1-morphism is a
  monomorphism of `C`;
* `CategoryTheory.Linearisation.equivalenceOfIso`: an isomorphism of `C` is an equivalence;
* `CategoryTheory.Linearisation.isSimple_of_forall_isIso`: an object into which every
  monomorphism of `C` is an isomorphism is a simple object.

## The orbit category of the group with two elements

`CategoryTheory.OrbitZ2` is the category of the two orbits of the group `ℤ/2`, the free orbit and
the point, with the equivariant maps: the two translations of the free orbit, one map from the
free orbit to the point, and none back.  In its linearisation both objects are simple
(`CategoryTheory.OrbitZ2.isSimple`), they are joined by a 1-morphism, and they are not
equivalent (`CategoryTheory.OrbitZ2.isEmpty_equivalence`).
-/

universe u v w

namespace CategoryTheory

/-- The objects of the linearisation over `R` of the category `C`: the objects of `C`. -/
structure Linearisation (R : Type u) (C : Type w) : Type w where
  /-- The object of `C`. -/
  as : C

namespace Linearisation

variable {R : Type u} {C : Type w} [Category.{v} C]

/-- The 1-morphisms of `Linearisation R C`: the morphisms of `C`. -/
structure Hom (a b : Linearisation R C) : Type v where
  /-- The morphism of `C`. -/
  as : a.as ⟶ b.as

variable [CommRing R]

/-- The group of 2-morphisms from `f` to `g`: all of `R` when `f = g`, and zero otherwise. -/
def cells {X Y : C} (f g : X ⟶ Y) : AddSubgroup R where
  carrier := {r | r = 0 ∨ f = g}
  zero_mem' := Or.inl rfl
  add_mem' {r s} hr hs := by
    rcases hr with rfl | h
    · rcases hs with rfl | h
      · exact Or.inl (add_zero 0)
      · exact Or.inr h
    · exact Or.inr h
  neg_mem' {r} hr := hr.imp (fun h => by rw [h, neg_zero]) id

/-- The category of 1-morphisms of `Linearisation R C`: the morphisms from `f` to `g` are the
elements of `R` when `f = g` and only zero otherwise, composed by multiplication. -/
instance homCategory (a b : Linearisation R C) : Category.{u} (Hom a b) where
  Hom f g := cells (R := R) f.as g.as
  id f := ⟨1, Or.inr rfl⟩
  comp η θ := ⟨η.1 * θ.1, by
    rcases η.2 with h | h
    · exact Or.inl (by rw [h, zero_mul])
    · rcases θ.2 with h' | h'
      · exact Or.inl (by rw [h', mul_zero])
      · exact Or.inr (h.trans h')⟩
  id_comp η := Subtype.ext (one_mul η.1)
  comp_id η := Subtype.ext (mul_one η.1)
  assoc η θ κ := Subtype.ext (mul_assoc η.1 θ.1 κ.1)

/-- The element `1` of `R`, as an isomorphism between two equal 1-morphisms. -/
def oneIso {a b : Linearisation R C} {f g : Hom a b} (h : f.as = g.as) : f ≅ g where
  hom := ⟨1, Or.inr h⟩
  inv := ⟨1, Or.inr h.symm⟩
  hom_inv_id := Subtype.ext (mul_one (1 : R))
  inv_hom_id := Subtype.ext (mul_one (1 : R))

/-- The bicategory `Linearisation R C`: the 1-morphisms are composed as in `C`, whiskering does
nothing and the associativity and unit constraints are `1`. -/
instance bicategory : Bicategory.{u, v} (Linearisation R C) where
  Hom a b := Hom a b
  id a := ⟨𝟙 a.as⟩
  comp f g := ⟨f.as ≫ g.as⟩
  homCategory a b := homCategory a b
  whiskerLeft f _ _ η := ⟨η.1, η.2.imp id fun h => congrArg (f.as ≫ ·) h⟩
  whiskerRight η h := ⟨η.1, η.2.imp id fun h' => congrArg (· ≫ h.as) h'⟩
  associator f g h := oneIso (Category.assoc f.as g.as h.as)
  leftUnitor f := oneIso (Category.id_comp f.as)
  rightUnitor f := oneIso (Category.comp_id f.as)
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η := Subtype.ext ((one_mul (η.1 * 1 : R)).trans (mul_one η.1)).symm
  comp_whiskerLeft _ _ _ _ η := Subtype.ext ((one_mul (η.1 * 1 : R)).trans (mul_one η.1)).symm
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id η := Subtype.ext ((one_mul (η.1 * 1 : R)).trans (mul_one η.1)).symm
  whiskerRight_comp η _ _ := Subtype.ext ((one_mul (η.1 * 1 : R)).trans (mul_one η.1)).symm
  whisker_assoc _ _ _ η _ := Subtype.ext ((one_mul (η.1 * 1 : R)).trans (mul_one η.1)).symm
  whisker_exchange η θ := Subtype.ext (mul_comm θ.1 η.1)
  pentagon _ _ _ _ := Subtype.ext (congrArg (fun x : R => 1 * x) (mul_one (1 : R)))
  triangle _ _ := Subtype.ext (mul_one (1 : R))

variable [Nontrivial R]

/-- No 1-morphism of `Linearisation R C` is a zero object of its category of 1-morphisms: its
identity 2-morphism is `1` and not `0`. -/
theorem not_isZero {a b : Linearisation R C} (f : a ⟶ b) : ¬Limits.IsZero f := fun h =>
  one_ne_zero (α := R)
    (congrArg Subtype.val (h.eq_of_src (𝟙 f) (⟨0, Or.inl rfl⟩ : cells (R := R) f.as f.as)))

/-- No object of `Linearisation R C` is a zero object. -/
theorem not_isZeroObject (a : Linearisation R C) : ¬Bicategory.IsZeroObject a := fun h =>
  not_isZero (𝟙 a) (h.isZero _)

/-- A fully faithful 1-morphism of `Linearisation R C` is a monomorphism of `C`: two morphisms
with the same composite are joined by a 2-morphism which is not zero. -/
theorem mono_of_isFullyFaithful {a x : Linearisation R C} (f : a ⟶ x)
    (hf : Bicategory.IsFullyFaithful f) : Mono f.as := by
  refine ⟨fun {c} u v h => ?_⟩
  have := (hf ⟨c⟩).1
  let U : (⟨c⟩ : Linearisation R C) ⟶ a := ⟨u⟩
  let V : (⟨c⟩ : Linearisation R C) ⟶ a := ⟨v⟩
  obtain ⟨η, hη⟩ := (Bicategory.postcomp (⟨c⟩ : Linearisation R C) f).map_surjective
    (show (Bicategory.postcomp _ f).obj U ⟶ (Bicategory.postcomp _ f).obj V from
      (oneIso (R := R) (f := U ≫ f) (g := V ≫ f) h).hom)
  have h1 : η.1 = 1 := congrArg Subtype.val hη
  rcases η.2 with h0 | h0
  · rw [h0] at h1
    exact absurd h1 zero_ne_one
  · exact h0

/-- An isomorphism of `C` is an equivalence of `Linearisation R C`. -/
def equivalenceOfIso {a b : Linearisation R C} (e : a.as ≅ b.as) : Bicategory.Equivalence a b :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := ⟨e.hom⟩) (g := ⟨e.inv⟩)
    (oneIso e.hom_inv_id.symm) (oneIso e.inv_hom_id)

/-- An object of `Linearisation R C` into which every monomorphism of `C` is an isomorphism is
a simple object. -/
theorem isSimple_of_forall_isIso (a : Linearisation R C)
    (h : ∀ (c : C) (f : c ⟶ a.as), Mono f → IsIso f) : Bicategory.IsSimple a :=
  ⟨not_isZeroObject a, fun c f hf =>
    have := h c.as f.as (mono_of_isFullyFaithful f hf)
    Or.inr ⟨equivalenceOfIso (asIso f.as), ⟨Iso.refl _⟩⟩⟩

end Linearisation

/-- The orbits of the group with two elements: the free orbit and the point. -/
inductive OrbitZ2 : Type
  /-- The free orbit, the group acting on itself. -/
  | free : OrbitZ2
  /-- The point. -/
  | point : OrbitZ2

namespace OrbitZ2

/-- The equivariant maps between two orbits: the two translations of the free orbit, the map
from the free orbit to the point, the identity of the point, and none from the point to the
free orbit. -/
def Maps : OrbitZ2 → OrbitZ2 → Type
  | free, free => ZMod 2
  | free, point => Unit
  | point, point => Unit
  | point, free => Empty

/-- The orbit category of the group with two elements. -/
instance : Category OrbitZ2 where
  Hom := Maps
  id X := match X with
    | free => (0 : ZMod 2)
    | point => ()
  comp {X Y Z} f g := match X, Y, Z, f, g with
    | free, free, free, f, g => (show ZMod 2 from f) + (show ZMod 2 from g)
    | free, free, point, _, _ => ()
    | free, point, point, _, _ => ()
    | point, point, point, _, _ => ()
    | free, point, free, _, g => g.elim
    | point, free, _, f, _ => f.elim
    | point, point, free, _, g => g.elim
  id_comp {X Y} f := by
    rcases X with _ | _ <;> rcases Y with _ | _ <;>
      first | exact zero_add (show ZMod 2 from f) | rfl | exact Empty.elim f
  comp_id {X Y} f := by
    rcases X with _ | _ <;> rcases Y with _ | _ <;>
      first | exact add_zero (show ZMod 2 from f) | rfl | exact Empty.elim f
  assoc {W X Y Z} f g h := by
    rcases W with _ | _ <;> rcases X with _ | _ <;> rcases Y with _ | _ <;> rcases Z with _ | _ <;>
      first
      | exact add_assoc (show ZMod 2 from f) (show ZMod 2 from g) (show ZMod 2 from h)
      | rfl
      | exact Empty.elim f
      | exact Empty.elim g
      | exact Empty.elim h

/-- Every monomorphism of the orbit category is an isomorphism: the map from the free orbit to
the point equalises the two translations. -/
theorem isIso_of_mono : ∀ {X Y : OrbitZ2} (f : X ⟶ Y), Mono f → IsIso f
  | free, free, f, _ =>
    have h : (show ZMod 2 from f) + (show ZMod 2 from f) = 0 :=
      (by decide : ∀ z : ZMod 2, z + z = 0) f
    ⟨f, h, h⟩
  | point, point, _, _ => ⟨(), rfl, rfl⟩
  | point, free, f, _ => Empty.elim f
  | free, point, f, _ =>
    absurd (show (0 : ZMod 2) = 1 from (cancel_mono f).1
      (show (show free ⟶ free from (0 : ZMod 2)) ≫ f =
        (show free ⟶ free from (1 : ZMod 2)) ≫ f from rfl)) (by decide)

variable {R : Type u} [CommRing R]

/-- The two objects of the linearisation of the orbit category are not equivalent: there is no
1-morphism from the point to the free orbit. -/
theorem isEmpty_equivalence :
    IsEmpty (Bicategory.Equivalence (⟨free⟩ : Linearisation R OrbitZ2) ⟨point⟩) :=
  ⟨fun e => Empty.elim e.inv.as⟩

/-- Both objects of the linearisation of the orbit category are simple. -/
theorem isSimple [Nontrivial R] (X : Linearisation R OrbitZ2) : Bicategory.IsSimple X :=
  Linearisation.isSimple_of_forall_isIso X fun _ f hf => isIso_of_mono f hf

end OrbitZ2

end CategoryTheory
