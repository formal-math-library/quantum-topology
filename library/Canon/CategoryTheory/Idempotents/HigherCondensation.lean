/-
Condensations in an `n`-category, by induction on `n`.
-/
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# Condensations in an `n`-category

A condensation of an object `X` onto an object `Y` of an `n`-category is defined by induction on
`n`: for `n = 0` it is an equality `X = Y`; for `n ≥ 1` it consists of 1-morphisms `f : X ⟶ Y`
and `g : Y ⟶ X` and of a condensation of the composite `g` then `f` onto the identity of `Y`, in
the `(n - 1)`-category of endomorphisms of `Y`.

The definition uses very little of an `n`-category: its objects, the `(n - 1)`-category of
morphisms between two objects, the identity 1-morphisms and the composition of 1-morphisms; no
law enters.  `CategoryTheory.PreNCategory n` is this part of the structure, for every `n`.

## Main definitions

* `CategoryTheory.PreNCategory`: objects, hom `(n - 1)`-categories, identities and composition,
  level by level; `PreNCategory.ofCategory` and `PreNCategory.ofBicategory` for the categories and
  bicategories of Mathlib.
* `CategoryTheory.PreNCategory.Condensation`: condensations.

## See more

* T. Johnson-Freyd, *On the classification of topological orders*, Section II.A.
* D. Gaiotto, T. Johnson-Freyd, *Condensations in higher categories*.
-/

universe t w v u

namespace CategoryTheory

/-- The structures of level `n` together with the type of objects of each of them.  At level `0`
they are the types, each with itself as type of objects.  At level `n + 1` a structure consists
of a type of objects, for any two objects `X`, `Y` a structure of level `n`, whose objects are
the 1-morphisms from `X` to `Y`, an identity 1-morphism of each object and a composition of
1-morphisms; its type of objects is the first of these. -/
def PreNCategory.level : ℕ → Σ S : Type (u + 1), S → Type u
  | 0 => ⟨Type u, fun X => X⟩
  | n + 1 =>
    ⟨Σ (Obj : Type u) (Hom : Obj → Obj → (level n).1),
        (∀ X, (level n).2 (Hom X X)) ×
          (∀ X Y Z, (level n).2 (Hom X Y) → (level n).2 (Hom Y Z) → (level n).2 (Hom X Z)),
      fun C => C.1⟩

/-- The part of the structure of an `n`-category that speaks of objects and 1-morphisms at every
level: a type for `n = 0`; for `n + 1` a type of objects, for any two objects `X`, `Y` such a
structure `Hom X Y` for `n`, whose objects are the 1-morphisms from `X` to `Y`, identity
1-morphisms and a composition of 1-morphisms.  No law is imposed. -/
def PreNCategory (n : ℕ) : Type (u + 1) :=
  (PreNCategory.level n).1

namespace PreNCategory

/-- The type of objects. -/
def Obj {n : ℕ} (C : PreNCategory.{u} n) : Type u :=
  (level n).2 C

/-- The structure of level `n + 1` with the given objects, structures of morphisms, identities
and composition. -/
def mk {n : ℕ} (Obj : Type u) (Hom : Obj → Obj → PreNCategory.{u} n)
    (id : ∀ X, (Hom X X).Obj) (comp : ∀ X Y Z, (Hom X Y).Obj → (Hom Y Z).Obj → (Hom X Z).Obj) :
    PreNCategory.{u} (n + 1) :=
  ⟨Obj, Hom, id, comp⟩

variable {n : ℕ} (C : PreNCategory.{u} (n + 1))

/-- The structure of level `n` of the morphisms from `X` to `Y`. -/
def Hom (X Y : C.Obj) : PreNCategory.{u} n :=
  C.2.1 X Y

/-- The identity 1-morphism of `X`. -/
def id (X : C.Obj) : (C.Hom X X).Obj :=
  C.2.2.1 X

/-- The composite of `f : X ⟶ Y` and `g : Y ⟶ Z`, with `f` applied first. -/
def comp {X Y Z : C.Obj} (f : (C.Hom X Y).Obj) (g : (C.Hom Y Z).Obj) : (C.Hom X Z).Obj :=
  C.2.2.2 X Y Z f g

/-- A category as a structure of level `1`: its objects, with the types of morphisms as homs. -/
def ofCategory (C : Type u) [Category.{v} C] : PreNCategory.{max t u v} 1 :=
  mk (n := 0) (ULift.{max t v} C) (fun X Y => ULift.{max t u} (X.down ⟶ Y.down))
    (fun X => ⟨𝟙 X.down⟩) fun _ _ _ f g => ⟨f.down ≫ g.down⟩

/-- A bicategory as a structure of level `2`: its objects, with the categories of 1-morphisms as
homs. -/
def ofBicategory (B : Type u) [Bicategory.{w, v} B] : PreNCategory.{max u v w} 2 :=
  mk (ULift.{max v w} B) (fun X Y => ofCategory.{u} (X.down ⟶ Y.down)) (fun X => ⟨𝟙 X.down⟩)
    fun _ _ _ f g => ⟨f.down ≫ g.down⟩

/-- A condensation of the object `X` onto the object `Y` of an `n`-category, by induction on
`n`.  For `n = 0` it is an equality `X = Y`.  For `n + 1` it consists of a 1-morphism
`f : X ⟶ Y`, a 1-morphism `g : Y ⟶ X` and a condensation of the composite endomorphism of `Y`
that applies `g` first and `f` second onto the identity 1-morphism of `Y`; this last one is a
condensation between two objects of the `n`-category of endomorphisms of `Y`.

So in a category it is a pair of morphisms `f`, `g` with `g ≫ f = 𝟙 Y`, and in a bicategory a pair
of 1-morphisms with 2-morphisms `g ≫ f ⟶ 𝟙 Y` and `𝟙 Y ⟶ g ≫ f` whose composite on `𝟙 Y` is the
identity.

See more: johnson-freyd-classification-topological-orders p.5
Convention: an `n`-category enters through the data that the definition uses, a `PreNCategory n`: objects, for any two the `(n-1)`-category of morphisms, identity 1-morphisms and composites of 1-morphisms, with no laws; a 0-category is a type. -/
def Condensation : ∀ {n : ℕ} (C : PreNCategory.{u} n), C.Obj → C.Obj → Type u
  | 0, _, X, Y => ULift.{u} (PLift (X = Y))
  | _ + 1, C, X, Y =>
    Σ (f : (C.Hom X Y).Obj) (g : (C.Hom Y X).Obj), Condensation (C.Hom Y Y) (C.comp g f) (C.id Y)

end PreNCategory

end CategoryTheory
