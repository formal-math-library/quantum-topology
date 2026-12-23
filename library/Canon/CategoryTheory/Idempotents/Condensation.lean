/-
Condensations and condensation monads in a bicategory, and Karoubi complete bicategories.
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Retract

/-!
# Condensations in a bicategory

A projection onto a direct summand consists of two maps `X ⟶ Y ⟶ X` whose composite `Y ⟶ X ⟶ Y`
is the identity.  One categorical level up, the identity of `Y` is only asked to be a retract of
the composite: this is a condensation of `X` onto `Y`.  The composite `X ⟶ Y ⟶ X` of a
condensation is then no longer an idempotent, but it carries a multiplication and a
comultiplication making it a condensation monad, and a bicategory is Karoubi complete when every
condensation monad comes from a condensation in this way.

## Main definitions

* `CategoryTheory.Bicategory.Condensation`: a condensation of one object onto another.
* `CategoryTheory.Bicategory.CondensationMonad`: a condensation monad on an endomorphism.
* `CategoryTheory.Bicategory.Condensation.mul`, `CategoryTheory.Bicategory.Condensation.comul`:
  the multiplication and comultiplication that a condensation induces on its endomorphism.
* `CategoryTheory.Bicategory.IsKaroubiComplete`: Karoubi complete bicategories.
* `CategoryTheory.Bicategory.IsAdjunctible`: 1-morphisms with adjoints of all orders on both
  sides.
* `CategoryTheory.Bicategory.IsAdditive`, `CategoryTheory.Bicategory.IsLinear`: additive and
  linear bicategories.

## See more

* T. Johnson-Freyd, *On the classification of topological orders*, Section II.A.
* D. Gaiotto, T. Johnson-Freyd, *Condensations in higher categories*.
-/

universe w v u

namespace CategoryTheory.Bicategory

open Limits

variable {B : Type u} [Bicategory.{w, v} B]

/-- A condensation of the object `X` onto the object `Y` of a bicategory: 1-morphisms
`f : X ⟶ Y` and `g : Y ⟶ X`, and 2-morphisms `𝟙 Y ⟶ g ≫ f` and `g ≫ f ⟶ 𝟙 Y` whose composite
`𝟙 Y ⟶ g ≫ f ⟶ 𝟙 Y` is the identity.  Here `g ≫ f` is the endomorphism of `Y` that applies `g`
first and `f` second, and the two 2-morphisms exhibit the identity 1-morphism of `Y` as a
retract of it.

This is the notion usually called a 2-condensation: the level `2` case of the inductively defined
condensations `CategoryTheory.PreNCategory.Condensation`, with which the tests identify it.

See more: D. Gaiotto, T. Johnson-Freyd, *Condensations in higher categories*, 2-condensations; T. D. Décoppet, *Multifusion categories and finite semisimple 2-categories*, Section 1 -/
structure Condensation (X Y : B) where
  /-- The 1-morphism from `X` to `Y`. -/
  f : X ⟶ Y
  /-- The 1-morphism from `Y` back to `X`. -/
  g : Y ⟶ X
  /-- The identity 1-morphism of `Y` is a retract of `g ≫ f`: this is the condensation of
  `g ≫ f` onto `𝟙 Y` in the category of endomorphisms of `Y`. -/
  retract : Retract (𝟙 Y) (g ≫ f)

/-- A condensation monad on the object `X`, carried by the 1-morphism `e : X ⟶ X`: a
multiplication `mul : e ≫ e ⟶ e` and a comultiplication `comul : e ⟶ e ≫ e` such that `mul` is
associative, `comul` is compatible with `mul` on either side (the two Frobenius laws: the
composite `mul ≫ comul` is also obtained from `e ≫ e` by comultiplying one of the two factors
and multiplying the new middle factor with the other one), and `comul ≫ mul` is the identity of
`e`.  No unit and no counit is part of the structure.

It replaces the equation `e ≫ e = e` of an idempotent by the two 2-morphisms.  That `comul` is
coassociative is not a field, because it follows from the Frobenius laws and the last law.

See more: johnson-freyd-classification-topological-orders p.5
Convention: stated for bicategories, the case `n = 2` of the source's `n`-categories, as the explicit list of 2-morphisms and laws. On a locally discrete bicategory it is the case `n = 1`: an idempotent endomorphism. -/
structure CondensationMonad {X : B} (e : X ⟶ X) where
  /-- The multiplication. -/
  mul : e ≫ e ⟶ e
  /-- The comultiplication. -/
  comul : e ⟶ e ≫ e
  /-- The multiplication is associative. -/
  mul_assoc : (α_ e e e).inv ≫ mul ▷ e ≫ mul = e ◁ mul ≫ mul
  /-- Frobenius law: comultiplying the left factor and then multiplying the right two is
  multiplying and then comultiplying. -/
  frobenius_right : comul ▷ e ≫ (α_ e e e).hom ≫ e ◁ mul = mul ≫ comul
  /-- Frobenius law: comultiplying the right factor and then multiplying the left two is
  multiplying and then comultiplying. -/
  frobenius_left : e ◁ comul ≫ (α_ e e e).inv ≫ mul ▷ e = mul ≫ comul
  /-- Comultiplying and then multiplying is the identity. -/
  comul_mul : comul ≫ mul = 𝟙 e

/-- The multiplication on the endomorphism `c.f ≫ c.g` of `X` induced by a condensation `c` of
`X` onto `Y`: in `c.f ≫ c.g ≫ c.f ≫ c.g` the middle `c.g ≫ c.f` is sent to the identity of `Y`
by the retraction of `c`. -/
def Condensation.mul {X Y : B} (c : Condensation X Y) : (c.f ≫ c.g) ≫ (c.f ≫ c.g) ⟶ c.f ≫ c.g :=
  (α_ c.f c.g (c.f ≫ c.g)).hom ≫ c.f ◁ (α_ c.g c.f c.g).inv ≫ c.f ◁ (c.retract.r ▷ c.g) ≫
    c.f ◁ (λ_ c.g).hom

/-- The comultiplication on the endomorphism `c.f ≫ c.g` of `X` induced by a condensation `c`
of `X` onto `Y`: the identity of `Y`, inserted between `c.f` and `c.g`, is sent to `c.g ≫ c.f`
by the section of `c`. -/
def Condensation.comul {X Y : B} (c : Condensation X Y) :
    c.f ≫ c.g ⟶ (c.f ≫ c.g) ≫ (c.f ≫ c.g) :=
  c.f ◁ (λ_ c.g).inv ≫ c.f ◁ (c.retract.i ▷ c.g) ≫ c.f ◁ (α_ c.g c.f c.g).hom ≫
    (α_ c.f c.g (c.f ≫ c.g)).inv

variable (B) in
/-- A Karoubi complete bicategory: every category of 1-morphisms is idempotent complete, and
every condensation monad comes from a condensation.  The second condition says that for a
condensation monad on `e : X ⟶ X` there are an object `Y`, a condensation `c` of `X` onto `Y`
and an isomorphism between `c.f ≫ c.g` and `e` that carries the multiplication and the
comultiplication induced by `c` to those of the monad.

See more: johnson-freyd-classification-topological-orders p.5
See more: johnson-freyd-classification-topological-orders p.6
Convention: stated for bicategories, the case `n = 2` of the source's `n`-categories. The condition on the categories of 1-morphisms is the case `n = 1`: every idempotent splits. -/
class IsKaroubiComplete : Prop where
  /-- Every condensation monad is, up to isomorphism, the one induced by a condensation. -/
  factors {X : B} {e : X ⟶ X} (P : CondensationMonad e) : ∃ (Y : B) (c : Condensation X Y)
    (φ : c.f ≫ c.g ≅ e), c.mul ≫ φ.hom = (φ.hom ▷ (c.f ≫ c.g) ≫ e ◁ φ.hom) ≫ P.mul ∧
      c.comul ≫ φ.hom ▷ (c.f ≫ c.g) ≫ e ◁ φ.hom = φ.hom ≫ P.comul
  /-- In every category of 1-morphisms the idempotents split. -/
  homIdempotentComplete (a b : B) : IsIdempotentComplete (a ⟶ b)

/-- The 1-morphism `f` is fully adjunctible: it has a right adjoint and a left adjoint, each of
these has both adjoints again, and so on without end.  In symbols, there are 1-morphisms
`l k : X ⟶ Y` and `r k : Y ⟶ X` for all integers `k`, with `l 0 = f`, forming a chain of
adjunctions `⋯ ⊣ r (-1) ⊣ l 0 ⊣ r 0 ⊣ l 1 ⊣ ⋯`. -/
def IsAdjunctible {X Y : B} (f : X ⟶ Y) : Prop :=
  ∃ (l : ℤ → (X ⟶ Y)) (r : ℤ → (Y ⟶ X)), l 0 = f ∧
    ∀ k : ℤ, Nonempty (l k ⊣ r k) ∧ Nonempty (r k ⊣ l (k + 1))

variable (B) in
/-- An additive bicategory: a bicategory with additive categories of 1-morphisms and additive
composition that has direct sums of objects.  In detail, every category of 1-morphisms has
finite biproducts, whiskering by a 1-morphism on either side preserves sums of 2-morphisms,
there is a zero object (an object whose identity 1-morphism is a zero 1-morphism), and any two
objects `X₁`, `X₂` have a direct sum: an object `S` with inclusions `ι₁`, `ι₂` and projections
`π₁`, `π₂` such that `ι₁ ≫ π₁` and `ι₂ ≫ π₂` are isomorphic to identities, `ι₁ ≫ π₂` and
`ι₂ ≫ π₁` are zero, and the identity of `S` is a biproduct of `π₁ ≫ ι₁` and `π₂ ≫ ι₂`.

See more: standard textbooks
Convention: stated for bicategories, the case `n = 2` of the source's `n`-categories; the source only names the direct sum, and the conditions listed are the usual ones for bicategories. -/
class IsAdditive [∀ a b : B, Preadditive (a ⟶ b)] : Prop where
  /-- Direct sums of 1-morphisms. -/
  homBiproducts (a b : B) : HasFiniteBiproducts (a ⟶ b)
  /-- Whiskering on the left preserves sums. -/
  whiskerLeft_add {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η θ : g ⟶ h) :
    f ◁ (η + θ) = f ◁ η + f ◁ θ
  /-- Whiskering on the right preserves sums. -/
  add_whiskerRight {a b c : B} {f g : a ⟶ b} (η θ : f ⟶ g) (h : b ⟶ c) :
    (η + θ) ▷ h = η ▷ h + θ ▷ h
  /-- There is a zero object. -/
  zero : ∃ Z : B, IsZero (𝟙 Z)
  /-- Any two objects have a direct sum. -/
  directSum (X₁ X₂ : B) : ∃ (S : B) (ι₁ : X₁ ⟶ S) (ι₂ : X₂ ⟶ S) (π₁ : S ⟶ X₁) (π₂ : S ⟶ X₂),
    Nonempty (ι₁ ≫ π₁ ≅ 𝟙 X₁) ∧ Nonempty (ι₂ ≫ π₂ ≅ 𝟙 X₂) ∧ IsZero (ι₁ ≫ π₂) ∧
      IsZero (ι₂ ≫ π₁) ∧ ∃ b : BinaryBicone (π₁ ≫ ι₁) (π₂ ≫ ι₂),
        Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ 𝟙 S)

/-- An `R`-linear bicategory: the 2-morphisms between two given 1-morphisms form an `R`-module,
and every composition of 2-morphisms is `R`-linear in each variable.  For the composition
inside a category of 1-morphisms this is the linearity of that category, which is assumed; the
fields say it for whiskering by a 1-morphism on either side, which together with the first
gives it for horizontal composition.

See more: standard textbooks
Convention: stated for bicategories, the case `n = 2` of the source's `n`-categories, and over any semiring `R` in place of the complex numbers. -/
class IsLinear (R : Type*) [Semiring R] (B : Type u) [Bicategory.{w, v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear R (a ⟶ b)] : Prop where
  /-- Whiskering on the left preserves sums. -/
  whiskerLeft_add {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η θ : g ⟶ h) :
    f ◁ (η + θ) = f ◁ η + f ◁ θ
  /-- Whiskering on the right preserves sums. -/
  add_whiskerRight {a b c : B} {f g : a ⟶ b} (η θ : f ⟶ g) (h : b ⟶ c) :
    (η + θ) ▷ h = η ▷ h + θ ▷ h
  /-- Whiskering on the left commutes with scalars. -/
  whiskerLeft_smul {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (r : R) (η : g ⟶ h) :
    f ◁ (r • η) = r • (f ◁ η)
  /-- Whiskering on the right commutes with scalars. -/
  smul_whiskerRight {a b c : B} {f g : a ⟶ b} (r : R) (η : f ⟶ g) (h : b ⟶ c) :
    (r • η) ▷ h = r • (η ▷ h)

end CategoryTheory.Bicategory
