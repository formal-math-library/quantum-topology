/-
The idempotent completion of a bicategory with grading shifts: the comparison pseudofunctor, the
grading shifts and the graded 2-homs.
-/
import Canon.CategoryTheory.Bicategory.LocalIdempotentCompletion
import Canon.Lemmas.CategoryTheory.KaroubiLinear
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Idempotents.FunctorExtension
import Mathlib.CategoryTheory.Shift.Basic

/-!
# The idempotent completion of a bicategory with grading shifts

Let `B` be a bicategory whose categories of 1-morphisms are preadditive, linear over a ring `k`
and carry grading shifts `f ↦ f{t}`, `t ∈ ℤ`.  Its idempotent completion `LocalIdempotentCompletion B` has the objects of `B`,
and its category of 1-morphisms from `a` to `b` is the Karoubi envelope of that of `B`; the
1-morphisms are the pairs `(f, e)` of a 1-morphism of `B` and an idempotent 2-morphism on it.

## Main definitions

* `CategoryTheory.Bicategory.LocalIdempotentCompletion.inclusion B`: the comparison
  pseudofunctor from `B` to its idempotent completion, `f ↦ (f, 𝟙)`.
* `CategoryTheory.Bicategory.LocalIdempotentCompletion.shiftFunctor a b t`: the grading shift
  `(f, e) ↦ (f{t}, e{t})` of the 1-morphisms of the completion.
* `CategoryTheory.Bicategory.gradedIdempotentCompletion k B`: the idempotent completion with
  its comparison pseudofunctor, its grading shifts and its graded 2-homs, the `k`-modules
  `⨁ t : ℤ, Hom(x{t}, y)`: a triple of data on the bicategory `LocalIdempotentCompletion B`.
* `CategoryTheory.Bicategory.gradedHomDegree k x y t`: the summand of degree `t` of a graded
  2-hom, a submodule.
-/

namespace CategoryTheory.Bicategory.LocalIdempotentCompletion

open Idempotents

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- The object of the idempotent completion of `B` that an object of `B` gives. -/
def of (a : B) : LocalIdempotentCompletion B :=
  a

variable (B) in
/-- The comparison pseudofunctor from a bicategory `B` to its idempotent completion.  It is the
identity on objects, and on the category of 1-morphisms from `a` to `b` it is the canonical
embedding into the Karoubi envelope: a 1-morphism `f` goes to `(f, 𝟙)`, and a 2-morphism to
itself.  It preserves the identity 1-morphisms, and it preserves the composition of 1-morphisms
up to the isomorphism whose underlying 2-morphism of `B` is the identity. -/
def inclusion : Pseudofunctor B (LocalIdempotentCompletion B) where
  obj := of
  map {a b} f := (toKaroubi (a ⟶ b)).obj f
  map₂ {a b} _ _ η := (toKaroubi (a ⟶ b)).map η
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId _ := Iso.refl _
  mapComp f g :=
    { hom := ⟨𝟙 (f ≫ g), by
        change 𝟙 (f ≫ g) ≫ 𝟙 (f ≫ g) ≫ hcomp₂ (𝟙 f) (𝟙 g) = 𝟙 (f ≫ g)
        simp⟩
      inv := ⟨𝟙 (f ≫ g), by
        change hcomp₂ (𝟙 f) (𝟙 g) ≫ 𝟙 (f ≫ g) ≫ 𝟙 (f ≫ g) = 𝟙 (f ≫ g)
        simp⟩
      hom_inv_id := Karoubi.Hom.ext (Category.comp_id _)
      inv_hom_id := Karoubi.Hom.ext (by
        change 𝟙 (f ≫ g) ≫ 𝟙 (f ≫ g) = hcomp₂ (𝟙 f) (𝟙 g)
        simp) }
  map₂_whisker_left f g h η := Karoubi.Hom.ext (by
    change f ◁ η = 𝟙 (f ≫ g) ≫ hcomp₂ (𝟙 f) η ≫ 𝟙 (f ≫ h)
    simp [hcomp₂])
  map₂_whisker_right {_ _ _ f g} η h := Karoubi.Hom.ext (by
    change η ▷ h = 𝟙 (f ≫ h) ≫ hcomp₂ η (𝟙 h) ≫ 𝟙 (g ≫ h)
    simp [hcomp₂])
  map₂_associator f g h := Karoubi.Hom.ext (by
    change (α_ f g h).hom = 𝟙 ((f ≫ g) ≫ h) ≫ hcomp₂ (𝟙 (f ≫ g)) (𝟙 h) ≫
      (hcomp₂ (hcomp₂ (𝟙 f) (𝟙 g)) (𝟙 h) ≫ (α_ f g h).hom) ≫ hcomp₂ (𝟙 f) (𝟙 (g ≫ h)) ≫
        𝟙 (f ≫ g ≫ h)
    simp)
  map₂_left_unitor {a _} f := Karoubi.Hom.ext (by
    change (λ_ f).hom = 𝟙 (𝟙 a ≫ f) ≫ hcomp₂ (𝟙 (𝟙 a)) (𝟙 f) ≫ (λ_ f).hom ≫ 𝟙 f
    simp)
  map₂_right_unitor {_ b} f := Karoubi.Hom.ext (by
    change (ρ_ f).hom = 𝟙 (f ≫ 𝟙 b) ≫ hcomp₂ (𝟙 f) (𝟙 (𝟙 b)) ≫ (ρ_ f).hom ≫ 𝟙 f
    simp)

/-- The categories of 1-morphisms of the idempotent completion of `B` are preadditive when those
of `B` are: 2-morphisms are added as 2-morphisms of `B`. -/
instance homPreadditive [∀ a b : B, Preadditive (a ⟶ b)] (a b : LocalIdempotentCompletion B) :
    Preadditive (a ⟶ b) :=
  inferInstanceAs (Preadditive (Karoubi (a.as ⟶ b.as)))

/-- The categories of 1-morphisms of the idempotent completion of `B` are linear over `k` when
those of `B` are: a scalar multiplies the underlying 2-morphism of `B`. -/
instance homLinear (k : Type*) [Semiring k] [∀ a b : B, Preadditive (a ⟶ b)]
    [∀ a b : B, Linear k (a ⟶ b)] (a b : LocalIdempotentCompletion B) : Linear k (a ⟶ b) :=
  Karoubi.linear k (C := a.as ⟶ b.as)

variable [∀ a b : B, HasShift (a ⟶ b) ℤ]

/-- The grading shift by `t` of the 1-morphisms from `a` to `b` of the idempotent completion of
`B`: the functor on the Karoubi envelope that extends the shift by `t` of the 1-morphisms of `B`
followed by the comparison functor.  It takes `(f, e)` to `(f{t}, e{t})`. -/
def shiftFunctor (a b : LocalIdempotentCompletion B) (t : ℤ) : (a ⟶ b) ⥤ (a ⟶ b) :=
  (functorExtension₁ (a.as ⟶ b.as) (a.as ⟶ b.as)).obj
    (CategoryTheory.shiftFunctor (a.as ⟶ b.as) t ⋙ (inclusion B).mapFunctor a.as b.as)

end CategoryTheory.Bicategory.LocalIdempotentCompletion

namespace CategoryTheory.Bicategory

open LocalIdempotentCompletion

universe w v u

variable (k : Type*) [Ring k] (B : Type u) [Bicategory.{w, v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
  [∀ a b : B, HasShift (a ⟶ b) ℤ]

/-- The idempotent completion of a bicategory `B` whose categories of 1-morphisms are
preadditive, linear over `k` and carry shifts by the integers: the bicategory
`LocalIdempotentCompletion B` with, in this order, its comparison pseudofunctor, its grading
shifts and its graded 2-homs.

* The completion has the objects of `B`.  Its category of 1-morphisms from `a` to `b` is the
  Karoubi envelope of that of `B`, with the composition induced by that of `B`
  (`LocalIdempotentCompletion.bicategory`); it is preadditive and linear over `k`.
* The first component is the comparison pseudofunctor from `B`: the identity on objects and, on
  each category of 1-morphisms, the canonical embedding into the Karoubi envelope.
* The second component is the grading shift: the shift `x{t}` of a 1-morphism `x = (f, e)` of
  the completion is `(f{t}, e{t})`, and the shift by `t` is the extension to the Karoubi envelope
  of the shift of `B` followed by the comparison.
* The third component is the graded 2-hom: for 1-morphisms `x` and `y` from `a` to `b` of the
  completion it is the `k`-module `⨁ t : ℤ, Hom(x{t}, y)`, the direct sum, over the integers
  `t`, of the modules of 2-morphisms of the completion from `x{t}` to `y`.

See more: cautis-lauda-implicit-structure p.6
See more: cautis-lauda-implicit-structure p.5
See more: khovanov-lauda-iii p.39
Convention: the idempotent completion (local Karoubi envelope) of any bicategory whose categories of 1-morphisms are preadditive, linear over a ring k and carry shifts by the integers, with the direct sum over all shifts as graded 2-hom; the composite of f and g is f ≫ g, in diagrammatic order. -/
def gradedIdempotentCompletion :
    Pseudofunctor B (LocalIdempotentCompletion B) ×
      (∀ a b : LocalIdempotentCompletion B, ℤ → (a ⟶ b) ⥤ (a ⟶ b)) ×
      (∀ {a b : LocalIdempotentCompletion B}, (a ⟶ b) → (a ⟶ b) → ModuleCat.{w} k) :=
  (inclusion B, LocalIdempotentCompletion.shiftFunctor, fun {a b} x y => ModuleCat.of k
    (DirectSum ℤ fun t => ((LocalIdempotentCompletion.shiftFunctor a b t).obj x ⟶ y)))

variable {B}

/-- The summand of degree `t` of the graded 2-hom from `x` to `y` of the idempotent completion:
the submodule of the elements that are a single 2-morphism `x{t} ⟶ y` placed in degree `t`, the
image of the inclusion of the summand of index `t` of the direct sum. -/
def gradedHomDegree {a b : LocalIdempotentCompletion B} (x y : a ⟶ b) (t : ℤ) :
    Submodule k ((gradedIdempotentCompletion k B).2.2 x y) :=
  LinearMap.range (DirectSum.lof k ℤ _ t)

end CategoryTheory.Bicategory
