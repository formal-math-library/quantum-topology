import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Quotient

/-!
# The projectivization of a preadditive category

For a preadditive category `C`, its *projectivization* `C/±` has the objects of `C`, and a
morphism of `C/±` is a morphism of `C` taken up to sign: `f` and `-f` become equal, and
nothing else is identified.  Composition is inherited from `C`, which is possible because
`(±f) ≫ (±g) = ±(f ≫ g)`.

Bar-Natan uses this construction to state the functoriality of Khovanov homology under link
cobordisms, which holds only up to an overall sign: the categories `Kob/±` and `Kob/±h` are
the projectivizations of his categories `Kob` and `Kob/h` of formal complexes.

## Main definitions

* `BarNatan.Projectivization C`: the category `C/±`.
* `BarNatan.Projectivization.functor C`: the quotient functor `C ⥤ C/±`.
-/

open CategoryTheory

namespace BarNatan

universe v u

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- Two parallel morphisms of a preadditive category are *equal up to sign* when they are equal
or one is the negative of the other. -/
def signRel : HomRel C :=
  fun _ _ f g => f = g ∨ f = -g

/-- The **projectivization** `C/±` of a preadditive category `C`: the category with the same
objects as `C` in which every morphism is identified with its negative.  It is the quotient of
`C` by the relation `signRel C`.

See more: bar-natan-tangles-cobordisms p.31 -/
abbrev Projectivization : Type u :=
  Quotient (signRel C)

namespace Projectivization

/-- The category structure of the projectivization: that of the quotient category. -/
instance instCategory : Category.{v} (Projectivization C) :=
  inferInstanceAs (Category.{v} (Quotient (signRel C)))

/-- The quotient functor `C ⥤ C/±` from a preadditive category to its projectivization: the
identity on objects, sending a morphism to its class up to sign, so that a morphism and its
negative have the same image and nothing else is identified.

See more: bar-natan-tangles-cobordisms p.31 -/
def functor : C ⥤ Projectivization C :=
  Quotient.functor (signRel C)

end Projectivization

end BarNatan
