/-
Categories in which the sequences of composable non-identity morphisms have bounded length.
-/
import Mathlib.CategoryTheory.EqToHom
import Mathlib.Combinatorics.Quiver.Path

/-!
# Bounded chains of non-identity morphisms

A sequence of composable morphisms of a category `C` from `x` to `y` is a Mathlib
`Quiver.Path x y`. This file says when every such sequence without identity morphisms has
length at most `n`; the cube category `2^n` is an example.

## Main definitions

* `Burnside.ChainLengthLE C n`: every sequence of composable non-identity morphisms of `C`
  has length at most `n`.
-/

universe v u

open CategoryTheory

namespace Burnside

/-- None of the morphisms of the sequence `p` is an identity. -/
def NoIdentity {C : Type u} [Category.{v} C] : ∀ {x y : C}, Quiver.Path x y → Prop
  | _, _, Quiver.Path.nil => True
  | _, _, Quiver.Path.cons p f => NoIdentity p ∧ ∀ h, f ≠ eqToHom h

/-- Every sequence of composable non-identity morphisms of the category `C` has length at
most `n`.

See more: lawson-lipshitz-sarkar-burnside p.45 -/
def ChainLengthLE (C : Type u) [Category.{v} C] (n : ℕ) : Prop :=
  ∀ {x y : C} (p : Quiver.Path x y), NoIdentity p → p.length ≤ n

end Burnside
