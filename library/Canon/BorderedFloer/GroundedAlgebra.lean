/-
Differential algebras over the field with two elements with a ground ring of idempotents.
-/
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Differential algebras over a ground ring of idempotents

The algebras of bordered Floer homology are differential algebras over the field with two
elements that contain their ground ring, a direct sum of finitely many copies of the field.  Its
idempotents are orthogonal cycles that sum to one, and none of them is zero.

## Main definition

* `BorderedFloer.GroundedDGA A I`: such a structure on the algebra `A`, with idempotents indexed
  by `I`.
-/

namespace BorderedFloer

/-- A differential algebra over the field with two elements that contains its ground ring `F₂^I`:
the copy is spanned by the complete family of nonzero orthogonal idempotent cycles `ι i`, `i : I`.

See more: ozsvath-szabo-kauffman-states-bordered p.9 ; lot-bordered-heegaard-floer p.12 ; lot-bordered-heegaard-floer p.11
Convention: the ground ring is given by its idempotents, which need not be central; linearity over it is linearity over `F₂` with these idempotents as cycles. Ungraded: a grading is a further datum (Ozsváth–Szabó p.10), and in characteristic two none is needed (Lipshitz–Ozsváth–Thurston p.11). -/
structure GroundedDGA (A : Type*) [Ring A] [Algebra (ZMod 2) A] (I : Type*) [Fintype I]
    [DecidableEq I] where
  /-- The differential. -/
  d : A →ₗ[ZMod 2] A
  /-- The differential squares to zero. -/
  d_d : ∀ a, d (d a) = 0
  /-- The differential is a derivation. -/
  d_mul : ∀ a b, d (a * b) = d a * b + a * d b
  /-- The idempotents of the ground ring. -/
  ι : I → A
  /-- The idempotents are orthogonal. -/
  ι_mul_ι : ∀ i j, ι i * ι j = if i = j then ι i else 0
  /-- The idempotents sum to one. -/
  sum_ι : ∑ i, ι i = 1
  /-- The idempotents are cycles. -/
  d_ι : ∀ i, d (ι i) = 0
  /-- No idempotent is zero, so the ground ring embeds. -/
  ι_ne_zero : ∀ i, ι i ≠ 0

end BorderedFloer
