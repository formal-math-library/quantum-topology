import Mathlib.Algebra.Field.Defs
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Algebras over a field, as vector spaces with a multiplication

An algebra structure on a vector space: a bilinear, associative multiplication with a two-sided
identity element. `OverField/Sanity.lean` compares it with Mathlib's `Algebra` over a `Ring`.
-/

/-- An algebra structure on the vector space `V` over the field `F`: a multiplication
`V × V → V` that is bilinear over `F` and associative and has a two-sided identity element.
The multiplication need not be commutative, and `V` may have any dimension.

See more: standard textbooks -/
structure AlgebraOverField (F : Type*) [Field F] (V : Type*) [AddCommGroup V] [Module F V] where
  /-- The multiplication `(a, b) ↦ a b`, linear over `F` in each argument. -/
  mul : V →ₗ[F] V →ₗ[F] V
  /-- The multiplication is associative. -/
  mul_assoc : ∀ a b c : V, mul (mul a b) c = mul a (mul b c)
  /-- Some element is a left and right identity for the multiplication. -/
  exists_one : ∃ e : V, ∀ a : V, mul e a = a ∧ mul a e = a
