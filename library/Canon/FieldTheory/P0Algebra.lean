/-
Commutative differential graded algebras and P₀ algebras given by graded pieces inside a module.
-/
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Set.Basic

/-!
# Commutative dg algebras and P₀ algebras of elements

Algebras of observables are cut out of one module of formal series, degree by degree.  The two
predicates of this file say that such graded pieces, with operations given on the whole module,
form a commutative differential graded algebra, respectively one with a Poisson bracket of
cohomological degree one.

## Main definitions

* `IsCommDGAlgebraOn`: the pieces form a commutative dg algebra.
* `IsP0AlgebraOn`: they form a commutative dg algebra with a shifted Poisson bracket.
-/

universe u v

/-- The pieces `S p ⊆ V`, one for each degree `p : ℤ`, with the unit `one`, the product `mul` and
the differential `d` form a **commutative differential graded algebra**: each piece is a
submodule, degrees add under the product, which is bilinear, associative, unital and graded
commutative, and `d` is a linear derivation of degree `1` with square zero.

See more: costello-gwilliam-factorization-algebra p.12
See more: standard notion (commutative differential graded algebras)
Convention: the operations are maps of an ambient module, and only their values on the pieces count. -/
structure IsCommDGAlgebraOn (R : Type u) [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]
    (S : ℤ → Set V) (one : V) (mul : V → V → V) (d : V → V) : Prop where
  /-- Zero lies in every piece. -/
  zero_mem : ∀ p, 0 ∈ S p
  /-- The pieces are closed under sums. -/
  add_mem : ∀ p, ∀ a ∈ S p, ∀ b ∈ S p, a + b ∈ S p
  /-- The pieces are closed under scalars. -/
  smul_mem : ∀ p, ∀ (c : R), ∀ a ∈ S p, c • a ∈ S p
  /-- The unit has degree zero. -/
  one_mem : one ∈ S 0
  /-- Degrees add under the product. -/
  mul_mem : ∀ p q, ∀ a ∈ S p, ∀ b ∈ S q, mul a b ∈ S (p + q)
  /-- The differential has degree one. -/
  d_mem : ∀ p, ∀ a ∈ S p, d a ∈ S (p + 1)
  /-- The product is additive in the first factor. -/
  add_mul : ∀ p q, ∀ a ∈ S p, ∀ a' ∈ S p, ∀ b ∈ S q, mul (a + a') b = mul a b + mul a' b
  /-- The product commutes with scalars in the first factor. -/
  smul_mul : ∀ p q, ∀ (c : R), ∀ a ∈ S p, ∀ b ∈ S q, mul (c • a) b = c • mul a b
  /-- The unit is neutral. -/
  one_mul : ∀ p, ∀ a ∈ S p, mul one a = a
  /-- The product is associative. -/
  mul_assoc : ∀ p q r, ∀ a ∈ S p, ∀ b ∈ S q, ∀ c ∈ S r, mul (mul a b) c = mul a (mul b c)
  /-- The product is graded commutative. -/
  mul_comm : ∀ p q, ∀ a ∈ S p, ∀ b ∈ S q, mul a b = (p * q).negOnePow • mul b a
  /-- The differential is additive. -/
  d_add : ∀ p, ∀ a ∈ S p, ∀ b ∈ S p, d (a + b) = d a + d b
  /-- The differential commutes with scalars. -/
  d_smul : ∀ p, ∀ (c : R), ∀ a ∈ S p, d (c • a) = c • d a
  /-- The differential squares to zero. -/
  d_d : ∀ p, ∀ a ∈ S p, d (d a) = 0
  /-- The Leibniz rule. -/
  d_mul : ∀ p q, ∀ a ∈ S p, ∀ b ∈ S q, d (mul a b) = mul (d a) b + p.negOnePow • mul a (d b)

/-- The pieces form a **P₀ algebra**: a commutative differential graded algebra with a bracket
`br` of cohomological degree `+1` that is bilinear, graded antisymmetric after the shift of
degrees by one, a graded derivation in each argument, satisfies the graded Jacobi identity, and
of which the differential is a derivation.

See more: costello-gwilliam-factorization-algebra p.12
See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 2, P₀ algebras: 1-shifted Poisson algebras)
Convention: the signs are those of a Lie bracket on the pieces shifted by one: the antisymmetry carries the parity of (p + 1)(q + 1), and a bracket passes an element of degree q with the parity of (p + 1) q. -/
structure IsP0AlgebraOn (R : Type u) [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]
    (S : ℤ → Set V) (one : V) (mul : V → V → V) (d : V → V) (br : V → V → V) : Prop
    extends IsCommDGAlgebraOn R S one mul d where
  /-- The bracket has degree one. -/
  br_mem : ∀ p q, ∀ a ∈ S p, ∀ b ∈ S q, br a b ∈ S (p + q + 1)
  /-- The bracket is additive in the first argument. -/
  add_br : ∀ p q, ∀ a ∈ S p, ∀ a' ∈ S p, ∀ b ∈ S q, br (a + a') b = br a b + br a' b
  /-- The bracket commutes with scalars in the first argument. -/
  smul_br : ∀ p q, ∀ (c : R), ∀ a ∈ S p, ∀ b ∈ S q, br (c • a) b = c • br a b
  /-- The bracket is antisymmetric for the shifted degrees. -/
  br_comm : ∀ p q, ∀ a ∈ S p, ∀ b ∈ S q,
    br a b = -(((p + 1) * (q + 1)).negOnePow • br b a)
  /-- The bracket with an element is a derivation of the product. -/
  br_mul : ∀ p q r, ∀ a ∈ S p, ∀ b ∈ S q, ∀ c ∈ S r,
    br a (mul b c) = mul (br a b) c + ((p + 1) * q).negOnePow • mul b (br a c)
  /-- The Jacobi identity. -/
  jacobi : ∀ p q r, ∀ a ∈ S p, ∀ b ∈ S q, ∀ c ∈ S r,
    br a (br b c) = br (br a b) c + ((p + 1) * (q + 1)).negOnePow • br b (br a c)
  /-- The differential is a derivation of the bracket. -/
  d_br : ∀ p q, ∀ a ∈ S p, ∀ b ∈ S q,
    d (br a b) = br (d a) b + (p + 1).negOnePow • br a (d b)
