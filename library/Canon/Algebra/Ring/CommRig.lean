import Mathlib.Algebra.Ring.Defs

/-!
# Commutative rigs

A commutative rig, or commutative semiring, is a set with an addition and a multiplication that
are both commutative monoid structures, such that multiplication distributes over addition and
the additive identity is absorbing.  Mathlib's class for this notion is `CommSemiring`.

Here the notion is stated as a condition `IsCommRig add mul zero one` on two binary operations
and two elements of a type, so that it can be asked of operations that are not given by a type
class, such as `max` and `+` on the natural numbers.

## Main definitions

* `IsCommRig add mul zero one`: the operations `add` and `mul`, with the identity elements
  `zero` and `one`, make the type a commutative rig.
-/

/-- The binary operations `add` and `mul` on `R` make it a commutative rig, with the elements
`zero` and `one` as their identities: `add` is associative and commutative with identity `zero`,
`mul` is associative and commutative with identity `one`, `mul` distributes over `add`, and
`zero` is absorbing for `mul`.  Since both operations are commutative, the laws are asked on one
side only.

See more: baez-dolan-higher-dimensional-algebra-tqft p.29 -/
def IsCommRig {R : Type*} (add mul : R → R → R) (zero one : R) : Prop :=
  ((∀ a b c, add (add a b) c = add a (add b c)) ∧ (∀ a b, add a b = add b a) ∧
      ∀ a, add zero a = a) ∧
    ((∀ a b c, mul (mul a b) c = mul a (mul b c)) ∧ (∀ a b, mul a b = mul b a) ∧
      ∀ a, mul one a = a) ∧
    (∀ a b c, mul a (add b c) = add (mul a b) (mul a c)) ∧
    ∀ a, mul zero a = zero
