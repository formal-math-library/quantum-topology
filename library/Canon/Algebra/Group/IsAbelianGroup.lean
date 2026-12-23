/-
Abelian groups, given by a binary operation on a type.
-/
import Mathlib.Logic.Basic

/-!
# Abelian groups as binary operations

An abelian group is a type with a binary operation that is associative and commutative, has a
two-sided identity element, and in which every element has a two-sided inverse.  The predicate
`IsAbelianGroup G op` says this of the operation `op` on `G`; the identity element and the
inverses are asserted to exist and are not part of the data.  They are unique, and an operation
with this property is the multiplication of exactly one `CommGroup` structure of Mathlib; both
facts are proved with the tests of this file.

## Main definitions

* `IsAbelianGroup G op`: the type `G` with the binary operation `op` is an abelian group.
-/

universe u

/-- The type `G` with the binary operation `op` is an *abelian group*:

* `op` is associative;
* there is an element `e` with `op e a = a` and `op a e = a` for every `a`, the identity element;
* for that `e`, every `a` has an inverse `a'`, with `op a' a = e` and `op a a' = e`;
* `op` is commutative.

The identity element and the inverses are not data: the second and third clauses together form the
field `exists_identity`, which asserts that an identity element exists for which every element has
an inverse.

See more: shoup-computational-intro p.144
See more: stein-ent p.29; shoup-computational-intro p.144 ; stein-ent p.29
Convention: the identity element and the inverses are asserted to exist, as in Shoup's Definition 6.1, and are not carried as data; inverses are two-sided and refer to the identity element of the same clause. -/
structure IsAbelianGroup (G : Type u) (op : G → G → G) : Prop where
  /-- The operation is associative. -/
  assoc : ∀ a b c : G, op (op a b) c = op a (op b c)
  /-- There is a two-sided identity element, for which every element has a two-sided inverse. -/
  exists_identity : ∃ e : G, (∀ a : G, op e a = a ∧ op a e = a) ∧
    ∀ a : G, ∃ a' : G, op a' a = e ∧ op a a' = e
  /-- The operation is commutative. -/
  comm : ∀ a b : G, op b a = op a b
