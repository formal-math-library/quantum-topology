/-
Braid relations of a Coxeter matrix.
-/
import Mathlib.GroupTheory.Coxeter.Basic

/-!
# Braid relations

A Coxeter group `W` is presented by a set `S` of generators subject to the relations
`(s * r) ^ m = 1`, one for each pair `s`, `r` of generators whose entry `m = m(s, r)` of the
Coxeter matrix is finite.  The relations with `s = r` say that the generators are involutions.
For `s ≠ r` and involutions `s`, `r`, the relation `(s * r) ^ m = 1` can be written with `m`
factors on each side,

`s * r * s * ⋯ = r * s * r * ⋯`,

and in this form it is called the braid relation for `s` and `r`.

## Main definitions

* `CoxeterMatrix.alternatingWordFrom i i' m`: the word `i, i', i, …` with `m` letters.
* `CoxeterMatrix.BraidRelationHolds M f i i'`: the braid relation for the pair `i`, `i'` of the
  Coxeter matrix `M` holds for the elements `f i` and `f i'` of a monoid.
-/

namespace CoxeterMatrix

variable {B : Type*}

/-- The word with `m` letters that alternates between `i` and `i'` and starts with `i`:
`i, i', i, …`. -/
def alternatingWordFrom (i i' : B) : ℕ → List B
  | 0 => []
  | m + 1 => i :: alternatingWordFrom i' i m

/-- The **braid relation** for the pair `i`, `i'` of the Coxeter matrix `M`, written for a
family `f : B → G` of elements of a monoid: the equation

`f i * f i' * f i * ⋯ = f i' * f i * f i' * ⋯`

between two alternating products of the two elements `f i` and `f i'`, each with `M i i'`
factors; the left-hand side starts with `f i`, the right-hand side with `f i'`.

For a Coxeter system with simple reflections `f = cs.simple`, this is the braid relation for
the generators `s = cs.simple i` and `r = cs.simple i'`.  When `f i` and `f i'` are involutions
it holds exactly when `(f i * f i') ^ M i i' = 1`.

See more: libedinsky-gentle-intro-soergel p.3
See more: libedinsky-gentle-intro-soergel p.3
Convention: The relation is written for any family f of elements of a monoid indexed like the Coxeter matrix; the source takes the generators of a Coxeter system, distinct, with m finite. Where m is infinite (entry 0) both sides are the empty product 1, and for i = i' both sides are f i. -/
def BraidRelationHolds (M : CoxeterMatrix B) {G : Type*} [Monoid G] (f : B → G) (i i' : B) :
    Prop :=
  ((alternatingWordFrom i i' (M i i')).map f).prod =
    ((alternatingWordFrom i' i (M i i')).map f).prod

/-- Whether the braid relation holds can be decided in a monoid with decidable equality. -/
instance BraidRelationHolds.instDecidable (M : CoxeterMatrix B) {G : Type*} [Monoid G]
    [DecidableEq G] (f : B → G) (i i' : B) : Decidable (M.BraidRelationHolds f i i') :=
  inferInstanceAs (Decidable (_ = _))

end CoxeterMatrix
