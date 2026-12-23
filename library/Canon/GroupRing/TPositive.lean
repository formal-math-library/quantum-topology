import Mathlib.GroupTheory.OrderOfElement

/-!
# Positive and negative elements with respect to an element of a commutative group

Let `H` be a commutative group and `t ∈ H`, typically an element whose image generates the
infinite cyclic group `H / Tors H`.  Following Turaev, an element `g ∈ H` is `t`-positive if
`g ∈ t ^ K * Tors H` with `K > 0` and `t`-negative if `g ∈ t ^ K * Tors H` with `K < 0`; here
`Tors H` is the subgroup of the elements of finite order.

## Main definitions

* `GroupRing.IsTPositive t g`, `GroupRing.IsTNegative t g`.
* `GroupRing.IsTLE t a b`: the relation `a = b` or `b / a` is `t`-positive, which is a partial
  order on `H` compatible with the multiplication when `t` has infinite order.
-/

namespace GroupRing

variable {H : Type*} [CommGroup H]

/-- The element `g` is *`t`-positive*: it lies in `t ^ K * Tors H` for some integer `K > 0`,
that is, `g / t ^ K` has finite order.

See more: turaev-surgery-formula-torsions-sw p.40 -/
def IsTPositive (t g : H) : Prop :=
  ∃ K : ℤ, 0 < K ∧ IsOfFinOrder (g / t ^ K)

/-- The element `g` is *`t`-negative*: it lies in `t ^ K * Tors H` for some integer `K < 0`,
that is, `g / t ^ K` has finite order.

See more: turaev-surgery-formula-torsions-sw p.40 -/
def IsTNegative (t g : H) : Prop :=
  ∃ K : ℤ, K < 0 ∧ IsOfFinOrder (g / t ^ K)

/-- The relation on `H` defined by an element `t`: `a` is below `b` if `a = b`, or if `t` has
infinite order and `b / a` is `t`-positive.  If `t` has finite order this is equality. -/
def IsTLE (t a b : H) : Prop :=
  a = b ∨ (¬ IsOfFinOrder t ∧ IsTPositive t (b / a))

end GroupRing
