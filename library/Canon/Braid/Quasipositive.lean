import Canon.Braid.Basic
import Mathlib.Algebra.BigOperators.Group.List.Defs

/-!
# Quasipositive braids

Rudolph's class of quasipositive braids: the products of arbitrary conjugates of Artin generators.
It contains the positive braids and is, in general, strictly larger.

## Main definitions

* `Braid.IsQuasipositive β`: the braid `β` is quasipositive.
-/

namespace Braid

variable {n : ℕ}

/-- The braid `β` on `n` strands is *quasipositive* if it is a product
`w₁ σ_{i₁} w₁⁻¹ * ⋯ * w_k σ_{i_k} w_k⁻¹` of `k ≥ 0` factors, each of which is a conjugate of an
Artin generator by some braid.  The list `l` holds the pairs `(w_j, i_j)` in their order.  For
`k = 0` the product is the identity braid.

See more: rudolph-algebraic-functions-closed p.5
Convention: generators are numbered from 0 and enter with exponent `+1`; the empty product is allowed, so the identity is quasipositive; `n` is any number, the source's case being `n ≥ 2`, and for `n ≤ 1` the only braid is the identity. -/
def IsQuasipositive (β : BraidGroup n) : Prop :=
  ∃ l : List (BraidGroup n × Fin (n - 1)),
    β = (l.map fun p => p.1 * BraidGroup.σ p.2 * p.1⁻¹).prod

end Braid
