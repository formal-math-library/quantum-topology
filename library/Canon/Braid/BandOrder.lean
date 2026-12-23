import Canon.Braid.Band
import Mathlib.Data.Int.ConditionallyCompleteOrder

/-!
# The order of Birman, Ko and Lee: infimum, supremum and intervals

Birman, Ko and Lee compare two braids on `n` strands through the products of band generators:
`V ≤ W` when `W = P₁ * V * P₂` for two such products `P₁` and `P₂`. Every braid `W` lies between
two powers of the element `δ`, and the best bounds, the greatest `u` with `δ ^ u ≤ W` and the
least `v` with `W ≤ δ ^ v`, are its infimum and its supremum. The braids between `δ ^ u` and
`δ ^ v` form the interval `[u, v]`; the interval `[0, 1]` is the set of canonical factors.

## Main definitions

* `Braid.BandLE V W`: the order of Birman, Ko and Lee.
* `Submonoid.garsideInf W`, `Submonoid.garsideSup W`: the infimum and the supremum of the
  braid `W`.
* `Submonoid.garsideInterval n u v`: the interval `[u, v]` of the braid group on `n` strands.

Since conjugation by `δ` preserves the products of band generators, the infimum and the
supremum are those of `Canon.Garside.Basic` for the band generators and `δ`, where only a
factor on the right is allowed.
-/

namespace Braid

variable {n : ℕ}

/-- The order of Birman, Ko and Lee on the braid group on `n` strands: `V ≤ W` when
`W = P₁ * V * P₂` for some products `P₁` and `P₂` of band generators. -/
def BandLE (V W : BraidGroup n) : Prop :=
  ∃ P₁ ∈ bandSubmonoid n, ∃ P₂ ∈ bandSubmonoid n, W = P₁ * V * P₂

end Braid

namespace Submonoid

open Braid

variable {n : ℕ}

/-- The infimum of the braid `W` on `n` strands, for the band generators and the element `δ`:
the greatest integer `u` with `δ ^ u ≤ W`, where `V ≤ W` means that `W = P₁ * V * P₂` for some
products `P₁` and `P₂` of band generators.

See more: standard textbooks
Convention: strands are numbered from 0; the maximum is taken as the supremum of a set of integers, which is attained when `n ≥ 2`; for `n ≤ 1` the braid group is trivial, every integer `u` has `δ ^ u ≤ W`, and the value is 0. -/
noncomputable def garsideInf (W : Braid.BraidGroup n) : ℤ :=
  sSup {u : ℤ | BandLE (dualGarside n ^ u) W}

/-- The supremum of the braid `W` on `n` strands, for the band generators and the element `δ`:
the least integer `v` with `W ≤ δ ^ v`, where `V ≤ W` means that `W = P₁ * V * P₂` for some
products `P₁` and `P₂` of band generators.

See more: standard textbooks
Convention: strands are numbered from 0; the minimum is taken as the infimum of a set of integers, which is attained when `n ≥ 2`; for `n ≤ 1` the braid group is trivial, every integer `v` has `W ≤ δ ^ v`, and the value is 0. -/
noncomputable def garsideSup (W : Braid.BraidGroup n) : ℤ :=
  sInf {v : ℤ | BandLE W (dualGarside n ^ v)}

/-- The interval `[u, v]` of the braid group on `n` strands, for integers `u` and `v`: the set
of all braids `W` with `δ ^ u ≤ W ≤ δ ^ v`, where `V ≤ W` means that `W = P₁ * V * P₂` for some
products `P₁` and `P₂` of band generators.

See more: standard textbooks
Convention: strands are numbered from 0; for `n ≤ 1` the braid group is trivial and every interval is the whole group. -/
def garsideInterval (n : ℕ) (u v : ℤ) : Set (Braid.BraidGroup n) :=
  {W | BandLE (dualGarside n ^ u) W ∧ BandLE W (dualGarside n ^ v)}

end Submonoid
