import Canon.Garside.Basic

/-!
# Cycling and decycling

In a group with a set `S` of generators of a positive monoid and a distinguished element `Δ`,
an element `W` with left-canonical form `Δ ^ u * (A₁ * ⋯ * Aₖ)` has two distinguished
conjugates. Its cycling is obtained by moving the first factor `A₁`, conjugated by `Δ ^ u`, to
the end; its decycling is obtained by moving the last factor `Aₖ` to the front. ElRifai and
Morton showed that repeated cycling raises the infimum of a braid, and repeated decycling
lowers its supremum, as long as these are not yet extremal on the conjugacy class.

## Main definitions

* `Garside.IsCycling S Δ W W'`: the element `W'` is the cycling of `W`.
* `Garside.IsDecycling S Δ W W'`: the element `W'` is the decycling of `W`.

Both are relations between `W` and `W'`: in a group where the left-canonical form exists and is
unique, such as the braid group with the Artin generators and the half twist or with the band
generators and the element `δ`, each of them is the graph of a function.
-/

namespace Garside

variable {G : Type*} [Group G]

/-- The element `W'` is the cycling of `W`: for a left-canonical form
`W = Δ ^ u * (A₁ * A₂ * ⋯ * Aₖ)` with `k ≥ 1`, it is the conjugate `T⁻¹ * W * T` of `W` by
`T = Δ ^ u * A₁ * (Δ ^ u)⁻¹`, that is, `W' = Δ ^ u * (A₂ * ⋯ * Aₖ) * T`: the first factor,
conjugated by `Δ ^ u`, is moved to the end.

See more: birman-brendle-braids-survey p.65
Convention: the source's formula is read as conjugation by τ^{-i}(l₁) = Δ^i l₁ Δ^{-i}, where τ(x) = Δ⁻¹ x Δ; an element whose left-canonical form has no factor, a power of Δ, is its own cycling. -/
def IsCycling (S : Set G) (Δ : G) (W W' : G) : Prop :=
  (∃ u : ℤ, IsLeftCanonicalForm S Δ W u [] ∧ W' = W) ∨
    ∃ (u : ℤ) (A : G) (l : List G), IsLeftCanonicalForm S Δ W u (A :: l) ∧
      W' = (Δ ^ u * A * (Δ ^ u)⁻¹)⁻¹ * W * (Δ ^ u * A * (Δ ^ u)⁻¹)

/-- The element `W'` is the decycling of `W`: for a left-canonical form
`W = Δ ^ u * (A₁ * ⋯ * Aₖ₋₁ * Aₖ)` with `k ≥ 1`, it is the conjugate `Aₖ * W * Aₖ⁻¹` of `W` by
its last factor: the last factor is moved to the front.

See more: birman-brendle-braids-survey p.65
Convention: an element whose left-canonical form has no factor, a power of Δ, is its own decycling. -/
def IsDecycling (S : Set G) (Δ : G) (W W' : G) : Prop :=
  (∃ u : ℤ, IsLeftCanonicalForm S Δ W u [] ∧ W' = W) ∨
    ∃ (u : ℤ) (l : List G) (A : G), IsLeftCanonicalForm S Δ W u (l ++ [A]) ∧
      W' = A * W * A⁻¹

end Garside
