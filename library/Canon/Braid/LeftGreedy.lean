import Canon.Braid.Positive
import Canon.Garside.Basic

/-!
# The left-greedy normal form of a braid

Garside writes a braid `W` on `n ≥ 2` strands as `W = Δ ^ r * P` with `P` a positive braid and
the exponent `r` as large as it can be. Thurston, and ElRifai and Morton, then cut `P` into
permutation braids, taking at each step a longest permutation braid that can stand first. The
outcome `W = Δ ^ r * (P₁ * ⋯ * Pₛ)` is the left-greedy normal form of `W`; it exists and is
unique, and it solves the word problem of the braid group.

## Main definitions

* `Braid.IsLeftGreedyNormalForm W r l`: the exponent `r` and the list `l = [P₁, …, Pₛ]` of
  permutation braids are the left-greedy normal form of the braid `W`.

On at least two strands this is the left-canonical form `Garside.IsLeftCanonicalForm` for the
Artin generators and `Δ`, in which neighbouring factors are compared instead of whole tails.
-/

namespace Braid

/-- The integer `r` and the list `l = [P₁, …, Pₛ]` of braids are the left-greedy normal form
of the braid `W` on `n` strands, also named after Garside and Thurston. This asks for five
things. The braid is `W = Δ ^ r * (P₁ * ⋯ * Pₛ)`, with `Δ` the Garside element. The exponent `r`
is the greatest one: whenever `(Δ ^ j)⁻¹ * W` is a positive braid, `j ≤ r`. Every `Pᵢ` is a
permutation braid, that is, a positive braid that divides `Δ` on the left with a positive
quotient. No list of permutation braids with the same product as `l` has fewer entries than
`l`. Every entry `Pᵢ` but the last is a longest first factor of its tail: if
`Q :: l'` is a list of permutation braids whose product is `Pᵢ * Pᵢ₊₁ * ⋯ * Pₛ`, then the word
length of `Q` in the Artin generators is at most that of `Pᵢ`.

See more: birman-brendle-braids-survey p.64
Convention: the generators are numbered from 0, and `Δ` is `Braid.garside n`, the product of the descending runs, which is the same braid as the product of the ascending runs; for `n ≤ 1` the braid group is trivial, no exponent is the greatest, and no pair `(r, l)` is a normal form. -/
def IsLeftGreedyNormalForm {n : ℕ} (W : BraidGroup n) (r : ℤ) (l : List (BraidGroup n)) : Prop :=
  W = garside n ^ r * l.prod ∧
    (∀ j : ℤ, (garside n ^ j)⁻¹ * W ∈ positiveSubmonoid n → j ≤ r) ∧
    (∀ A ∈ l, A ∈ Garside.simples (Set.range BraidGroup.σ) (garside n)) ∧
    (∀ l' : List (BraidGroup n),
      (∀ A ∈ l', A ∈ Garside.simples (Set.range BraidGroup.σ) (garside n)) →
        l'.prod = l.prod → l.length ≤ l'.length) ∧
    ∀ (l₁ l₂ : List (BraidGroup n)) (A Q : BraidGroup n) (l' : List (BraidGroup n)),
      l = l₁ ++ A :: l₂ → l₂ ≠ [] →
        (∀ B ∈ Q :: l', B ∈ Garside.simples (Set.range BraidGroup.σ) (garside n)) →
          (Q :: l').prod = (A :: l₂).prod →
            Garside.positiveLength (Set.range BraidGroup.σ) Q ≤
              Garside.positiveLength (Set.range BraidGroup.σ) A

end Braid
