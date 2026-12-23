import Canon.Braid.LeftGreedy

/-!
# The super summit set of a braid, as a set of positive parts

Elrifai and Morton attach to a braid `W` the conjugates of `W` whose left-greedy normal form
`Δ ^ r * (P₁ * ⋯ * Pₛ)` has the greatest exponent `r` and the least number `s` of factors
found in the conjugacy class of `W`. Birman, Ko and Lee describe the resulting invariant of the
class as the set of the products `P₁ * ⋯ * Pₛ` of these conjugates, with the power of `Δ`
left out.

## Main definitions

* `Braid.superSummitParts W`: the set of these products.
* `BraidGroup.superSummitSetArtin W`: the super summit set, made of the conjugates themselves.

On at least two strands multiplication by the power of `Δ` is a bijection from this set onto
the set `Garside.superSummitSet` of the conjugates themselves, for the Artin generators and
`Δ`; this and the first values are in `Canon.Braid.SuperSummitParts.Sanity`.
-/

namespace Braid

/-- The super summit set of the braid `W` on `n` strands, as a set of positive braids: the
products `P₁ * ⋯ * Pₛ` of the factors of certain left-greedy normal forms. A braid `P` belongs
to the set when some conjugate `V` of `W` has a left-greedy normal form
`V = Δ ^ r * (P₁ * ⋯ * Pₛ)` with `P = P₁ * ⋯ * Pₛ`, in which the exponent `r` is the greatest
and the number `s` of factors is the least among the left-greedy normal forms of all conjugates
of `W`. The power of `Δ` is left out: the members are the positive parts of those conjugates,
not the conjugates themselves.

See more: birman-brendle-braids-survey p.65
See more: birman-brendle-braids-survey p.65
Convention: the normal form is `Braid.IsLeftGreedyNormalForm`, with the generators numbered from 0; for `n ≤ 1`, which the page leaves out, no braid has a normal form and the set is empty. -/
def superSummitParts {n : ℕ} (W : BraidGroup n) : Set (BraidGroup n) :=
  {P | ∃ (V : BraidGroup n) (r : ℤ) (l : List (BraidGroup n)),
      IsConj W V ∧ IsLeftGreedyNormalForm V r l ∧ P = l.prod ∧
        ∀ (V' : BraidGroup n) (r' : ℤ) (l' : List (BraidGroup n)),
          IsConj W V' → IsLeftGreedyNormalForm V' r' l' → r' ≤ r ∧ l.length ≤ l'.length}

end Braid

namespace BraidGroup

/-- The super summit set of Elrifai and Morton of the braid `W` on `n` strands, for the Artin
generators `σ i` and the fundamental braid `Δ`: the conjugates `X` of `W` for which, among all
conjugates, the infimum is greatest and the supremum is least. With `X = Δ ^ r * (P₁ * ⋯ * Pₛ)`
in left-greedy normal form the infimum is `r` and the supremum is `r + s`, so these are the
conjugates that reach the greatest `r` and the least `s` at once; their positive parts
`P₁ * ⋯ * Pₛ` make up `Braid.superSummitParts W`.

See more: birman-brendle-braids-survey p.65
See more: birman-brendle-braids-survey p.65
Convention: strands are numbered from 0; the infimum and supremum are those of `Garside.inf` and `Garside.sup`; a member is a braid, and the page's list of positive factors is recovered by taking off the power of `Δ`, a bijection for `n ≥ 2`; for `n ≤ 1`, which the page leaves out, the group is trivial and the set is `{1}`. -/
def superSummitSetArtin {n : ℕ} (W : Braid.BraidGroup n) : Set (Braid.BraidGroup n) :=
  {X | IsConj W X ∧
    (∀ Y, IsConj W Y →
      Garside.inf (Set.range Braid.BraidGroup.σ) (Braid.garside n) Y ≤
        Garside.inf (Set.range Braid.BraidGroup.σ) (Braid.garside n) X) ∧
    ∀ Y, IsConj W Y →
      Garside.sup (Set.range Braid.BraidGroup.σ) (Braid.garside n) X ≤
        Garside.sup (Set.range Braid.BraidGroup.σ) (Braid.garside n) Y}

end BraidGroup
