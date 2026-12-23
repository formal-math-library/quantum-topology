/-
Schedler's Lie bialgebra of cyclic words for the star-shaped quiver.
-/
import Canon.GoldmanTuraev.CyclicSeries

/-!
# Operations of degree `-1` on series of cyclic words

An operation of degree `-1` on cyclic words extends coefficientwise to series: a cyclic word of
length `d` only gets contributions from finitely many words.  The two operations of genus zero
are the necklace bracket and the cobracket `δ^alg`.

## Main definitions

* `GoldmanTuraev.necklaceBracket`: the genus zero necklace bracket.
* `GoldmanTuraev.divCobracket`: the cobracket `δ^alg`.
-/

noncomputable section

namespace GoldmanTuraev

open KV

variable {K : Type*} [Field K] {n : ℕ}

/-- The extension to series of a bracket of degree `-1` given on the basis of cyclic words by the
coefficients `β u v c`. -/
def extendBracket (β : Cycle (Fin n) → Cycle (Fin n) → Cycle (Fin n) → K)
    (a b : CyclicSeries K (Fin n)) : CyclicSeries K (Fin n) := fun c =>
  ∑ p ∈ Finset.range (c.length + 2), ∑ u ∈ cyclicWords n p,
    ∑ v ∈ cyclicWords n (c.length + 1 - p), a u * b v * β u v c

/-- The extension to series of a cobracket of degree `-1` given on the basis of cyclic words by
the coefficients `β u (c, d)`. -/
def extendCobracket (β : Cycle (Fin n) → Cycle (Fin n) × Cycle (Fin n) → K)
    (a : CyclicSeries K (Fin n)) : Cycle (Fin n) × Cycle (Fin n) → K := fun cd =>
  ∑ u ∈ cyclicWords n (cd.1.length + cd.2.length + 1), a u * β u cd

/-- The bracket of two words: for every letter `x` of `z` and every equal letter of `w`, with
`z = x A` and `w = x B` after rotating, the cyclic word `A x B` minus the cyclic word `x A B`. -/
def wordBracket (z w : List (Fin n)) (c : Cycle (Fin n)) : K :=
  ((List.range z.length).map fun j =>
    ((List.range w.length).map fun k =>
      match z.rotate j, w.rotate k with
      | x :: A, y :: B =>
        if x = y then
          (if (↑(A ++ x :: B) : Cycle (Fin n)) = c then 1 else 0) -
            (if (↑(x :: (A ++ B)) : Cycle (Fin n)) = c then (1 : K) else 0)
        else 0
      | _, _ => 0).sum).sum

/-- The cobracket of a word: for every ordered pair of places with the same letter `x`, with
`z = x P x Q` after rotating, the term `|xP| ⊗ |Q| - |Q| ⊗ |xP|`. -/
def wordCobracket (z : List (Fin n)) (cd : Cycle (Fin n) × Cycle (Fin n)) : K :=
  ((List.range z.length).map fun j =>
    match z.rotate j with
    | x :: A =>
      ((List.range A.length).map fun k =>
        if A[k]? = some x then
          (if ((↑(x :: A.take k) : Cycle (Fin n)), (↑(A.drop (k + 1)) : Cycle (Fin n))) = cd
            then 1 else 0) -
          (if ((↑(A.drop (k + 1)) : Cycle (Fin n)), (↑(x :: A.take k) : Cycle (Fin n))) = cd
            then (1 : K) else 0)
        else 0).sum
    | _ => 0).sum

/-- The **necklace bracket** of genus zero on series of cyclic words: on words it is the sum, over
the pairs of equal letters `x`, with `z = x A` and `w = x B` after rotating, of
`|A x B| - |x A B|`: the bracket `{z, w}_KKS` induced by the double bracket of Kirillov, Kostant
and Souriau.  It has degree `-1`.

See more: akkn-goldman-turaev-lie p.18
Convention: the source's sign; its bracket of loops being minus Goldman's, the leading term of Goldman's bracket is the negative of this one. -/
def necklaceBracket : CyclicSeries K (Fin n) → CyclicSeries K (Fin n) → CyclicSeries K (Fin n) :=
  extendBracket fun u v c => wordBracket (cycleWord u) (cycleWord v) c

/-- The **divergence cobracket** `δ^alg` of genus zero on series of cyclic words: on a word it is
the sum, over the ordered pairs of places with the same letter `x`, with `z = x P x Q` after
rotating, of `|x P| ∧ |Q|`, where `a ∧ b = a ⊗ b - b ⊗ a`.  It has degree `-1`.

See more: akkn-goldman-turaev-lie p.18
See more: akkn-goldman-turaev-lie p.19
Convention: `δ^alg = -tdiv_KKS`, written on words by the source's formula with the two orders of a pair of places put together; an element of the completed square of the space is the family of its coefficients on pairs of cyclic words. -/
def divCobracket : CyclicSeries K (Fin n) → Cycle (Fin n) × Cycle (Fin n) → K :=
  extendCobracket fun u cd => wordCobracket (cycleWord u) cd

end GoldmanTuraev

end
