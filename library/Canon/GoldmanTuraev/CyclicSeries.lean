/-
Series of cyclic words.
-/
import Canon.KashiwaraVergne.FreeLie
import Mathlib.Data.List.Cycle
import Mathlib.LinearAlgebra.Pi

/-!
# Series of cyclic words

For the completed free associative algebra `A` on finitely many letters, `|A|` is the quotient of
`A` by the closed span of the commutators.  The classes of words are the cyclic words, so `|A|` is
the space of series `∑ aᵤ u` over cyclic words `u`, the empty one included.  Unlike `KV.tr`, the
constants survive.

## Main definitions

* `KV.CyclicSeries K X`: the space `|A|`, as coefficient functions on cyclic words.
* `KV.Ass.cyclicClass`: the projection `a ↦ |a|`.
* `KV.cyclicWords n d`: the cyclic words of length `d` in `n` letters.
-/

noncomputable section

namespace KV

/-- The space `|A|` of series of cyclic words in the letters `X`, the empty word included: the
coefficient of every cyclic word.  For finitely many letters it is the quotient of the algebra
`A = KV.Ass K X` by the closed span of its commutators: see `KV.Ass.exists_equiv_cyclicSeries`.

See more: akkn-goldman-turaev-lie p.8
Convention: a series is its family of coefficients in the basis of classes of words, so the space is the product of its parts of fixed length. -/
abbrev CyclicSeries (K : Type*) [Field K] (X : Type*) : Type _ := Cycle X → K

/-- The class `|a|` of a series: the coefficient of a cyclic word is the sum of those of the
different words in it.  For finitely many letters it is the projection of `A` onto its quotient by
the closed span of the commutators: see `KV.Ass.exists_equiv_cyclicSeries`.

See more: akkn-goldman-turaev-lie p.8 -/
def Ass.cyclicClass {K : Type*} [Field K] {X : Type*} [DecidableEq X] :
    Ass K X →ₗ[K] CyclicSeries K X :=
  LinearMap.pi fun c => ∑ w ∈ c.lists.toFinset, Ass.coeff w

/-- The cyclic words of length `d` in `n` letters. -/
def cyclicWords (n d : ℕ) : Finset (Cycle (Fin n)) :=
  (Finset.univ : Finset (Fin d → Fin n)).image fun f => ↑(List.ofFn f)

/-- A word in a cyclic word. -/
def cycleWord {X : Type*} (c : Cycle X) : List X :=
  Quotient.out c

end KV

end
