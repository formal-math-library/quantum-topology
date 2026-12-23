import Canon.Braid.BandWord
import Canon.Garside.Cycling
import Mathlib.Computability.Halting
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Function.Iterate

/-!
# The conjugacy problem of the braid groups through super summit sets

For the band generators and the element `δ_n`, cycling and decycling are computable on words,
repeated cycling followed by repeated decycling leads from any braid into its super summit set,
the super summit set is finite and is swept out from any of its elements by conjugation with
canonical factors, and two braids are conjugate exactly when the super summit set of one holds
the summit representative of the other. Together this is an algorithm that decides, from two
words in the band generators and their inverses, whether their braids are conjugate.
-/

namespace Braid

/-- **Decidability of the conjugacy problem through super summit sets** (Birman, Ko and Lee,
Theorems 5.1 and 5.2 with the algorithm that follows them). Let `n ≥ 2`; canonical factors,
infimum, supremum and super summit sets are taken for the band generators and the element
`δ_n`. A word in the band generators and their inverses is a list of letters `((t, s), e)`,
read as the band generator of the strands `t` and `s` when `e` is `true` and as its inverse
when `e` is `false`; it represents the braid `bandMk n (FreeGroup.mk w)`.

Every braid has exactly one cycling and one decycling, given by two maps `c` and `d`, and:

* the steps are computable on words: there are computable maps on words that represent `c`
  and `d`, computable maps that return the infimum and the supremum of the braid of a word, the
  equality of the braids of two words is decidable, and there are finitely many canonical
  factors;
* for every braid, some braid repeats under iterated cycling, and under iterated decycling;
* let `W'` be obtained from `W` by cycling up to a repeat and then decycling up to a repeat,
  and `V'` from `V` in the same way. Then `W'` and `V'` lie in the super summit sets of `W` and
  of `V`; if the infima or the suprema of `W'` and `V'` differ, then `W` and `V` are not
  conjugate; the super summit set of `V` is finite, and it is the least set that contains `V'`
  and contains with `X` every conjugate `A⁻¹ * X * A` by a canonical factor `A` that has the
  infimum and the supremum of `V'`; and `X⁻¹ * W * X = V` for some braid `X` exactly when `W'`
  lies in the super summit set of `V`;
* whether the braids of two words are conjugate is decidable by a computable function.

Catalogue: qt-thm-conjugacy-problem-in-the-braid-group-decidable-via-summit-sets
First proved or stated (we believe): Elrifai, Morton (1994), Algorithms for positive braids; Birman, Ko, Lee (1998), A new approach to the word and conjugacy problems in the braid groups (band-generator version). -/
theorem conjugacy_problem_decidable (n : ℕ) (hn : 2 ≤ n) :
    ∃ c d : BraidGroup n → BraidGroup n,
      (∀ W W' : BraidGroup n,
        Garside.IsCycling (bandGenerators n) (dualGarside n) W W' ↔ W' = c W) ∧
      (∀ W W' : BraidGroup n,
        Garside.IsDecycling (bandGenerators n) (dualGarside n) W W' ↔ W' = d W) ∧
      (∃ cw dw : List ((Fin n × Fin n) × Bool) → List ((Fin n × Fin n) × Bool),
        Computable cw ∧ Computable dw ∧
          ∀ w : List ((Fin n × Fin n) × Bool),
            bandMk n (FreeGroup.mk (cw w)) = c (bandMk n (FreeGroup.mk w)) ∧
              bandMk n (FreeGroup.mk (dw w)) = d (bandMk n (FreeGroup.mk w))) ∧
      (∃ infw supw : List ((Fin n × Fin n) × Bool) → ℤ,
        Computable infw ∧ Computable supw ∧
          ∀ w : List ((Fin n × Fin n) × Bool),
            infw w =
                Garside.inf (bandGenerators n) (dualGarside n) (bandMk n (FreeGroup.mk w)) ∧
              supw w =
                Garside.sup (bandGenerators n) (dualGarside n) (bandMk n (FreeGroup.mk w))) ∧
      ComputablePred (fun p : List ((Fin n × Fin n) × Bool) × List ((Fin n × Fin n) × Bool) =>
        bandMk n (FreeGroup.mk p.1) = bandMk n (FreeGroup.mk p.2)) ∧
      (Garside.simples (bandGenerators n) (dualGarside n)).Finite ∧
      (∀ W : BraidGroup n,
        (∃ i j : ℕ, i < j ∧ c^[i] W = c^[j] W) ∧ ∃ k l : ℕ, k < l ∧ d^[k] W = d^[l] W) ∧
      (∀ (W V W' V' : BraidGroup n) (i j k l i' j' k' l' : ℕ),
        i < j → c^[i] W = c^[j] W → k < l → d^[k] (c^[j] W) = d^[l] (c^[j] W) →
        W' = d^[l] (c^[j] W) →
        i' < j' → c^[i'] V = c^[j'] V → k' < l' → d^[k'] (c^[j'] V) = d^[l'] (c^[j'] V) →
        V' = d^[l'] (c^[j'] V) →
          W' ∈ Garside.superSummitSet (bandGenerators n) (dualGarside n) W ∧
          V' ∈ Garside.superSummitSet (bandGenerators n) (dualGarside n) V ∧
          ((Garside.inf (bandGenerators n) (dualGarside n) W' ≠
                Garside.inf (bandGenerators n) (dualGarside n) V' ∨
              Garside.sup (bandGenerators n) (dualGarside n) W' ≠
                Garside.sup (bandGenerators n) (dualGarside n) V') →
            ¬∃ X : BraidGroup n, X⁻¹ * W * X = V) ∧
          (Garside.superSummitSet (bandGenerators n) (dualGarside n) V).Finite ∧
          Garside.superSummitSet (bandGenerators n) (dualGarside n) V =
            ⋂₀ {T : Set (BraidGroup n) | V' ∈ T ∧
              ∀ X ∈ T, ∀ A ∈ Garside.simples (bandGenerators n) (dualGarside n),
                Garside.inf (bandGenerators n) (dualGarside n) (A⁻¹ * X * A) =
                    Garside.inf (bandGenerators n) (dualGarside n) V' →
                  Garside.sup (bandGenerators n) (dualGarside n) (A⁻¹ * X * A) =
                      Garside.sup (bandGenerators n) (dualGarside n) V' →
                    A⁻¹ * X * A ∈ T} ∧
          ((∃ X : BraidGroup n, X⁻¹ * W * X = V) ↔
            W' ∈ Garside.superSummitSet (bandGenerators n) (dualGarside n) V)) ∧
      ComputablePred (fun p : List ((Fin n × Fin n) × Bool) × List ((Fin n × Fin n) × Bool) =>
        ∃ X : BraidGroup n,
          X⁻¹ * bandMk n (FreeGroup.mk p.1) * X = bandMk n (FreeGroup.mk p.2)) := sorry

end Braid
