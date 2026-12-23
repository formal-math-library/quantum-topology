import Canon.FusionRules.Cabling
import Canon.FusionRules.TrivialLabel
import Mathlib.Logic.Relation

/-!
# Reduced tangle functors

A reduced tangle functor over a field `k` for a set of labels `L` consists of a Hom system `W`
over `k` for `L` and of linear maps `[t]^x : W^x_{l₁} → W^x_{l₂}`, one for every label `x` and
every ribbon tangle `t` with labelled ribbons, where `l₁` and `l₂` are the rows of labels of
the ends of `t` below and above, such that `t ↦ [t] = ⊕_x [t]^x` is a functor on the category of
ribbon tangles, a tangle `t₁ ⊗ t₂` of two tangles side by side has the value
`⊕_{y,z} id ⊗ [t₁]^y ⊗ [t₂]^z`, and the cabling axiom and the trivial label axiom hold.
These functors are not declared; this file has the isotopies of ribbon tangles.

A ribbon tangle is given by a word of elementary tangles, and two words give isotopic ribbon
tangles when they are related by Turaev's moves for tangles with the blackboard framing.

## Main definitions

* `FusionRules.ReducedTangleFunctor.Isotopic`: two words of elementary tangles between the same
  rows of labels are related by a finite sequence of Turaev moves.
* `FusionRules.ReducedTangleFunctor.tensor`: two words side by side.
-/

open scoped DirectSum TensorProduct

namespace FusionRules

universe u v w

namespace ReducedTangleFunctor

section Moves

variable {M : Type u}

/-- A strand labelled `a` with a curl on its right: a cup on the right of the strand, the
strand crossing the left leg of the cup, over it if `over` holds and under it if not, and a cap
that closes the crossed strand with the right leg of the cup. With the blackboard framing the
ribbon of the strand has one full twist, of sign `+1` if `over` holds and `-1` if not. -/
def kink (dual : M → M) (over : Bool) (a : M) : List (List M × TangleLetter M × List M) :=
  [([a], .cup a, []), ([], if over then .crossing a a else .crossingInv a a, [dual a]),
    ([a], .cap a, [])]

/-- A strand labelled `a` with a curl on its left: a cup on the left of the strand, the strand
crossing the right leg of the cup, over it if `over` holds and under it if not, and a cap that
closes the left leg with the crossed strand. With the blackboard framing the ribbon of the strand
has one full twist, of the same sign as in `kink dual over a`. -/
def kinkLeft (dual : M → M) (over : Bool) (a : M) : List (List M × TangleLetter M × List M) :=
  [([], .cup (dual a), [a]), ([dual a], if over then .crossing a a else .crossingInv a a, []),
    ([], .cap (dual a), [a])]

/-- The Turaev moves for tangles with the blackboard framing whose strands are labelled `a`,
`b` and `c`, each a pair of lists of simple tangles that give isotopic ribbon tangles:

* the framed first move: a curl of sign `+1` and a curl of sign `-1` on one strand, in either
  order, are a strand, and a curl on the left of a strand is the curl of the same sign on its
  right;
* the second move: a crossing `X₊` followed by the crossing `X₋` that undoes it, or `X₋`
  followed by `X₊`, is two strands;
* the third move: `(X₊ ⊗ id) (id ⊗ X₊) (X₊ ⊗ id)` is `(id ⊗ X₊) (X₊ ⊗ id) (id ⊗ X₊)`;
* the zigzags: a cup on the right of a strand followed by a cap on the left, or a cup on the
  left followed by a cap on the right, is a strand;
* the slides: a crossing `X₊` on the left followed by a cap on the right is a crossing `X₋` on
  the right followed by a cap on the left, and the same with `X₊` and `X₋` exchanged; likewise
  a cup on the left followed by a crossing on the right is a cup on the right followed by a
  crossing of the other kind on the left. -/
def moves (dual : M → M) (a b c : M) :
    List (List (List M × TangleLetter M × List M) × List (List M × TangleLetter M × List M)) :=
  [(kink dual true a ++ kink dual false a, []),
    ([([], .crossing a b, []), ([], .crossingInv b a, [])], []),
    ([([], .crossingInv a b, []), ([], .crossing b a, [])], []),
    ([([], .crossing a b, [c]), ([b], .crossing a c, []), ([], .crossing b c, [a])],
      [([a], .crossing b c, []), ([], .crossing a c, [b]), ([c], .crossing a b, [])]),
    ([([a], .cup (dual a), []), ([], .cap a, [a])], []),
    ([([], .cup a, [a]), ([a], .cap (dual a), [])], []),
    ([([], .crossing a b, [dual a]), ([b], .cap a, [])],
      [([a], .crossingInv b (dual a), []), ([], .cap a, [b])]),
    ([([], .crossingInv a b, [dual a]), ([b], .cap a, [])],
      [([a], .crossing b (dual a), []), ([], .cap a, [b])]),
    ([([], .cup a, [b]), ([a], .crossing (dual a) b, [])],
      [([b], .cup a, []), ([], .crossingInv b a, [dual a])]),
    ([([], .cup a, [b]), ([a], .crossingInv (dual a) b, [])],
      [([b], .cup a, []), ([], .crossing b a, [dual a])]),
    (kink dual false a ++ kink dual true a, []),
    (kinkLeft dual true a, kink dual true a),
    (kinkLeft dual false a, kink dual false a)]

/-- One Turaev move between two lists of simple tangles: either a part of the first list is
one side of a move of `moves`, beside parallel strands `p` on its left and `s` on its right, and
the second list has the other side of the move in its place; or two successive simple tangles
of the first list whose elementary tangles `g` and `g'` lie on disjoint strands, `g` on the left
of `g'`, are exchanged in height in the second list. -/
def Step (dual : M → M) (w w' : List (List M × TangleLetter M × List M)) : Prop :=
  (∃ a b c, ∃ m ∈ moves dual a b c, ∃ pre post p s,
    w = pre ++ m.1.map (fun t => (p ++ t.1, t.2.1, t.2.2 ++ s)) ++ post ∧
      w' = pre ++ m.2.map (fun t => (p ++ t.1, t.2.1, t.2.2 ++ s)) ++ post) ∨
    ∃ pre post p m s g g',
      w = pre ++ [(p, g, m ++ g'.bottom dual ++ s), (p ++ g.top dual ++ m, g', s)] ++ post ∧
        w' = pre ++ [(p ++ g.bottom dual ++ m, g', s), (p, g, m ++ g'.top dual ++ s)] ++ post

/-- Two words of elementary tangles between the same rows of labels give isotopic ribbon
tangles: they are related by a finite sequence of Turaev moves, each applied in one direction
or the other. -/
def Isotopic (dual : M → M) {r r' : List M} (w w' : TangleWord dual r r') : Prop :=
  Relation.EqvGen (fun v v' : TangleWord dual r r' => Step dual v.1 v'.1) w w'

/-- The tangle `t₁ ⊗ t₂` of two words side by side, `w₁` on the left of `w₂`: the word `w₁`
beside the lower row of `w₂`, followed by the word `w₂` beside the upper row of `w₁`. -/
def tensor {dual : M → M} {r₁ r₁' r₂ r₂' : List M} (w₁ : TangleWord dual r₁ r₁')
    (w₂ : TangleWord dual r₂ r₂') : TangleWord dual (r₁ ++ r₂) (r₁' ++ r₂') :=
  (w₁.whisker [] r₂ (r' := r₁' ++ r₂) rfl rfl).comp (w₂.whisker r₁' [] (by simp) (by simp))

end Moves

end ReducedTangleFunctor

end FusionRules
