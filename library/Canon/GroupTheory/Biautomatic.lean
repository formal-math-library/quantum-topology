import Mathlib.Computability.DFA
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Biautomatic groups

A biautomatic structure on a group consists of a finite family of generators, closed under
taking inverses, and a regular language of words in these generators that contains a word for
every element of the group, such that two words of the language stay uniformly close to each
other, letter by letter, whenever the elements that they represent differ by one generator
multiplied on the right or on the left. A group is biautomatic when it has such a structure.
The notion is due to Epstein, Cannon, Holt, Levy, Paterson and Thurston; braid groups are the
motivating example.

## Main definitions

* `Group.WordDistLE π k x y`: the elements `x` and `y` are at distance at most `k` in the word
  metric of the generators `π`.
* `Group.IsBiautomaticStructure π L`: the language `L` is a biautomatic structure on the group
  for the family of generators `π`.
* `Group.IsBiautomatic G`: the group `G` has a biautomatic structure.

A word is a list of indices `w : List (Fin m)`; it represents the product `(w.map π).prod` of
the corresponding generators, and its prefix of length `t` is `w.take t`, which is `w` itself
as soon as `t` is at least the length of `w`.
-/

namespace Group

variable {G : Type*} [Group G]

/-- The elements `x` and `y` of the group are at distance at most `k` for the generators
`π 0, …, π (m - 1)`: `y` is the product of `x` and at most `k` generators. -/
def WordDistLE {m : ℕ} (π : Fin m → G) (k : ℕ) (x y : G) : Prop :=
  ∃ r : List (Fin m), r.length ≤ k ∧ x * (r.map π).prod = y

/-- The language `L` of words in the generators `π 0, …, π (m - 1)` is a biautomatic structure
on the group `G`: the family `π` is closed under taking inverses; `L` is a regular language;
every element of `G` is represented by a word of `L`; and there is a constant `k` with the
two-sided fellow traveller property. Namely, let `w` and `v` be words of `L` representing `x`
and `y`, and let `g` be `1` or a generator. If `x * g = y`, then for every `t` the elements
represented by the prefixes of length `t` of `w` and of `v` are at distance at most `k`; if
`g * x = y`, then for every `t` the product of `g` with the element represented by the prefix
of length `t` of `w` and the element represented by the prefix of length `t` of `v` are at
distance at most `k`.

This agrees with the definition through automata, by `Group.isBiautomaticStructure_iff_isRegular`:
`L` is an automatic structure, and automata with two tapes also recognise the pairs of its words
whose values differ by a generator on the left. When every element has finitely many words in `L`,
this says that `L` and the language of the inverse words are automatic structures, by
`Group.isBiautomaticStructure_iff_isAutomaticStructure`. -/
def IsBiautomaticStructure {m : ℕ} (π : Fin m → G) (L : Language (Fin m)) : Prop :=
  (∀ a : Fin m, ∃ b : Fin m, π b = (π a)⁻¹) ∧ L.IsRegular ∧
    (∀ x : G, ∃ w ∈ L, (w.map π).prod = x) ∧
    ∃ k : ℕ, ∀ w ∈ L, ∀ v ∈ L, ∀ g ∈ insert (1 : G) (Set.range π),
      ((w.map π).prod * g = (v.map π).prod → ∀ t : ℕ,
        WordDistLE π k ((w.take t).map π).prod ((v.take t).map π).prod) ∧
      (g * (w.map π).prod = (v.map π).prod → ∀ t : ℕ,
        WordDistLE π k (g * ((w.take t).map π).prod) ((v.take t).map π).prod)

variable (G) in
/-- The group `G` is biautomatic: it has a biautomatic structure, that is, a finite family of
generators closed under taking inverses together with a regular language of words in them that
represents every element and has the two-sided fellow traveller property.

Equivalently, by `Group.isBiautomatic_iff_hasFellowTravellers`, there are a finite generating set
`S`, a regular language of words in `S` and the inverses that represents every element, and a `c >
0` such that the beginnings of two words of the language are at distance at most `c` times the
distance of the words, and the same holds for the inverse words. By
`Group.isBiautomatic_iff_isAutomaticStructure` it is also equivalent that the language and its
inverse words are automatic structures.

Original citation: Epstein, Cannon, Holt, Levy, Paterson, Thurston, Word Processing in Groups.
See more: Osajda, Przytycki, Coxeter groups are biautomatic, arXiv:2206.07804, §2.
Convention: the generators are a family indexed by `Fin m`, and the biautomatic structure is given in its geometric form, by the fellow traveller property on both sides. This is equivalent to the description by automata (`Group.isBiautomaticStructure_iff_isRegular`). -/
def IsBiautomatic : Prop :=
  ∃ (m : ℕ) (π : Fin m → G) (L : Language (Fin m)), IsBiautomaticStructure π L

end Group
