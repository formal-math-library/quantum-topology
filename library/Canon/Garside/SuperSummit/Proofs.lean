import Canon.Garside.SuperSummit.Statements
import Canon.Lemmas.Braid.Summit

/-!
# Proof that the super summit set is finite and not empty

The braid group on `n ≥ 2` strands with the Artin generators, the half twist and the exponent
sum satisfies the hypotheses `Garside.Summit.Hyp` (`Braid.summitHyp`), and the statement is
`Garside.Summit.Hyp.finite_isConj_le_inf` together with `Garside.Summit.Hyp.summit` for these
data.
-/

namespace Braid

/-- Only finitely many conjugates of a braid have a greater infimum, the infimum is bounded
above on every conjugacy class of braids, some conjugate has at once the greatest infimum and the
least canonical length, and the super summit set consists of these conjugates and is finite and
not empty.

Route: the exponent sum is a class invariant that takes the value `1` on the generators and a
positive value on `Δ_n`, which bounds the infimum above and the supremum below on a conjugacy
class (`Garside.Summit.Hyp.inf_le_max_len`, `Garside.Summit.Hyp.exists_max_inf`,
`Garside.Summit.Hyp.exists_min_sup`); this is the argument of the survey. The same invariant
gives the first claim as in the survey (`Garside.Summit.Hyp.finite_isConj_le_inf`): a conjugate
of infimum at least `r` is a power of `Δ_n` with exponent in a bounded range times a positive
braid of bounded exponent sum (`Garside.Summit.Hyp.finite_len_le`). Garside's facts on
`Δ_n` enter through `Braid.summitHyp`: conjugation by `Δ_n` permutes the generators
(`Braid.σ_mul_garside`), every generator is a left divisor of `Δ_n`
(`Braid.exists_garside_eq_σ_mul`), and two positive braids have a least common right multiple
(`Braid.garsideSystem_positive`, from the cancellation theorem `Complemented.main` and the
embedding `Braid.positiveEquiv`). They give that infimum and supremum are attained
(`Garside.Summit.Hyp.le_inf_iff`, `Garside.Summit.Hyp.sup_le_iff`) and that the canonical
length is the supremum minus the infimum (`Garside.Summit.Hyp.canonicalLength_eq`, from
`Garside.Summit.Hyp.exists_simple_le`, the rule for the head of a product). Finiteness holds
because the elements between two powers of `Δ_n` are products of a fixed power of `Δ_n` and
a positive braid of bounded exponent sum (`Garside.Summit.Hyp.finite_between`). Departure:
ElRifai and Morton reach a conjugate of greatest infimum and least supremum by repeated cycling
and decycling; here its existence is proved by a fixed point argument in the lattice of the
prefix order (`Garside.Summit.Hyp.exists_le_and_le`, `Garside.Summit.Hyp.exists_isConj_inf_sup`):
for the greatest infimum `I` and the least supremum `M` of the class, the maps
`c ↦ W * c * Δ ^ (-I)` and `c ↦ W * c * Δ ^ (-M)` are monotone and commute, and the greatest
`c` below a suitable bound with `c ≼ W * c * Δ ^ (-I)` also satisfies `W * c * Δ ^ (-M) ≼ c`,
so that `c⁻¹ * W * c` has infimum `I` and supremum `M`. The normal form is not used. -/
theorem superSummitSet_finite_proved (n : ℕ) (hn : 2 ≤ n) (W : BraidGroup n) :
    {V : BraidGroup n | IsConj W V ∧
        Garside.inf (Set.range BraidGroup.σ) (garside n) W <
          Garside.inf (Set.range BraidGroup.σ) (garside n) V}.Finite ∧
      BddAbove {r : ℤ | ∃ V : BraidGroup n, IsConj W V ∧
        Garside.inf (Set.range BraidGroup.σ) (garside n) V = r} ∧
      (∃ V : BraidGroup n, IsConj W V ∧
        (∀ V' : BraidGroup n, IsConj W V' →
          Garside.inf (Set.range BraidGroup.σ) (garside n) V' ≤
            Garside.inf (Set.range BraidGroup.σ) (garside n) V) ∧
        ∀ V' : BraidGroup n, IsConj W V' →
          Garside.canonicalLength (Set.range BraidGroup.σ) (garside n) V ≤
            Garside.canonicalLength (Set.range BraidGroup.σ) (garside n) V') ∧
      (∀ V : BraidGroup n, V ∈ Garside.superSummitSet (Set.range BraidGroup.σ) (garside n) W ↔
        IsConj W V ∧
          (∀ V' : BraidGroup n, IsConj W V' →
            Garside.inf (Set.range BraidGroup.σ) (garside n) V' ≤
              Garside.inf (Set.range BraidGroup.σ) (garside n) V) ∧
          ∀ V' : BraidGroup n, IsConj W V' →
            Garside.canonicalLength (Set.range BraidGroup.σ) (garside n) V ≤
              Garside.canonicalLength (Set.range BraidGroup.σ) (garside n) V') ∧
      (Garside.superSummitSet (Set.range BraidGroup.σ) (garside n) W).Nonempty ∧
      (Garside.superSummitSet (Set.range BraidGroup.σ) (garside n) W).Finite :=
  ⟨((summitHyp n hn).finite_isConj_le_inf W _).subset fun _ hV =>
      ⟨hV.1, Int.add_one_le_iff.2 hV.2⟩,
    (summitHyp n hn).summit W⟩

end Braid
