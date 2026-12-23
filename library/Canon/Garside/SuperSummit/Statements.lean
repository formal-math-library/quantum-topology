import Canon.Braid.Positive
import Canon.Garside.Basic

/-!
# Super summit sets for the classical Garside structure

For the braid group with the Artin generators and the half twist `Δ_n`, only finitely many
conjugates of a braid have a greater infimum, the infimum is bounded on each conjugacy class,
some conjugate realises the greatest infimum together with the least canonical length, and the
super summit set is finite and not empty.
-/

namespace Braid

/-- **The super summit set is finite and not empty** (ElRifai and Morton). Let `n ≥ 2` and let
`W` be a braid on `n` strands; infimum, canonical length and supremum are taken for the Artin
generators and the half twist `Δ_n`. Only finitely many conjugates of `W` have a greater
infimum than `W`, and the infimum is bounded above on the conjugates of `W`; some conjugate of
`W` has at once the greatest infimum and the least canonical length among all conjugates; the
super summit set of `W` consists of exactly these conjugates; and it is not empty and finite.

Catalogue: qt-lem-finiteness-of-the-classical-elrifai-morton-super-summit-set
First proved or stated (we believe): Elrifai, Morton (1994), Algorithms for positive braids. -/
theorem superSummitSet_finite (n : ℕ) (hn : 2 ≤ n) (W : BraidGroup n) :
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
      (Garside.superSummitSet (Set.range BraidGroup.σ) (garside n) W).Finite := sorry

end Braid
