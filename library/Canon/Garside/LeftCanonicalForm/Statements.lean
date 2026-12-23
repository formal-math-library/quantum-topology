import Canon.Braid.Band
import Canon.Garside.Basic

/-!
# The left-canonical form of Birman, Ko and Lee

Every braid has exactly one left-canonical form `δ ^ u * (A₁ * ⋯ * Aₖ)` for the band generators
and the element `δ_n`, and this form exhibits the infimum and the supremum of the braid.
-/

namespace Braid

/-- **The left-canonical form** (Birman, Ko and Lee). Let `n ≥ 2` and let `W` be a braid on `n`
strands; canonical factors, left-weighted pairs, infimum and supremum are taken for the band
generators and the element `δ_n`. There is exactly one pair of an integer `u` and a list
`A₁, …, Aₖ` of canonical factors other than `1` and `δ_n`, with every pair of neighbours
left-weighted, such that `W = δ_n ^ u * (A₁ * ⋯ * Aₖ)`. For this pair the infimum of `W` is `u`
and the supremum of `W` is `u + k`.

Catalogue: qt-thm-birman-ko-lee-dual-garside-normal-form
First proved or stated (we believe): Birman, Ko, Lee (1998), A new approach to the word and conjugacy problems in the braid groups. -/
theorem existsUnique_left_canonical_form (n : ℕ) (hn : 2 ≤ n) (W : BraidGroup n) :
    (∃! p : ℤ × List (BraidGroup n),
        Garside.IsLeftCanonicalForm (bandGenerators n) (dualGarside n) W p.1 p.2) ∧
      ∀ (u : ℤ) (l : List (BraidGroup n)),
        Garside.IsLeftCanonicalForm (bandGenerators n) (dualGarside n) W u l →
          Garside.inf (bandGenerators n) (dualGarside n) W = u ∧
            Garside.sup (bandGenerators n) (dualGarside n) W = u + l.length := sorry

end Braid
