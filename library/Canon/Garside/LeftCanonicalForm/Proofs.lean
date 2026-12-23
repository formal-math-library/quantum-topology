import Canon.Garside.LeftCanonicalForm.Statements
import Canon.Lemmas.Braid.DualSummit
import Canon.Lemmas.Garside.LeftCanonicalForm

/-!
# Proof of the left-canonical form of Birman, Ko and Lee

The band generators, the element `δ_n` and the exponent sum make the braid group on `n ≥ 2`
strands a group with a Garside structure (`Braid.dualSummitHyp`). Existence and uniqueness of
the left-canonical form, and the values of the infimum and the supremum, then follow from the
general theory of greedy normal forms in such a group.
-/

namespace Braid

/-- Every braid on `n ≥ 2` strands has exactly one left-canonical form for the band generators
and `δ_n`, and the form exhibits the infimum and the supremum of the braid.

Route: the proof of Birman, Ko and Lee rests on their presentation of the braid group by the band
generators (`Braid.BandMonoid.exists_hom_comp_eq`), on their cancellation theorem for the monoid of
positive band words (left cancellation `Braid.BandMonoid.mul_left_cancel'`, obtained from the cube
condition `Braid.Chord.cube_compl` for the band complement, and right cancellation
`Braid.BandMonoid.mul_right_cancel'` by the anti-automorphism that reverses words), on their
embedding theorem (`Braid.BandMonoid.toBraidGroup_injective`, by Ore's theorem
`Garside.injective_of_common_right_mul` and the common multiples
`Braid.BandMonoid.exists_common_right_mul`), on the facts that the band generators generate the
braid group (`Braid.DualGarside.closure_bandGenerators_eq_top`), that each band generator divides
`δ` (`Braid.DualGarside.band_inv_mul_dualGarside_mem`) and that conjugation by `δ` preserves
positive band words (`Braid.DualGarside.dualGarside_conj_mem`,
`Braid.DualGarside.dualGarside_inv_conj_mem`), and on the existence of a greatest canonical factor
dividing a positive braid. These are collected in `Braid.dualSummitHyp`; their Lemma 3.1, every
braid is a power of `δ` times a positive band word, is not an input here but is recovered from these
facts in the general theory (`Garside.IsGarside.exists_zpow_prefix`). The general theory then gives
heads (`Garside.IsGarside.exists_isHead`), the greedy normal form and its uniqueness
(`Garside.IsGarside.exists_normal_form`, `Garside.IsGarside.normal_form_unique`), translated into
left-weighted pairs by `Garside.Summit.Hyp.isLeftCanonicalForm_iff`; the statement is
`Garside.Summit.Hyp.existsUnique_isLeftCanonicalForm` with
`Garside.Summit.Hyp.inf_eq_of_isLeftCanonicalForm` and
`Garside.Summit.Hyp.sup_eq_of_isLeftCanonicalForm`. Departure: Birman, Ko and Lee prove cancellation
by a direct induction on word length and find the greatest canonical factor of a positive braid from
their description of canonical factors as products of parallel descending cycles; here cancellation
is packaged as the cube condition for complemented presentations in the manner of Dehornoy, and the
greatest canonical factor is obtained from the least common multiples which that condition provides
(`Braid.BandMonoid.exists_lcm`, `Braid.bandSubmonoid_exists_lcm`), without the description by
descending cycles. -/
theorem existsUnique_left_canonical_form_proved (n : ℕ) (hn : 2 ≤ n) (W : BraidGroup n) :
    (∃! p : ℤ × List (BraidGroup n),
        Garside.IsLeftCanonicalForm (bandGenerators n) (dualGarside n) W p.1 p.2) ∧
      ∀ (u : ℤ) (l : List (BraidGroup n)),
        Garside.IsLeftCanonicalForm (bandGenerators n) (dualGarside n) W u l →
          Garside.inf (bandGenerators n) (dualGarside n) W = u ∧
            Garside.sup (bandGenerators n) (dualGarside n) W = u + l.length :=
  ⟨(dualSummitHyp n hn).existsUnique_isLeftCanonicalForm W, fun _ _ hW =>
    ⟨(dualSummitHyp n hn).inf_eq_of_isLeftCanonicalForm hW,
      (dualSummitHyp n hn).sup_eq_of_isLeftCanonicalForm hW⟩⟩

end Braid
