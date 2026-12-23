import Canon.Garside.DeltaDecomposition.Statements
import Canon.Lemmas.Braid.Band

/-!
# Proof that every braid is a power of `δ` times a positive band word

The band generators divide `δ_n` on both sides inside the band monoid, and conjugation by `δ_n`
permutes them. The inverse of a band generator is therefore `δ_n⁻¹` times a positive band word,
and the powers of `δ_n` can be moved to the left of any word in the band generators and their
inverses.
-/

namespace Braid

set_option linter.unusedVariables false in
/-- Every braid on `n` strands is the product of an integral power of `δ_n` and a positive word
in the band generators.

Route: the proof of Birman, Ko and Lee rests on three facts about `δ = δ_n`, all proved here
from Artin's relations alone. (1) `δ` is a product of Artin generators, and
`δ * σ_(i+1) = σ_i * δ` (`ArtinFamily.Rel.descProd_mul_succ`); hence conjugation by `δ` lowers
both indices of a band generator, or sends it to a band generator that ends at the last strand
(`ArtinFamily.Rel.conj_band_succ`, `ArtinFamily.Rel.conj_band_zero`), so that conjugation by `δ`
and by `δ⁻¹` sends band generators to band generators (`ArtinFamily.Rel.conj_mem_bands`,
`ArtinFamily.Rel.conj_inv_mem_bands`) and preserves positive band words
(`ArtinFamily.Rel.conj_mem_closure`, `ArtinFamily.Rel.conj_inv_mem_closure`). (2) Every band
generator is a left divisor of `δ` with a positive band word as quotient
(`ArtinFamily.exists_descProd_eq_mul_band_mul`, `ArtinFamily.Rel.exists_descProd_eq_band_mul`),
so that the inverse of a band generator is a positive band word times `δ⁻¹`
(`ArtinFamily.Rel.exists_inv_eq_mul_inv`). (3) The Artin generators, which are band generators
(`ArtinFamily.mem_bands_of_lt`), generate the braid group (`Braid.BraidGroup.closure_σNat`). An
induction on a word in the Artin generators and their inverses then moves all powers of `δ` to
the left (`ArtinFamily.Rel.exists_zpow_mul_of_mem_closure`); the bridge from families indexed by
natural numbers to the braid group on `n` strands is `Braid.exists_zpow_mul_mem_bandSubmonoid`,
which is the statement. Departure: Birman, Ko and Lee start from a word in the band generators
and their inverses; here the word is taken in the Artin generators and their inverses, which is
enough since these generate the group. The hypothesis `1 ≤ n` of the statement is not used: on
no strands the braid group is trivial and the empty word serves. -/
theorem exists_dualGarside_zpow_mul_band_word_proved (n : ℕ) (hn : 1 ≤ n) (W : BraidGroup n) :
    ∃ p : ℤ, ∃ Q ∈ bandSubmonoid n, W = dualGarside n ^ p * Q :=
  exists_zpow_mul_mem_bandSubmonoid W

end Braid
