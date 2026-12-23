import Canon.Garside.Embedding.Statements
import Canon.Lemmas.Braid.PositiveEmbedding

/-!
# Proof of Garside's embedding theorem

The positive braid monoid is presented by Artin's relations, a complemented presentation that
satisfies the cube condition; it is therefore cancellative and has common multiples, and Ore's
theorem embeds it in its group of fractions, which is the braid group by the universal property
of the two presentations.
-/

namespace Braid

set_option linter.unusedVariables false in
/-- Garside's embedding theorem: the positive braid monoid embeds in the braid group by the
homomorphism that sends generators to generators, positive words are equal in the group exactly
when they are equal in the monoid, and the monoid is cancellative on both sides.

Route: Garside's cancellation theorem for Artin's presentation (his Theorem H) is obtained by
word reversing: the complement of Artin's presentation satisfies the cube condition on every
triple of generators (`Garside.slCompl_cube`), so the word-level cancellation theorem
`Garside.slCompl_cancel` of the complemented-presentation engine applies and gives left and
right cancellation in the presented monoid (`Braid.PositiveBraidMonoid.left_cancel`,
`Braid.PositiveBraidMonoid.right_cancel`, through `Garside.IsArtinRel.mul_left_cancel` and
`Garside.IsArtinRel.mul_right_cancel`). Common multiples come from Garside's fundamental
element: every generator divides the half twist on both sides and the half twist conjugates
generators to generators (`Garside.ArtinFamily.mul_halfTwist`,
`Garside.ArtinFamily.exists_common_left_mul`). Ore's theorem
(`Garside.injective_of_common_left_mul`) then embeds the monoid in a group, and the universal
property of the braid group (`Braid.PositiveBraidMonoid.exists_hom_comp_eq`) shows that the
homomorphism to the braid group is injective (`Braid.PositiveBraidMonoid.exists_injective_hom`);
the statement on positive words is `Braid.PositiveBraidMonoid.lift_σ_eq_lift_σ_iff`.
Departure: Garside proves cancellation by a direct induction on word length; here the induction
is packaged as the cube condition for complemented presentations in the manner of Dehornoy, and
the embedding is deduced from Ore's theorem rather than from Garside's explicit comparison of
words through powers of the fundamental element. The hypothesis `1 ≤ n` of the statement is
not used: the argument also covers the trivial monoid on no strands. -/
theorem positiveBraidMonoid_embedding_proved (n : ℕ) (hn : 1 ≤ n) :
    (∃ φ : PositiveBraidMonoid n →* BraidGroup n,
        (∀ i : Fin (n - 1), φ (PositiveBraidMonoid.σ i) = BraidGroup.σ i) ∧
          Function.Injective φ) ∧
      (∀ u v : FreeMonoid (Fin (n - 1)),
        FreeMonoid.lift (BraidGroup.σ : Fin (n - 1) → BraidGroup n) u =
            FreeMonoid.lift (BraidGroup.σ : Fin (n - 1) → BraidGroup n) v ↔
          PositiveBraidMonoid.mk n u = PositiveBraidMonoid.mk n v) ∧
      (∀ a b c : PositiveBraidMonoid n, a * b = a * c → b = c) ∧
      ∀ a b c : PositiveBraidMonoid n, b * a = c * a → b = c := by
  refine ⟨PositiveBraidMonoid.exists_injective_hom n, fun u v => ?_,
    fun a b c h => PositiveBraidMonoid.left_cancel a b c h,
    fun a b c h => PositiveBraidMonoid.right_cancel b c a h⟩
  rw [PositiveBraidMonoid.lift_σ_eq_lift_σ_iff, PositiveBraidMonoid.lift_σ_eq_mk,
    PositiveBraidMonoid.lift_σ_eq_mk]

end Braid
