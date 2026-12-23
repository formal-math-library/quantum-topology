import Canon.Braid.Positive

/-!
# Garside's embedding theorem

The positive braid monoid, presented by Artin's generators and relations, embeds in the braid
group: the homomorphism that sends generators to generators is injective. Two positive words
therefore represent the same braid exactly when they represent the same element of the monoid,
and the monoid is cancellative on both sides.
-/

namespace Braid

/-- **Garside's embedding theorem.** For `n ≥ 1` there is an injective monoid homomorphism from
the positive braid monoid `B_n⁺` to the braid group `B_n` that sends each generator `σ i` to
the Artin generator `σ i`. Two positive words represent the same braid if and only if they
represent the same element of `B_n⁺`, and `B_n⁺` is left and right cancellative.

Catalogue: qt-thm-garside-embedding-of-the-artin-positive-braid-monoid
First proved or stated (we believe): Garside (1969), The braid group and other groups. -/
theorem positiveBraidMonoid_embedding (n : ℕ) (hn : 1 ≤ n) :
    (∃ φ : PositiveBraidMonoid n →* BraidGroup n,
        (∀ i : Fin (n - 1), φ (PositiveBraidMonoid.σ i) = BraidGroup.σ i) ∧
          Function.Injective φ) ∧
      (∀ u v : FreeMonoid (Fin (n - 1)),
        FreeMonoid.lift (BraidGroup.σ : Fin (n - 1) → BraidGroup n) u =
            FreeMonoid.lift (BraidGroup.σ : Fin (n - 1) → BraidGroup n) v ↔
          PositiveBraidMonoid.mk n u = PositiveBraidMonoid.mk n v) ∧
      (∀ a b c : PositiveBraidMonoid n, a * b = a * c → b = c) ∧
      ∀ a b c : PositiveBraidMonoid n, b * a = c * a → b = c := sorry

end Braid
