/-
The presented monoid of positive braids as a submonoid of the braid group.
-/
import Canon.Lemmas.Braid.Positive
import Canon.Lemmas.Braid.PositiveEmbedding

/-!
# The positive braids as a presented monoid

Artin's generators and relations, read as a presentation of a monoid, present the monoid of the
positive braids.

* `Braid.existsUnique_mulEquiv_positiveSubmonoid`: the isomorphism.
-/

namespace Braid

/-- **Garside's embedding theorem.**  The submonoid of positive braids of the braid group is the
monoid `B_n⁺` presented by Artin's generators and relations: exactly one isomorphism between the two
keeps the generators. -/
theorem existsUnique_mulEquiv_positiveSubmonoid (n : ℕ) :
    ∃! e : PositiveBraidMonoid n ≃* positiveSubmonoid n,
      ∀ i : Fin (n - 1), (e (PositiveBraidMonoid.σ i) : BraidGroup n) = BraidGroup.σ i := by
  have hmem : ∀ x, PositiveBraidMonoid.toBraidGroup n x ∈ positiveSubmonoid n := fun x =>
    mrange_toBraidGroup n ▸ ⟨x, rfl⟩
  have hbij : Function.Bijective
      ((PositiveBraidMonoid.toBraidGroup n).codRestrict (positiveSubmonoid n) hmem) := by
    refine ⟨fun x y h => PositiveBraidMonoid.injective_of_map_σ _
      PositiveBraidMonoid.toBraidGroup_σ (congrArg Subtype.val h), fun ⟨b, hb⟩ => ?_⟩
    obtain ⟨x, hx⟩ := (mrange_toBraidGroup n).symm ▸ hb
    exact ⟨x, Subtype.ext hx⟩
  refine ⟨MulEquiv.ofBijective _ hbij, PositiveBraidMonoid.toBraidGroup_σ, fun e he => ?_⟩
  refine MulEquiv.toMonoidHom_injective (PositiveBraidMonoid.hom_ext fun i => Subtype.ext ?_)
  exact (he i).trans (PositiveBraidMonoid.toBraidGroup_σ i).symm

end Braid
