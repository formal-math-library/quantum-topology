import Canon.Lemmas.DerivedGeometry.Sieves.Cover
import Canon.Lemmas.DerivedGeometry.Sieves.Proofs.ProductBaseChange

/-!
# Covering sieves are stable under base change

When semifree dg algebras model the animated algebras, the covering sieves of derived stacks pull
back along every arrow to covering sieves.

## Main result

* `DerivedGeometry.IsEtaleCover.exists_baseChange`.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Covering sieves are stable under base change.** -/
theorem IsEtaleCover.exists_baseChange (hE : InfinityCat.IsEquivalence (toAnimated k))
    {b : (animatedAlgebras k) _⦋0⦌} {R : (slice b).Subcomplex} (hR : IsEtaleCover b R)
    (z : (slice b) _⦋0⦌) :
    ∃ R₀ : (slice ((sliceEnd b).app _ z)).Subcomplex,
      IsEtaleCover ((sliceEnd b).app _ z) R₀ ∧
        R₀.preimage (sliceMap (sliceEnd b) z) = R.preimage (sliceEnd z) := by
  rcases hR with ⟨v, hv, hv', rfl⟩ | ⟨n, F, v, hF, hb, hv, rfl⟩
  · obtain ⟨v₁, h₁, h₂, h⟩ := exists_sieve_etale_baseChange hE v hv hv' z
    exact ⟨_, Or.inl ⟨v₁, h₁, h₂, rfl⟩, h⟩
  · obtain ⟨F', v₁, hF', hb', hv₁, h⟩ := exists_sieve_product_baseChange hE hF hb v hv z
    exact ⟨_, Or.inr ⟨n, F', v₁, hF', hb', hv₁, rfl⟩, h⟩

end DerivedGeometry

end
