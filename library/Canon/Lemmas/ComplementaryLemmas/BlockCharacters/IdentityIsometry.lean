import Canon.Lemmas.ComplementaryLemmas.BlockCharacters.TwoExtensions

/-!
# The identity isometry of the cyclic group of order three

* `ComplementaryLemmas.exists_perfectIsometry_id`: the identity of the rational characters of the cyclic group
  of order three is a perfect isometry.
-/

namespace ComplementaryLemmas

open MonoidAlgebra

/-- The identity of the rational characters of the cyclic group of order three is a perfect
isometry. -/
theorem exists_perfectIsometry_id (O : Subring ℚ) (ℓ : ℕ) : ∃ I : PerfectIsometry O ℓ
    (1 : ℚ[Multiplicative (ZMod 3)]) (1 : ℚ[Multiplicative (ZMod 3)]),
    ∀ β, (I.toAddEquiv β : Multiplicative (ZMod 3) → ℚ) = β := by
  obtain ⟨μ, hμ, _, _, hμ', _, h, _⟩ := exists_two_linearExtensions O ℓ
  exact ⟨{ AddEquiv.refl _ with
    inner_map_map := fun _ _ => rfl
    exists_perfect_character := ⟨μ, hμ, hμ', fun β => (h β β.2).1.symm⟩ }, fun _ => rfl⟩

end ComplementaryLemmas
