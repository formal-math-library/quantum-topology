/-
The structure of Levine's algebraic concordance group: proof.
-/
import Canon.Knot.AlgebraicConcordanceGroup.Proofs.Families
import Canon.Knot.AlgebraicConcordanceGroup.Statements
import Canon.Lemmas.AlgebraicConcordance.GroupFamilies
import Canon.Lemmas.AlgebraicConcordance.GroupStructure
import Canon.Lemmas.NumberField.FourSquares.Main

/-!
# The structure of the algebraic concordance group: proof

The signature invariant maps the group to a free abelian group with kernel killed by four, and
three families of genus one forms give infinitely many summands of each order.
-/

namespace Knot

open AlgebraicConcordanceGroup

/-- A homomorphism with kernel killed by four keeps independent elements independent. -/
theorem linearIndependent_map_of_four_nsmul {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (Φ : G →+ H) (hΦ : ∀ x, Φ x = 0 → (4 : ℕ) • x = 0) {κ : Type*} {f : κ → G}
    (hf : LinearIndependent ℤ f) : LinearIndependent ℤ fun k => Φ (f k) := by
  rw [linearIndependent_iff'] at hf ⊢
  intro s c hc k hk
  have h0 : Φ (∑ i ∈ s, c i • f i) = 0 := by
    rw [map_sum, ← hc]
    exact Finset.sum_congr rfl fun i _ => map_zsmul Φ (c i) (f i)
  have h4 := hf s (fun i => 4 * c i) (by
    rw [Finset.sum_congr rfl fun i _ => mul_smul (4 : ℤ) (c i) (f i), ← Finset.smul_sum]
    exact_mod_cast hΦ _ h0) k hk
  simpa using h4

/-- **Structure of Levine's algebraic concordance group.**

Route: the page leaves the proof to Levine, who combines homomorphisms to `ℤ`, `ℤ/2` and `ℤ/4` to an
isomorphism. As with him, integral forms are compared over the rational numbers
(`Knot.AlgebraicConcordanceGroup.sum_eq_zero_iff`). Every rational form is Witt equivalent to a sum
of rank one hermitian forms over number fields (`AlgConc.exists_atom_decomposition`); their signs
give a homomorphism to a free group, whose kernel is killed by four
(`Knot.AlgebraicConcordanceGroup.exists_hom_four_nsmul`) as totally positive elements are sums of
four squares (`NumberField.exists_sum_four_squares`). Forms of genus one give three families of
classes (`Knot.AlgebraicConcordanceGroup.exists_infiniteOrder_classes`,
`Knot.AlgebraicConcordanceGroup.exists_orderFour_classes`,
`Knot.AlgebraicConcordanceGroup.exists_orderTwo_classes`), and a countable group with such a
homomorphism and such families is the sum (`AlgConc.nonempty_addEquiv_of_exponent_four`).

Departure: Levine's homomorphisms to `ℤ/2` and `ℤ/4` are not used; sums of four squares take the
place of the classification of forms over local fields. -/
theorem nonempty_algebraicConcordanceGroup_addEquiv_proved :
    -- `ZMod 2` is elaborated at a variable, so with its ring structure rather than that of a field
    beta% (fun m : ℕ => Nonempty
      (AlgebraicConcordanceGroup ≃+ (ℕ →₀ ℤ) × (ℕ →₀ ZMod m) × (ℕ →₀ ZMod 4))) 2 := by
  obtain ⟨Φ, hΦ⟩ :=
    exists_hom_four_nsmul fun _ _ _ _ hx => NumberField.exists_sum_four_squares hx
  obtain ⟨f, hf⟩ := exists_infiniteOrder_classes
  obtain ⟨g, hg, hg'⟩ := exists_orderFour_classes
  obtain ⟨h, hh, hh'⟩ := exists_orderTwo_classes
  exact AlgConc.nonempty_addEquiv_of_exponent_four Φ hΦ f
    (linearIndependent_map_of_four_nsmul Φ hΦ hf) g hg hg' h hh hh'

end Knot
