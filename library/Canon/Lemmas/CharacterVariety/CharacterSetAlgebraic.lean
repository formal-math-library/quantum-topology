import Canon.AffineVariety.AlgebraicSet
import Canon.CharacterVariety.Character
import Canon.Lemmas.CharacterVariety.Helling
import Canon.Lemmas.Matrix.TraceFinTwo

/-!
# The set of characters is algebraic

The characters of the representations of a group `G` in `SL₂(ℂ)` are the complex functions on
`G` with value `2` at the neutral element that satisfy the trace identity.  So the set of
characters is an algebraic subset of the affine space of all complex functions on `G`, which
has one coordinate for each element of `G`.

## Main results

* `CharacterVariety.mem_characterSet_iff_traceIdentity`: Helling's characterisation of the
  characters.
* `CharacterVariety.isAlgebraicSet_characterSet`: the set of characters is algebraic.
-/

namespace CharacterVariety

open Matrix

variable {G : Type*} [Group G]

/-- **Helling's characterisation.** A complex function on a group is the character of a
representation in `SL₂(ℂ)` exactly when it takes the value `2` at the neutral element and
satisfies the trace identity. -/
theorem mem_characterSet_iff_traceIdentity (χ : G → ℂ) :
    χ ∈ characterSet G ↔ χ 1 = 2 ∧ ∀ g h : G, χ (g * h) + χ (g * h⁻¹) = χ g * χ h := by
  constructor
  · rintro ⟨ρ, rfl⟩
    refine ⟨by simp [character], fun g h => ?_⟩
    simp only [character, map_mul, map_inv, SpecialLinearGroup.coe_mul,
      SpecialLinearGroup.coe_inv]
    exact Matrix.trace_mul_add_trace_mul_adjugate _ _
  · rintro ⟨h1, h2⟩
    obtain ⟨ρ, hρ⟩ := exists_rep_of_traceIdentity χ h1 h2
    exact ⟨ρ, funext hρ⟩

variable (G) in
/-- The set of characters of a group `G` is an algebraic subset of the affine space of all
complex functions on `G`, with one coordinate for each element of `G`. -/
theorem isAlgebraicSet_characterSet : AffineVariety.IsAlgebraicSet (characterSet G) := by
  refine ⟨{MvPolynomial.X 1 - MvPolynomial.C 2} ∪ Set.range fun x : G × G =>
    MvPolynomial.X (x.1 * x.2) + MvPolynomial.X (x.1 * x.2⁻¹) -
      MvPolynomial.X x.1 * MvPolynomial.X x.2, ?_⟩
  ext χ
  rw [mem_characterSet_iff_traceIdentity]
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro ⟨h1, h2⟩ p (rfl | ⟨⟨g, h⟩, rfl⟩)
    · simp [h1]
    · simp [h2 g h]
  · intro hχ
    refine ⟨?_, fun g h => ?_⟩
    · have := hχ _ (Or.inl rfl)
      simpa [sub_eq_zero] using this
    · have := hχ _ (Or.inr ⟨(g, h), rfl⟩)
      simpa [sub_eq_zero] using this

end CharacterVariety
