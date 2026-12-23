import Canon.GroupTheory.Coxeter.Bruhat

namespace CoxeterSystem

variable {W B₁ B₂ : Type*} [Group W] {M₁ : CoxeterMatrix B₁} {M₂ : CoxeterMatrix B₂}

/-- If every simple reflection of `cs₁` is a simple reflection of `cs₂` (two Coxeter systems on one
group `W`, possibly over different index types and matrices), then the length of `cs₂` is at
most that of `cs₁`: a reduced word of `cs₁` is a word of `cs₂` of the same length and product.
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §2.4, unnumbered (p. 4) (auxiliary; the printed notion is the length `l` of `(Ŵ, Ŝ)`).
Catalogue: rt-def-coxeter-system-3. -/
theorem length_le_of_range_simple_subset (cs₁ : CoxeterSystem M₁ W) (cs₂ : CoxeterSystem M₂ W)
    (h : Set.range cs₁.simple ⊆ Set.range cs₂.simple) (w : W) :
    cs₂.length w ≤ cs₁.length w := by
  obtain ⟨ω, hω, rfl⟩ := cs₁.exists_isReduced w
  choose f hf using fun i : B₁ ↦ h ⟨i, rfl⟩
  have hfun : cs₂.simple ∘ f = cs₁.simple := funext hf
  have hprod : cs₂.wordProd (ω.map f) = cs₁.wordProd ω := by
    simp only [CoxeterSystem.wordProd, List.map_map, hfun]
  calc cs₂.length (cs₁.wordProd ω) = cs₂.length (cs₂.wordProd (ω.map f)) := by rw [hprod]
    _ ≤ (ω.map f).length := cs₂.length_wordProd_le _
    _ = ω.length := List.length_map _
    _ = cs₁.length (cs₁.wordProd ω) := hω.eq.symm

end CoxeterSystem

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- The length on `Ŵ` is that of `Ŝ`: for two Coxeter systems `cs₁`, `cs₂` on Fiebig's affine
Weyl group `Ŵ = P.flip.affineWeylGroup` whose simple reflections are both Fiebig's
`Ŝ = {s_{α,0} | α ∈ Π} ∪ {s_{γ,1}}`, Mathlib's lengths `cs₁.length` and `cs₂.length` agree on
every `w ∈ Ŵ`; so the length function `l : Ŵ → ℕ` of `(Ŵ, Ŝ)` does not depend on which alcove
Coxeter system is chosen.
Widths and choices: Mathlib's `CoxeterSystem.length cs w` is the least length of a word in the
simple reflections of `cs` with product `w`; the Coxeter system is data (index type `B`, matrix
`C`, enumeration `cs.simple`), the print's `(Ŵ, Ŝ)` is a group and a set: this theorem is what
makes the two one. The ring `R` is any commutative ring (the print's field and `ℕ`-valued `l`
are an instance); `γ` is tied to `b` by `b.IsHighestRoot γ`, the first conjunct of each
hypothesis, which the proof does not use. Not claimed: that an alcove Coxeter system exists.
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §2.4, unnumbered (p. 4).
Catalogue: rt-def-coxeter-system-3. -/
theorem IsAlcoveCoxeterSystem.length_eq {b : P.Base} {γ : ι} {B₁ B₂ : Type*}
    {C₁ : CoxeterMatrix B₁} {C₂ : CoxeterMatrix B₂}
    {cs₁ : CoxeterSystem C₁ P.flip.affineWeylGroup} {cs₂ : CoxeterSystem C₂ P.flip.affineWeylGroup}
    (h₁ : P.IsAlcoveCoxeterSystem b γ cs₁) (h₂ : P.IsAlcoveCoxeterSystem b γ cs₂)
    (w : P.flip.affineWeylGroup) : cs₁.length w = cs₂.length w := by
  have h₁₂ : Set.range cs₁.simple ⊆ Set.range cs₂.simple := by
    rintro _ ⟨s, rfl⟩
    have hs : (cs₁.simple s : N ≃ᵃ[R] N) ∈ Set.range fun s' ↦ (cs₂.simple s' : N ≃ᵃ[R] N) := by
      rw [h₂.2, ← h₁.2]
      exact ⟨s, rfl⟩
    obtain ⟨s', hs'⟩ := hs
    exact ⟨s', Subtype.ext hs'⟩
  have h₂₁ : Set.range cs₂.simple ⊆ Set.range cs₁.simple := by
    rintro _ ⟨s, rfl⟩
    have hs : (cs₂.simple s : N ≃ᵃ[R] N) ∈ Set.range fun s' ↦ (cs₁.simple s' : N ≃ᵃ[R] N) := by
      rw [h₁.2, ← h₂.2]
      exact ⟨s, rfl⟩
    obtain ⟨s', hs'⟩ := hs
    exact ⟨s', Subtype.ext hs'⟩
  exact le_antisymm
    (CoxeterSystem.length_le_of_range_simple_subset cs₂ cs₁ h₂₁ w)
    (CoxeterSystem.length_le_of_range_simple_subset cs₁ cs₂ h₁₂ w)

end RootPairing
