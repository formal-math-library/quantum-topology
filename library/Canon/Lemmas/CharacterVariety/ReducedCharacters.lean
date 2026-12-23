import Canon.Lemmas.CharacterVariety.CoordinateRings

/-!
# The classical ring of characters

The conjugation-invariant regular functions on the representations of a finitely generated group in
`SL₂(ℂ)` are the affine characters modulo their nilradical.

## Main results

* `CharacterVariety.exists_quotient_nilradical_algEquiv_invariantRing`
-/

namespace CharacterVariety

open Matrix

/-- **The invariant regular functions are the affine characters modulo nilpotents.** An affine
character goes to its values at the representations. -/
theorem exists_quotient_nilradical_algEquiv_invariantRing (G : Type*) [Group G] [Group.FG G] :
    ∃ e : (CharRing ℂ G ⧸ nilradical (CharRing ℂ G)) ≃ₐ[ℂ] invariantRing G,
      ∀ (x : CharRing ℂ G) (ρ : G →* SpecialLinearGroup (Fin 2) ℂ),
        (e x : (G →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) ρ = RepRing.liftHom ρ (x : RepRing ℂ G) :=
  ⟨charRingQuotientNilradicalEquiv, fun x ρ => by
    rw [← charRingToInvariantRing_apply, ← charRingQuotientNilradicalEquiv_mk]⟩

end CharacterVariety
