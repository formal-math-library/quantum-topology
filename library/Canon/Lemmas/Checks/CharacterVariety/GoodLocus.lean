/-
The good locus of the classical character variety is the set of the good orbits.
-/
import Canon.Lemmas.Checks.CharacterVariety.ClosedOrbits
import Canon.Lemmas.ShortProofs.GoodLocus.ClassicalFiniteType

/-!
# The good locus and the orbits of good representations

Ganev, Jordan and Safronov describe the good locus of a character variety as the closed orbits with
stabiliser the centre.  Here it is the image of the good representations in the character variety,
and over a connected reductive group the two agree: the representations over a point of the good
locus form a single orbit, and all of them are good.

## Main results

* `Checks.ClosedOrbits.character_mem_goodLocus_iff`: the representations over the good locus.
* `Checks.ClosedOrbits.mem_goodLocus_iff`: the points of the good locus are the good orbits.
* `Checks.ClosedOrbits.mem_goodLocus_classicalFunctions_iff`: the same for a root datum.
-/

noncomputable section

open AffineGroup ChainFactorization ChainFactorization.ClassicalCharacterVariety
open ShortProofs.GoodLocus

namespace Checks.ClosedOrbits

variable {H : Type*} [CommRing H] [HopfAlgebra ℂ H] [IsDomain H] [Algebra.FiniteType ℂ H] {g : ℕ}
  {μ : H →ₗ[ℂ] ℂ} (hμ : RightComodule.IsNormalizedIntegral μ)

include hμ

/-- The class of a representation lies in the good locus exactly when the representation is
good. -/
theorem character_mem_goodLocus_iff {σ : Representation H g} :
    σ.character ∈ goodLocus H g ↔ σ.IsGood := by
  refine ⟨?_, fun h => ⟨σ, h, rfl⟩⟩
  rintro ⟨ρ, hρ, hρσ⟩
  obtain ⟨f, hf, hgood⟩ := exists_invariant_forall_isGood hμ hρ
  refine hgood σ fun h => hf ?_
  have h0 : f ∈ σ.character.asIdeal := h
  rw [← hρσ] at h0
  exact h0

/-- **The good locus is the set of the good orbits**: a point of the character variety lies in it
exactly when the representations over the point are the conjugates of a good representation. -/
theorem mem_goodLocus_iff {m : MaximalSpectrum (CoordinateRing H g)} :
    m ∈ goodLocus H g ↔ ∃ ρ : Representation H g, ρ.IsGood ∧
      ∀ σ : Representation H g, σ.character = m ↔ ∃ h, Representation.conj h ρ = σ := by
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    refine ⟨ρ, hρ, fun σ => ⟨fun hσ => ?_, ?_⟩⟩
    · exact (character_eq_iff hμ hρ.1 ((character_mem_goodLocus_iff hμ).1 ⟨ρ, hρ, hσ.symm⟩).1).1
        hσ.symm
    · rintro ⟨h, rfl⟩
      exact character_conj h ρ
  · rintro ⟨ρ, hρ, h⟩
    exact ⟨ρ, hρ, (h ρ).2 ⟨1, Subtype.ext (funext fun i => by simp [Representation.conj])⟩⟩

omit hμ in
/-- **The good locus is the set of the good orbits**, for the group of a root datum. -/
theorem mem_goodLocus_classicalFunctions_iff {I Λ : Type*} [Fintype I] [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (G : QuantumGroup.ReductiveDatum I Λ) {g : ℕ}
    {m : MaximalSpectrum (CoordinateRing (ClassicalFunctions G) g)} :
    m ∈ goodLocus (ClassicalFunctions G) g ↔
      ∃ ρ : Representation (ClassicalFunctions G) g, ρ.IsGood ∧
        ∀ σ : Representation (ClassicalFunctions G) g,
          σ.character = m ↔ ∃ h, Representation.conj h ρ = σ := by
  have := isDomain_classicalFunctions G
  have := finiteType_classicalFunctions G
  obtain ⟨μ, hμ⟩ := exists_isNormalizedIntegral_classicalFunctions G
  exact mem_goodLocus_iff hμ

end Checks.ClosedOrbits

end
