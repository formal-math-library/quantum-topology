import Canon.Lemmas.BandInsulator.FreedMooreIso
import Canon.Lemmas.BandInsulator.FreedMooreRestriction

/-!
# Reduced phases modulo odd automorphisms of square one and modulo all

Freed and Moore's group of reduced phases is a quotient of `AltlandZirnbauer.PhasesModOdd`, where
a system is zero only if its Bloch bundle has an odd automorphism of square one.  If no symmetry
reverses the sign of the Hamiltonian, the two groups are the same.

## Main results

* `AltlandZirnbauer.FreedMoorePhases.exists_phasesModOdd_hom`: the comparison.
-/

noncomputable section

open KTheory

namespace AltlandZirnbauer.FreedMoorePhases

variable {d : ℕ}

/-- Freed and Moore's group of reduced phases is a quotient of the phases modulo the odd
automorphisms of square one.  If no symmetry reverses the sign of the Hamiltonian, both groups are
the same: an odd automorphism of any square makes a phase zero already in the second. -/
theorem exists_phasesModOdd_hom (σ : LatticeSymmetry d) :
    ∃ q : PhasesModOdd σ →+ FreedMoorePhases σ, (∀ P, q (.mk P) = .mk P) ∧
      Function.Surjective q ∧ ((∀ g, σ.hamiltonian g = 1) → Function.Bijective q) := by
  have hs : Function.Surjective (ofPhasesModOdd σ) := fun x => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact ⟨QuotientAddGroup.mk a, rfl⟩
  refine ⟨ofPhasesModOdd σ, fun _ => rfl, hs, fun hc => ⟨?_, hs⟩⟩
  have := Fintype.ofFinite (σ.twist.sym ⧸ σ.twist.kernel)
  obtain ⟨Φ, hΦ⟩ := PhasesModOdd.exists_addEquiv_moduleClasses (σ := σ)
  let G : FreedMoorePhases σ →+ PhasesModOdd σ := QuotientAddGroup.lift (oddSystemPhases σ)
    (QuotientAddGroup.mk' (involutionPhases σ)) <| (AddSubgroup.closure_le _).2 <| by
      rintro _ ⟨P, T, h, h', rfl⟩
      exact Φ.injective ((hΦ P T h).trans ((ModuleClasses.mk_of_hasOddLinearAutomorphism
        (τ := σ.twist) (MonoidHom.ext hc) h').trans (map_zero Φ).symm))
  have hG : G.comp (ofPhasesModOdd σ) = .id _ := PhasesModOdd.hom_ext fun _ => rfl
  exact Function.LeftInverse.injective (g := G) (DFunLike.congr_fun hG)

end AltlandZirnbauer.FreedMoorePhases

end
