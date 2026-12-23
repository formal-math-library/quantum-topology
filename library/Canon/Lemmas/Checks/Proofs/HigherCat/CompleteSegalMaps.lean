/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.HigherCat.GammaComplete
import Canon.Lemmas.Checks.Proofs.HigherCat.CompleteEquivalences
import Canon.Lemmas.HigherCat.InftyNCatFiniteProducts
import Canon.Lemmas.HigherCat.NUplePi

/-!
# The Segal maps of symmetric monoidal complete n-fold Segal spaces

The Segal maps of a functor from Segal's category to complete n-fold Segal spaces are weak
equivalences in every level exactly when they are equivalences of n-fold Segal spaces, that is
Dwyer–Kan equivalences.

## Main statements

* `Checks.HomotopyCategory.isSymmetricMonoidal_iff_isDwyerKanEquivalence`
-/

universe u

open CategoryTheory Limits HigherCat

namespace Checks.HomotopyCategory

/-- **For complete values the Segal maps are asked to be equivalences of n-fold Segal spaces.** -/
theorem isSymmetricMonoidal_iff_isDwyerKanEquivalence {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (hA : ∀ m, IsCompleteNFoldSegal (A.obj m)) :
    IsSymmetricMonoidal A ↔ ∀ m : ℕ, IsDwyerKanEquivalence
      (Pi.lift fun β : Fin m => A.map (SegalGamma.segalMorphism m β)) := by
  have h (m : ℕ) := isDwyerKanEquivalence_iff_forall_isWeakEquivalence (hA m)
    (ObjectProperty.prop_of_isLimit (P := IsCompleteNFoldSegal.{u} (n := n))
      (limit.isLimit (Discrete.functor fun _ : Fin m => A.obj (1 : ℕ))) fun _ => hA _)
    (Pi.lift fun β : Fin m => A.map (SegalGamma.segalMorphism m β))
  simp only [h, isWeakEquivalence_pi_lift_app_iff]
  exact ⟨fun h => h.2, fun h => ⟨fun m => (hA m).1, h⟩⟩

end Checks.HomotopyCategory
