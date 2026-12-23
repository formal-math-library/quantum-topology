/-
The values of the quantum representation are the classes of the implementers.
-/
import Canon.Bridge.Proofs.WRT.SO3Implementers.Implementer
import Canon.Lemmas.LinearAlgebra.SkolemNoether
import Canon.WRT.QuantumRepresentation

/-!
# The quantum representation and the implementers

Where the operators give all endomorphisms, the implementers of a mapping class are one class
modulo the centre, the value of the quantum representation.

## Main result

* `WRT.HeegaardSplitting.mk_eq_apply_iff`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open Skein

namespace WRT.HeegaardSplitting

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S]
  {o : Manifold.Orientation (𝓡 2) S} {g : ℕ} (s : HeegaardSplitting o g) {p : ℕ} {A : ℂˣ}
  {ρ : Skein.SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ (BHMVSpace s ℂ A)}

/-- The lifts of a value of the quantum representation are the implementers. -/
theorem mk_eq_apply_iff (hρ : ∀ x, ρ x = skeinOperator s ℂ A x) (hsurj : Surjective ρ)
    {R : Surface.Mod o (∅ : Set S) →* (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
      Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A)}
    (hR : IsQuantumRepresentation s p A R) (f : Surface.diffeoGroup o (∅ : Set S))
    (T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) :
    QuotientGroup.mk T = R (QuotientGroup.mk f) ↔ s.Intertwines A f T := by
  refine ⟨(hR.2.2 R).2 rfl f T, fun hT => ?_⟩
  obtain ⟨U, hU⟩ := QuotientGroup.mk_surjective (R (QuotientGroup.mk f))
  obtain ⟨c, hc⟩ := s.eq_smul_of_implementer hρ hsurj hT ((hR.2.2 R).2 rfl f U hU)
  rw [← hU, QuotientGroup.eq, LinearEquiv.mem_center_iff]
  exact ⟨c, fun v => T.injective
    ((T.apply_symm_apply _).trans ((hc v).trans (map_smul T c v).symm))⟩

end WRT.HeegaardSplitting

end
