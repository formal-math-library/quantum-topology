/-
The genus expansion of the BPS functions of a link is finite: proof.
-/
import Canon.LMOV.Proofs.BPSNumbers

/-!
# Finiteness of the genus expansion: proof

Proof of `LMOV.genusExpansion_finite`, from integrality of the BPS numbers.
-/

noncomputable section

namespace LMOV

open Homfly
open scoped Manifold

/-- **The genus expansion of the BPS functions is finite** (Liu–Peng).

Route: as Liu and Peng note after their two theorems, the vanishing at large genera follows from
integrality (`LMOV.bpsNumbers_integral_proved`), since `z² P_B` is a Laurent polynomial and so only
finitely many numbers are not zero.  Departures: none here; those in the proof of integrality are
named at `LMOV.integrality_proved`. -/
theorem genusExpansion_finite_proved {k : ℕ} (hk : 0 < k)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    ∃ W f P : (Fin k → YoungDiagram) → AQField,
      IsColouredHomfly L W ∧ IsFreeEnergyFamily W f ∧ IsBPSFamily f P ∧
      (∀ W' f' P', IsColouredHomfly L W' → IsFreeEnergyFamily W' f' → IsBPSFamily f' P' →
        W' = W ∧ f' = f ∧ P' = P) ∧
      ∀ B : Fin k → YoungDiagram, B ≠ (fun _ => ⊥) →
        ∃ N : ℕ × ℤ →₀ ℚ, IsBPSNumbers (P B) N ∧ (∀ N', IsBPSNumbers (P B) N' → N' = N) ∧
          ∀ j : ℤ, ∀ᶠ g : ℕ in Filter.atTop, N (g, j) = 0 := by
  obtain ⟨W, f, P, hW, hf, hP, huniq, hB⟩ := bpsNumbers_integral_proved hk L
  refine ⟨W, f, P, hW, hf, hP, huniq, fun B hB' => ?_⟩
  obtain ⟨N, hN, hu, -⟩ := hB B hB'
  refine ⟨N, hN, hu, fun j => ?_⟩
  obtain ⟨M, hM⟩ := (N.support.image Prod.fst).bddAbove
  filter_upwards [Filter.eventually_gt_atTop M] with g hg
  by_contra hne
  exact hg.not_ge (hM (Finset.mem_image_of_mem Prod.fst (Finsupp.mem_support_iff.2 hne)))

end LMOV
