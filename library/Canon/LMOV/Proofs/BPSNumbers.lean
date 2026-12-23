/-
The Ooguri–Vafa BPS numbers of a link are integers: proof.
-/
import Canon.LMOV.Proofs

/-!
# Integrality of the BPS numbers: proof

Proof of `LMOV.bpsNumbers_integral`, from the integrality theorem and uniqueness of the numbers.
-/

noncomputable section

namespace LMOV

open Homfly
open scoped Manifold

/-- **Integrality of the Ooguri–Vafa BPS numbers of links** (Liu–Peng).

Route: Liu and Peng's two theorems, on the existence of the numbers and on integrality, are together
`LMOV.integrality_proved`; the numbers are unique by `LMOV.IsBPSNumbers.unique`.  There the theorem
of Alexander is `Knot.IntFramedLink.exists_isFramedClosure`, Lemma 3.3 of Lin and Zheng is
`QuantumInvariant.braidValue_eq_skeinTrace_aistonMorton`, and the lemma on expansions of series is
`LMOV.Cumulant.cumulant_symmetryFactor_mul_coeff_exp`.  Departures: the order of the poles comes
from congruences of skein relations (`LMOV.Assembly.hasRootBounds_of_isColouredHomfly`) and not from
cut-and-join equations and the formula of Mariño and Vafa; integrality comes from valuation rings at
the primes (`LMOV.Assembly.bps_mem_primeRing`) and not from the ring of the functions `T` and the
lemma on multiple covers.  What stands for each of the other lemmas of the source is listed at
`LMOV.integrality_proved`. -/
theorem bpsNumbers_integral_proved {k : ℕ} (hk : 0 < k)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    ∃ W f P : (Fin k → YoungDiagram) → AQField,
      IsColouredHomfly L W ∧ IsFreeEnergyFamily W f ∧ IsBPSFamily f P ∧
      (∀ W' f' P', IsColouredHomfly L W' → IsFreeEnergyFamily W' f' → IsBPSFamily f' P' →
        W' = W ∧ f' = f ∧ P' = P) ∧
      ∀ B : Fin k → YoungDiagram, B ≠ (fun _ => ⊥) →
        ∃ N : ℕ × ℤ →₀ ℚ, IsBPSNumbers (P B) N ∧ (∀ N', IsBPSNumbers (P B) N' → N' = N) ∧
          ∀ (g : ℕ) (j : ℤ), ∃ n : ℤ, N (g, j) = n := by
  obtain ⟨W, f, P, hW, hf, hP, huniq, hB⟩ := integrality_proved hk L
  refine ⟨W, f, P, hW, hf, hP, huniq, fun B hB' => ?_⟩
  obtain ⟨N, hN⟩ := hB B hB'
  exact ⟨_, hN, fun N' hN' => hN'.unique hN,
    fun g j => ⟨N (g, j), Finsupp.mapRange_apply ..⟩⟩

end LMOV
