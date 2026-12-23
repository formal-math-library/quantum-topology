/-
The Hopf link closed by the wheeled doubled strut.
-/
import Canon.Aarhus.Proofs.RationalSurgery.Chains
import Canon.Aarhus.Proofs.RationalSurgery.HopfValue

/-!
# The Hopf link closed by the wheeled doubled strut
-/

open scoped Manifold

namespace Aarhus

open Jacobi Kontsevich

/-- The Hopf link with framings one is closed by the wheeled doubled strut,
the framings joined to the circles. -/
theorem wheeledHopf_connectedSum_mem_closurePairs
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2} (hL : L.IsotopicB hopfLink) (d : ℕ) :
    (wheeledSymmetrization ℂ 2 (doubledColours ℂ (halfStrutPower ℂ d)),
      (ChordDiagram.Space.Completed.connectedSum 0 (framedIntegral.expTheta ((1 : ℂ) / 2))
        (ChordDiagram.Space.Completed.connectedSum 1 (framedIntegral.expTheta ((1 : ℂ) / 2))
          (framedLinkIntegral ⟨L, fun _ => 0⟩)) d : ChordDiagram.Space ℂ 2)) ∈ closurePairs 2 := by
  convert framedLinkIntegral_hopfLink_one_mem_closurePairs hL d using 3
  obtain ⟨D, hD, hDm⟩ := L.exists_isotopic_isMorse
  rw [framedLinkIntegral_eq_finalFramedIntegral ⟨L, fun _ => 0⟩ hD hDm,
    framedLinkIntegral_eq_finalFramedIntegral ⟨L, fun _ => 1⟩ hD hDm,
    finalFramedIntegral_eq_foldr_toFramed, finalFramedIntegral_eq_foldr_toFramed]
  simp [show List.finRange 2 = [0, 1] from rfl, framedIntegral.expTheta_zero,
    ChordDiagram.Space.Completed.connectedSum_one]

end Aarhus
