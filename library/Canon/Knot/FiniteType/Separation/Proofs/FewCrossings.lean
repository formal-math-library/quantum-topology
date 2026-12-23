/-
Vassiliev invariants detect the unknot among the knots with at most eight crossings.
-/
import Canon.JonesUnknot.Proofs.FewCrossings.UpToEight
import Canon.Knot.FiniteType.Separation.Proofs.JonesConsequences

/-!
# Vassiliev invariants and knots with few crossings

The Jones polynomial detects the unknot up to eight crossings and is determined by the rational
Vassiliev invariants, so these invariants detect the unknot up to eight crossings.  This is a
partial result towards Vassiliev's conjecture for the unknot, not a proof of it.
-/

open scoped Manifold
open Metric

namespace ConjectureProofs.Separation

open Knot

/-- Vassiliev's conjecture for the unknot holds for the knots with at most eight crossings. -/
theorem isotopic_unknot_of_forall_isVassilievOfOrderLE_of_crossingNumber_le_eight
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hL : K.IsotopicB L.toSphere) (hc : crossingNumber L ≤ 8)
    (h : ∀ (A : Type) [AddCommGroup A] (d : ℕ)
      (v : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → A),
      Link.IsVassilievOfOrderLE d v → v K = v unknot.toSphere) :
    K.IsotopicB unknot.toSphere := by
  obtain ⟨P, o, hP⟩ := Diagram.PD.exists_isDiagramOfSphere_link K
  exact ConjectureProofs.JonesUnknot.isotopic_unknot_of_jones_eq_one_of_crossingNumber_le_eight
    K L hL hc P o hP (jones_eq_one_of_forall_isVassilievOfOrderLE (fun d v => h ℚ d v) hP)

end ConjectureProofs.Separation
