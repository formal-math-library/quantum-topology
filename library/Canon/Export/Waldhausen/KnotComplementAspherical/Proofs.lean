/-
Knot complements are aspherical: proof.
-/
import Canon.Export.Waldhausen.KnotComplementAspherical.Statements
import Canon.Bridge.Proofs.Export.Waldhausen.KnotComplement

/-!
# Asphericity of knot complements and their universal cover: the proof
-/

open scoped Manifold Topology
open Metric

namespace Export

/-- The complement of a smooth knot in the 3-sphere is aspherical and universally covered by
`ℝ³`.

Route: the theorem `Canon.knot_complement_aspherical_proved`, applied to the carrier of the
knot (`Knot.Link.isSmoothKnot_carrier`) and carried over by `Export.knotComplement_aspherical`;
that theorem gets the cover from Waldhausen's hierarchies and asphericity from the cover, without
the sphere theorem. Path connectedness and the vanishing of the higher groups are read off, the
first as the base of a surjection from a path-connected space. -/
theorem knot_complement_aspherical_proved
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∀ x : ↥(K.carrierᶜ),
        IsEilenbergMacLaneOneB (FundamentalGroup ↥(K.carrierᶜ) x) ↥(K.carrierᶜ)) ∧
      (PathConnectedSpace ↥(K.carrierᶜ) ∧
        ∀ (n : ℕ), 2 ≤ n → ∀ x : ↥(K.carrierᶜ), Subsingleton (π_ n ↥(K.carrierᶜ) x)) ∧
      ∃ (p : EuclideanSpace ℝ (Fin 3) → ↥(K.carrierᶜ)) (e₀ : EuclideanSpace ℝ (Fin 3))
        (x₀ : ↥(K.carrierᶜ)), IsUniversalCovering p e₀ x₀ ∧ Function.Surjective p := by
  obtain ⟨h, p, hs, hp⟩ := knotComplement_aspherical K
  refine ⟨h, ⟨(h (p 0)).1, fun n hn x => ?_⟩, p, 0, p 0, hp 0, hs⟩
  exact ((h x).2 x).2 n hn

end Export
