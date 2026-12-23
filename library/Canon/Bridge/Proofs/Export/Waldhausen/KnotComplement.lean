/-
Knot complements: asphericity and universal covers.
-/
import Canon.Bridge.Proofs.SmoothKnot
import Canon.Other.Proofs.Manifold.Aspherical.Proofs
import Canon.Topology.EilenbergMacLane
import Canon.Topology.UniversalCover

/-!
# Complements of parametrized knots in the 3-sphere

Spaces of type `(π, 1)` and universal covers of the two parts of the library agree, so the complement of a
parametrized knot of the 3-sphere is aspherical and universally covered by `ℝ³`.

## Main results

* `Export.isEilenbergMacLaneOneB_of_other`
* `Export.isUniversalCovering_of_other`
* `Export.knotComplement_aspherical`
-/

open scoped Manifold ContDiff Topology
open Metric

namespace Export

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

/-- A space of type `(π, 1)` in the other part of the library is one in the sense of
`IsEilenbergMacLaneOneB`. -/
theorem isEilenbergMacLaneOneB_of_other {G : Type*} [Group G]
    (h : Canon.IsEilenbergMacLaneSpaceOne G X) : IsEilenbergMacLaneOneB G X :=
  ⟨h.pathConnectedSpace, fun x => ⟨h.nonempty_mulEquiv x,
    fun n hn => h.subsingleton_homotopyGroup n hn x⟩⟩

/-- A universal cover in the other part of the library is a surjective universal covering, pointed at any
point of its total space. -/
theorem isUniversalCovering_of_other {p : E → X} (h : Canon.IsUniversalCover p) :
    Function.Surjective p ∧ ∀ e, IsUniversalCovering p e (p e) :=
  ⟨h.surjective, fun _ => ⟨h.isCoveringMap, h.simplyConnectedSpace, rfl⟩⟩

/-- The complement of a parametrized knot in the 3-sphere is, at every base point, of type
`(π₁, 1)`, and `ℝ³` covers it universally. -/
theorem knotComplement_aspherical
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∀ x : ↥(K.carrierᶜ : Set _), IsEilenbergMacLaneOneB
        (FundamentalGroup ↥(K.carrierᶜ : Set _) x) ↥(K.carrierᶜ : Set _)) ∧
      ∃ p : EuclideanSpace ℝ (Fin 3) → ↥(K.carrierᶜ : Set _),
        Function.Surjective p ∧ ∀ e, IsUniversalCovering p e (p e) := by
  obtain ⟨h, p, hp⟩ :=
    Canon.knot_complement_aspherical_proved K.carrier K.isSmoothKnot_carrier
  exact ⟨fun x => isEilenbergMacLaneOneB_of_other (h x), p, isUniversalCovering_of_other hp⟩

end Export
