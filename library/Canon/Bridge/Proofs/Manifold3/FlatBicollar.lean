/-
A closed surface with flat charts in a 3-manifold is locally bicollared.
-/
import Canon.Lemmas.Manifold3.FlatSides
import Canon.Lemmas.TopManifold.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Bicollar.Sides
import Canon.Other.Proofs.Lemmas.Manifold.FlatSurface
import Canon.Other.Proofs.Lemmas.Manifold.HalfSpace

/-!
# Flat charts give a local bicollar

## Main results

* `TopManifold.isLocallyBicollared_of_hasFlatChartAt`
-/

noncomputable section

open Set Topology Metric

namespace TopManifold

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- A closed set with flat charts at all its points is locally bicollared. -/
theorem isLocallyBicollared_of_hasFlatChartAt [T2Space M] [SecondCountableTopology M]
    (hS : IsClosed S) (h : ∀ x ∈ S, HasFlatChartAt 3 2 S x) :
    Canon.IsLocallyBicollared S := by
  refine (Canon.isProperlyEmbeddedSurface_of_charts hS fun p hp => ?_).isLocallyBicollared
  obtain ⟨Φ, hx, hΦ⟩ := (h p hp).exists_isFlatChart
  refine ⟨(Φ.transHomeomorph Canon.planeProdLine.symm).trans
    (Canon.euclideanToHalfSpace.prod (OpenPartialHomeomorph.refl ℝ)), ?_, fun x hxs => ?_⟩
  · simp [hx, Canon.euclideanToHalfSpace]
  · have hx' : x ∈ Φ.source := hxs.1
    rw [hΦ x hx']
    rfl

end TopManifold
