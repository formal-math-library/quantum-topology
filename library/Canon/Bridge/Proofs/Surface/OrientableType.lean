/-
Orientability of surfaces of finite type in the other part of the library.
-/
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Lemmas.Surface.BordismModel
import Canon.Other.Proofs.Lemmas.Manifold.Open.EuclideanSubset

/-!
# Orientability of compact surfaces of finite type

A compact surface of finite type is an orientable manifold with boundary in the sense of the
other part of the library.

## Main results

* `Surface.IsOfType.isOrientableManifold_other`
-/

noncomputable section

open Set Topology Metric
open scoped Manifold ContDiff

/-- A compact surface of finite type is an orientable manifold with boundary in the other
part of the library. -/
theorem Surface.IsOfType.isOrientableManifold_other {S : Type*} [TopologicalSpace S] {g n : ℕ}
    (h : Surface.IsOfType S g n 0) : Canon.IsOrientableManifold 2 S := by
  obtain ⟨N, W, ⟨e⟩⟩ := h.exists_bordism
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology W.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) W.carrier
  have : IsManifold (𝓡∂ 2) 1 W.carrier := IsManifold.of_le (n := ∞) (by simp)
  exact (Bridge.isOrientableManifold_of_isOrientableB_halfSpace ⟨W.orientation⟩).of_homeomorph e

end
