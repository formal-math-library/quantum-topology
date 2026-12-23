/-
Local degree one at a fixed point, read in another chart.
-/
import Canon.Bridge.Proofs.Manifold.LocalDegree
import Canon.Lemmas.Topology.LocalDegreeConj

/-!
# Local degree one at a fixed point does not depend on the chart

## Main result

* `Bridge.otherPreservingAt_conj`: a map that fixes a point and has local degree one there on all
  small spheres keeps this property when it is read in another chart.
-/

open Filter Topology

namespace Bridge

/-- Local degree one on small spheres at a fixed point does not depend on the chart. -/
theorem otherPreservingAt_conj {n : ℕ}
    {τ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ τ.source) (h : Canon.IsOrientationPreservingAt g p) (hgp : g p = p)
    (hc : ∀ᶠ y in 𝓝 p, ContinuousAt g y) :
    Canon.IsOrientationPreservingAt (τ ∘ g ∘ τ.symm) (τ p) :=
  otherPreservingAt_of_preservingAt <| (preservingAt_of_otherPreservingAt hc h).conj_of_leftInverse
    (h := τ) (h' := τ.symm) hgp (τ.eventually_left_inverse hp)
    (τ.eventually_right_inverse (τ.map_source hp))
    ((τ.open_source.eventually_mem hp).mono fun _ h => τ.continuousAt h)
    ((τ.open_target.eventually_mem (τ.map_source hp)).mono fun _ h => τ.continuousAt_symm h)

end Bridge
