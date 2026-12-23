import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Knot.Hyperbolic
import Canon.Lemmas.Knot.IsotopyExtensionSphere

/-!
# Complements of isotopic links

* `Knot.Link.IsotopicB.nonempty_homeomorph_complement`: isotopic links of the 3-sphere have
  homeomorphic complements.
-/

noncomputable section

open Set Topology
open scoped Manifold

namespace Knot.Link

variable {n : ℕ} {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- Isotopic links of the 3-sphere have homeomorphic complements. -/
theorem IsotopicB.nonempty_homeomorph_complement
    {L' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : L.IsotopicB L') : Nonempty (↥L.complement ≃ₜ ↥L'.complement) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨φ, hφ⟩ := h.coarseEquivalent_carrier_sphere
  refine ⟨φ.subtype fun x => ?_⟩
  show x ∉ L.carrier ↔ φ x ∉ L'.carrier
  rw [← hφ, φ.injective.mem_set_image]

end Knot.Link

end
