/-
Closed connected 3-manifolds are glued along framed links in the sphere.
-/
import Canon.Bridge.Proofs.CassonGordon.ThreeManifoldBounds

/-!
# Gluings along framed links

By Lickorish and Wallace a closed connected oriented 3-manifold is homeomorphic to a surgery on a
framed link, so diffeomorphic to it, and the gluing of the surgery is one of the manifold.

## Main results

* `Canon.SpinModular.exists_isSurgeryGluing`
-/

open scoped Manifold ContDiff

noncomputable section

namespace Canon.SpinModular

/-- A closed connected oriented 3-manifold is glued along a framed link in the sphere. -/
theorem exists_isSurgeryGluing (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier] :
    ∃ (F : SpatialFramedLink) (τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (ψ : SphereThree → M.carrier) (σ : Fin F.numComponents → ℝ × ℂ → M.carrier),
      F.toLink.HasTubeFramings τ F.framingNumber ∧
        F.toLink.IsSurgeryGluing M.orientation τ ψ σ := by
  obtain ⟨L, N, ⟨F, -, τ, ψ, σ, hτ, g⟩, hN⟩ := lickorish_wallace_proved M
  obtain ⟨f, hf⟩ := hN.symm
  have : ConnectedSpace N.carrier := f.symm.surjective.connectedSpace f.symm.continuous
  obtain ⟨φ, hφ⟩ := exists_diffeomorph_of_homeomorph N.orientation M.orientation f hf
  exact ⟨F, τ, _, _, hτ, g.comp_diffeomorph φ hφ⟩

end Canon.SpinModular
