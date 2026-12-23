/-
The Poincaré sphere has Rokhlin invariant one.
-/
import Canon.Lemmas.FloerTheory.PoincareFilling.Proofs.EightBrieskorn
import Canon.Lemmas.Manifold3.Brieskorn.Connected
import Canon.Lemmas.Manifold3.EightResolution.HomologySphere
import Canon.Manifold3.Rokhlin

/-!
# The Rokhlin invariant of the Poincaré sphere

The points of the unit sphere of `ℂ³` with `z₀² + z₁³ + z₂⁵ = 0` form an integral homology sphere of
Rokhlin invariant one: it bounds the minimal resolution of the singular point, which has a spin
structure and the signature of the form `E₈`.

## Main results

* `Manifold3.exists_isRokhlinInvariantMod2_one_homeomorph_brieskornLink`.
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- The Brieskorn manifold of the exponents `2, 3, 5` is an integral homology sphere of Rokhlin
invariant one. -/
theorem exists_isRokhlinInvariantMod2_one_homeomorph_brieskornLink :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M),
      IsRokhlinInvariantMod2 o 1 ∧ Nonempty (M ≃ₜ brieskornLink ![2, 3, 5]) := by
  obtain ⟨T, hF, hR⟩ := EightResolution.exists_resolution
  obtain ⟨W, hconn, p₀, σ, F, τ, k, hσ, hk, hs⟩ := T.exists_filling hF hR
  refine ⟨T.Link, inferInstance, inferInstance, inferInstance, T.linkOrientation,
    ⟨T.isIntegralHomologySphere_link, inferInstance, p₀, σ, W.carrier, inferInstance,
      inferInstance, inferInstance, hconn, W.orientation, W.outEnd, F, τ, k, inferInstance,
      inferInstance, BordismB.contMDiff_outEnd W, hσ, hs, ?_⟩, ?_⟩
  · rcases hk with rfl | rfl
    · simp
    · rw [Int.cast_neg, Int.cast_one, ZMod.neg_eq_self_mod_two]
  · obtain ⟨_, _, o, h⟩ := exists_isBrieskornManifold (p := ![2, 3, 5]) (by decide)
    have := h.connectedSpace (by decide) (by unfold Pairwise; decide)
    obtain ⟨Φ, -⟩ := T.exists_diffeomorph_of_isBrieskornManifold h
    exact ⟨Φ.toHomeomorph⟩

end Manifold3
