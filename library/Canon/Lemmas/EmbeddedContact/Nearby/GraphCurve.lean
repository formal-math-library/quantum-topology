/-
Small complex graphs over an embedded holomorphic curve are holomorphic curves.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.MovedEnds
import Canon.Lemmas.EmbeddedContact.Nearby.SurfaceCurve

/-!
# Complex graphs are curves

A small normal field along an embedded holomorphic curve moves it to an immersed surface.  If the
tangent planes of this surface are complex for a nearby structure, and the field tends to zero at
the punctures, then the surface is a holomorphic curve for this structure, with the same ends.

## Main result

* `EmbeddedContact.exists_forall_isTamedCurve`
-/

universe u

open FarFloer.Taubes Filter Function Manifold Manifold3 Set Topology
open scoped ContDiff

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {E : TangentBundle (𝓡 3) M → M} {u : Parametrisation M}
  {τ : u.Domain → ℤˣ} {l : u.Domain → ℤ} {f : u.Domain → ℝ × Space} {Y : u.Domain → ℂ}
  {T : u.Domain → ℂ →L[ℝ] ℂ} {A : u.Domain → ℝ → ℂ →L[ℝ] ℂ} {P N : Set M →₀ ℕ}

/-- **Small complex graphs** over a curve are curves with the same ends. -/
theorem exists_forall_isTamedCurve (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E) (hu : IsFramedCurve α J u τ l f Y T A)
    (hi : InjOn u.map u.interior) (hPN : u.HasEnds α P N) : ∃ r₀ > 0,
    ∀ (α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (X' : M → ℝ × Space →L[ℝ] ℝ × Space),
      IsContactForm o α' → IsTamedStructure α' X' →
      (∀ C ∈ (P + N).support, ∀ σ, ∃ K Φ, Ends.IsFibredChart α' X' σ C K Φ ∧ ∀ n,
        Ends.IsNondegenerateTube n K) → ∀ g : u.Domain → ℂ,
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g u.interior → (∀ z ∈ u.interior, ‖fieldJet Y g z‖ ≤ r₀) →
      (∀ p ∈ u.punctures, Tendsto (fieldJet Y g) (𝓝[≠] p) (𝓝 0)) →
      HasComplexPlanes X' (moved E u (frameSection α J u f g ())) →
        ∃ (v : Parametrisation M) (φ : u.Domain → v.Domain), v.IsTamedCurve α' X' ∧
          v.HasEnds α' P N ∧ (∀ ζ ∈ v.interior, Injective (curveDeriv v ζ)) ∧
          BijOn φ u.interior v.interior ∧
          IsCarried (moved E u (frameSection α J u f g ())) v φ := by
  obtain ⟨r₀, hr₀, h⟩ := exists_forall_isEnd_moved hα hn hJ hE hu hi
  refine ⟨r₀, hr₀, fun α' X' hα' hX' hch g hg hgr hg0 hc => ?_⟩
  obtain ⟨hw, hw', ⟨z₀, hz₀, h0⟩, hend⟩ := h g hg hgr hg0
  obtain ⟨σ, C, k, he, hP, hN⟩ := hPN
  set w := moved E u (frameSection α J u f g ())
  have : CompactSpace w.Domain := hu.isCurve.1
  have : T2Space w.Domain := hu.isCurve.2.1
  have : ConnectedSpace w.Domain := hu.isCurve.2.2.1
  have : IsManifold 𝓘(ℂ) ω w.Domain := hu.isCurve.2.2.2.1
  exact hc.exists_isTamedCurve hα hα' hX'.toIsInvariantStructure hw hw' hz₀ h0
    ⟨σ, C, k, fun p hp => hend p hp _ _ _ (he p hp), hP, hN⟩ hch

end EmbeddedContact
