/-
A curve that contains a graph over an embedded curve is the graph.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.GraphImage

/-!
# Curves that contain a graph

A small normal field along an embedded holomorphic curve moves it to a surface.  If the surface is
part of a holomorphic curve, then it is all of it.

## Main results

* `EmbeddedContact.exists_forall_bijOn`: the correspondence of the punctured surfaces is bijective.
-/

universe u

open Complex FarFloer.Taubes Filter Function Manifold Manifold3 Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {E : TangentBundle (𝓡 3) M → M} {u : Parametrisation M}
  {τ : u.Domain → ℤˣ} {l : u.Domain → ℤ} {f : u.Domain → ℝ × Space} {Y : u.Domain → ℂ}
  {T : u.Domain → ℂ →L[ℝ] ℂ} {A : u.Domain → ℝ → ℂ →L[ℝ] ℂ}

/-- **A curve that contains a graph** is the graph. -/
theorem exists_forall_bijOn (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E) (hu : IsFramedCurve α J u τ l f Y T A)
    (hi : InjOn u.map u.interior) : ∃ r₀ > 0, ∀ g : u.Domain → ℂ,
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g u.interior → (∀ z ∈ u.interior, ‖g z‖ ≤ r₀) →
      ∀ (α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (X' : M → ℝ × Space →L[ℝ] ℝ × Space)
        (v : Parametrisation M) (φ : u.Domain → v.Domain), v.IsTamedCurve α' X' →
        IsCarried (moved E u (frameSection α J u f g ())) v φ → BijOn φ u.interior v.interior := by
  obtain ⟨r₁, hr₁, h1⟩ := exists_forall_isProper hα hn hJ hE hu
  have hu' := hu.isCurve.isTamedCurve hα hJ
  obtain ⟨-, hT2, -, -, -, -, -, z₀, hz₀, -⟩ := id hu'
  obtain ⟨r₂, hr₂, h2⟩ := exists_forall_eq_of_map_eq hα hn hJ hE hu hi |(u.map z₀).1|
  refine ⟨min r₁ (r₂ / 2), lt_min hr₁ (half_pos hr₂), fun g hg hgr α' X' v φ hv hφ => ?_⟩
  set w := moved E u (frameSection α J u f g ())
  obtain ⟨h3, h4⟩ := h1 g hg (fun z hz => (hgr z hz).trans (min_le_left _ _)) α' X' v φ hv hφ
  have hg' (z) (hz : z ∈ u.interior) : ‖g z‖ < r₂ :=
    ((hgr z hz).trans (min_le_right _ _)).trans_lt (half_lt_self hr₂)
  have := hv.2.1
  refine Topology.bijOn_of_tendsto_ultrafilter hu'.isOpen_interior hu'.isPreconnected_interior
    hv.isPreconnected_interior hφ.mapsTo (fun z hz => (h3 z hz).map_nhds_eq')
      (fun z hz => (h3 z hz).exists_injOn) h4 hz₀ fun z hz hzz => ?_
  have h5 : w.map z = w.map z₀ := by rw [← hφ.map_apply z hz, hzz, hφ.map_apply z₀ hz₀]
  exact congrArg Prod.fst (h2 z hz z₀ hz₀ le_rfl (g z) (g z₀) (hg' z hz) (hg' z₀ hz₀) h5)

end EmbeddedContact
