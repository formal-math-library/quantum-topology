/-
Open sets of bare maps contain isomorphic maps together.
-/
import Canon.Lemmas.BareCurves.MapTopology

/-!
# Isomorphic maps in the topology of bare maps

## Main result

* `BareCurves.mem_of_isIsomorphic`: open sets contain isomorphic maps together.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type} [TopologicalSpace T]
  {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J : T → EndoField E X}

/-- Open sets of nearly holomorphic maps contain isomorphic maps together. -/
theorem mem_of_isIsomorphic {L : Set X} {G : Set (T × BareMap L)} (hG : IsOpen[mapTopology σ J L] G)
    {t : T} {u v : BareMap L} (hu : (t, u) ∈ G) (huv : u.IsIsomorphic v)
    (hv : IsNearlyHolomorphic (σ t) (J t) v) : (t, v) ∈ G := by
  obtain ⟨e, he, hve⟩ := huv
  have h1 : pure (t, (⟨v, e⟩ : Σ v : BareMap L, u.carrier → v.carrier)) ≤
      𝓝 t ×ˢ nearly (σ t) (J t) u ∅ := by
    rw [← prod_pure_pure]
    exact prod_mono (pure_le_nhds t) (le_inf (BareMap.pure_le_exactApproach he hve ∅)
      (le_principal_iff.2 (mem_pure.2 hv)))
  exact mem_pure.1 (h1 (hG (t, u) hu ∅))

end BareCurves
