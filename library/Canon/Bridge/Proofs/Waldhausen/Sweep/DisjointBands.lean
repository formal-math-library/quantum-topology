import Canon.Bridge.Proofs.Waldhausen.Sweep.LevelBand
import Canon.Bridge.Proofs.Waldhausen.Sweep.Main

/-!
# Disjoint bands from compressing discs on both sides

The two loops found by the sweep lie in two levels of one height, so the bands about them have
disjoint cores; each is essential in the surface and null in its side.

## Main results

* `WaldhausenSphere.Sweep.exists_disjoint_bands_of_discs`
-/

open Set Metric Function Canon Manifold3.Sweep
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere.Sweep

/-- A band about a loop spanning no disc in the surface is essential, and it is null in every
set in which the loop spans one. -/
theorem isEssential_and_isNullIn_of_core_eq {N : Type*} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ} {u : ℂ → N} {S : Set N}
    (hu : ContinuousOn u (sphere 0 1)) (hi : InjOn u (sphere 0 1))
    (hn : ¬SpansIn u {x | h x = 0}) (hs : SpansIn u S) (b : Band h)
    (hb : b.core = u '' sphere 0 1) : b.IsEssential ∧ b.IsNullIn S := by
  have hsub : sphere (0 : ℂ) 1 ⊆ {z | ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2} := fun z hz =>
    Band.norm_mem (mem_sphere_zero_iff_norm.1 hz)
  have hbc := b.contMDiffOn.continuousOn.mono hsub
  refine ⟨fun hnull => hn ?_, hs.of_image_subset hu hi hbc hb.subset⟩
  have : SpansIn b.toFun {x | h x = 0} := (b.isNullIn_iff_nullhomotopic Subset.rfl).2 hnull
  exact this.of_image_subset hbc (b.injOn.mono hsub) hu hb.superset

/-- A bounded connected regular zero set in space with four circle maps without a lifting
combination and compressing discs on both sides has disjoint essential bands null in opposite
sides. -/
theorem exists_disjoint_bands_of_discs (G : RegularFunction)
    (hb : Bornology.IsBounded {x | G.toFun x = 0}) (hc : IsConnected {x | G.toFun x = 0})
    {e : Fin 4 → G.ZeroSet → Circle} (he : ∀ j, Continuous (e j))
    (hind : ∀ n : Fin 4 → ℤ, n ≠ 0 → ¬HasLift (combination e n) univ)
    {D₀ D₁ : ℂ → EuclideanSpace ℝ (Fin 3)}
    (hD₀ : IsCompressingDisc G {x | G.toFun x ≤ 0} D₀)
    (hD₁ : IsCompressingDisc G {x | 0 ≤ G.toFun x} D₁) :
    ∃ a b : Band G.toFun, a.IsEssential ∧ b.IsEssential ∧ a.IsNullIn {x | 0 ≤ G.toFun x} ∧
      b.IsNullIn {x | G.toFun x ≤ 0} ∧ Disjoint a.core b.core := by
  have hY : IsCompact {x | G.toFun x = 0} := Metric.isCompact_of_isClosed_isBounded
    (isClosed_eq G.contDiff.continuous continuous_const) hb
  obtain ⟨g, hg, c, d, hcd, ⟨hreg, u, hu, hi, huc, hun, hus⟩,
    ⟨hreg', v, hv, hi', hvd, hvn, hvs⟩⟩ := exists_disjoint_loops_of_discs G hb hc he hind hD₀ hD₁
  obtain ⟨b, hbu⟩ := exists_band_of_level G hY hg hreg hu hi huc
  obtain ⟨a, hav⟩ := exists_band_of_level G hY hg hreg' hv hi' hvd
  obtain ⟨hbe, hbn⟩ := isEssential_and_isNullIn_of_core_eq hu hi hun hus b hbu
  obtain ⟨hae, han⟩ := isEssential_and_isNullIn_of_core_eq hv hi' hvn hvs a hav
  refine ⟨a, b, hae, hbe, han, hbn, ?_⟩
  rw [hav, hbu, disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
  exact hcd ((huc w hw).2.symm.trans ((congrArg g e).trans (hvd z hz).2))

end WaldhausenSphere.Sweep
