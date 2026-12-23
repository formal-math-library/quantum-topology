/-
Level functions given near their sublevel sets.
-/
import Canon.Lemmas.Checks.Tunnels.Aligned
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Extension of level functions

A function near a closed set `N` of a compact manifold which is at most one exactly on `N`, vanishes
exactly on a subset `X` and has no critical points in `N` off `X` agrees near `N` with a level
function of `X` on the whole manifold.

## Main results

* `Checks.Tunnels.exists_isLevelFunction_of_local`: the extension.
* `Checks.Tunnels.mfderiv_ne_zero_of_curve`: a function which changes along a curve has no critical
  point.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.Tunnels

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A function with nonzero derivative along a curve has nonzero differential. -/
theorem mfderiv_ne_zero_of_curve {r : M → ℝ} {γ : ℝ → M} {s c : ℝ}
    (hr : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) r (γ s)) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ s)
    (hc : c ≠ 0) (h : HasDerivAt (r ∘ γ) c s) : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) r (γ s) ≠ 0 := by
  intro h0
  have h1 := h.hasFDerivAt.hasMFDerivAt.mfderiv
  rw [mfderiv_comp s hr hγ, h0] at h1
  have h2 : ContinuousLinearMap.toSpanSingleton ℝ c (1 : ℝ) = 0 :=
    (DFunLike.congr_fun h1 (1 : ℝ)).symm
  exact hc (by simpa using h2)

/-- A level function near its sublevel set extends to the whole manifold. -/
theorem exists_isLevelFunction_of_local [T2Space M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
    {X N O : Set M} {r : M → ℝ} (hO : IsOpen O) (hN : IsClosed N) (hNO : N ⊆ O)
    (hc : ∀ x ∈ O, ContinuousAt r x) (h0 : ∀ x ∈ O, 0 ≤ r x) (hX : ∀ x ∈ O, (r x = 0 ↔ x ∈ X))
    (hXN : X ⊆ N) (h1 : ∀ x ∈ O, (r x ≤ 1 ↔ x ∈ N))
    (hs : ∀ x ∈ O, x ∉ X → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ r x)
    (hd : ∀ x ∈ N, x ∉ X → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) r x ≠ 0) :
    ∃ r' : M → ℝ, IsLevelFunction X 1 r' ∧ {x | r' x ≤ 1} = N := by
  obtain ⟨b, hb0, hb1, hb⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := ⊤)
    hO.isClosed_compl hN (disjoint_compl_left_iff_subset.2 hNO)
  have hbO : ∀ x ∉ O, ∀ᶠ y in 𝓝 x, b y * r y + (1 - b y) * 2 = 2 := fun x hx => by
    filter_upwards [(eventually_nhdsSet_iff_forall.1 hb0) x hx] with y hy
    rw [hy]
    ring
  have hbN : ∀ x ∈ N, ∀ᶠ y in 𝓝 x, b y * r y + (1 - b y) * 2 = r y := fun x hx => by
    filter_upwards [(eventually_nhdsSet_iff_forall.1 hb1) x hx] with y hy
    rw [hy]
    ring
  have hbig : ∀ x ∉ N, 1 < b x * r x + (1 - b x) * 2 := fun x hx => by
    by_cases hxO : x ∈ O
    · have h2 : 1 < r x := not_le.1 fun h => hx ((h1 x hxO).1 h)
      rcases (hb x).1.eq_or_lt with h3 | h3
      · rw [← h3]
        norm_num
      · nlinarith [(hb x).2]
    · rw [(hbO x hxO).self_of_nhds]
      exact one_lt_two
  have hle : ∀ x, b x * r x + (1 - b x) * 2 ≤ 1 ↔ x ∈ N := fun x =>
    ⟨fun h => by_contra fun hx => (hbig x hx).not_ge h, fun hx => by
      rw [(hbN x hx).self_of_nhds]
      exact (h1 x (hNO hx)).2 hx⟩
  refine ⟨fun x => b x * r x + (1 - b x) * 2, ⟨one_pos, ?_, fun x => ?_, fun x => ?_,
    fun x hx => ?_, fun x hx hx1 => ?_⟩, Set.ext hle⟩
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ O
    · have hbc : ContinuousAt b x := b.contMDiff.continuous.continuousAt
      exact (hbc.mul (hc x hx)).add ((continuousAt_const.sub hbc).mul continuousAt_const)
    · exact continuousAt_const.congr ((hbO x hx).mono fun _ h => h.symm)
  · by_cases hx : x ∈ N
    · rw [(hbN x hx).self_of_nhds]
      exact h0 x (hNO hx)
    · exact (one_pos.trans (hbig x hx)).le
  · by_cases hx : x ∈ N
    · rw [(hbN x hx).self_of_nhds]
      exact hX x (hNO hx)
    · exact iff_of_false (one_pos.trans (hbig x hx)).ne' fun h => hx (hXN h)
  · by_cases hxO : x ∈ O
    · have hbc : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ b x := b.contMDiff x
      exact (hbc.mul (hs x hxO hx)).add ((contMDiffAt_const.sub hbc).mul contMDiffAt_const)
    · exact contMDiffAt_const.congr_of_eventuallyEq (hbO x hxO)
  · have hxN := (hle x).1 hx1
    rw [(show (fun x => b x * r x + (1 - b x) * 2) =ᶠ[𝓝 x] r from hbN x hxN).mfderiv_eq]
    exact hd x hxN hx

end Checks.Tunnels

end
