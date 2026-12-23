/-
An equation of the boundary of a compact surface which is the collar coordinate near it.
-/
import Canon.Lemmas.DefectTQFT.Manifold.HalfLineRate
import Canon.Lemmas.Manifold.CollarFunction
import Canon.Lemmas.Manifold.SurfaceCollar
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# An equation of the boundary

A compact surface has a regular equation of its boundary, positive inside, which along a collar
`c : [0, ∞) × ∂F → F` is the coordinate of the half line as long as this is at most a half.

## Main results

* `Manifold.exists_boundaryEquation`: the equation, with its collar.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- A smooth profile which is the identity up to a half, positive on the positive reals and `1`
from `1` on. -/
theorem exists_collarProfile : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ s ≤ 1 / 2, θ s = s) ∧
    (∀ s, 0 < s → 0 < θ s) ∧ ∀ s, 1 ≤ s → θ s = 1 := by
  refine ⟨fun s => (1 - Real.smoothTransition (2 * s - 1)) * s + Real.smoothTransition (2 * s - 1),
    ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · have hφ : ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition (2 * s - 1) :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
    exact ((contDiff_const.sub hφ).mul contDiff_id).add hφ
  · simp [Real.smoothTransition.zero_of_nonpos (show 2 * s - 1 ≤ 0 by linarith)]
  · have h0 := Real.smoothTransition.nonneg (2 * s - 1)
    have h1 := Real.smoothTransition.le_one (2 * s - 1)
    rcases h0.eq_or_lt with h | h
    · simp [← h, hs]
    · have : 0 ≤ (1 - Real.smoothTransition (2 * s - 1)) * s :=
        mul_nonneg (by linarith) hs.le
      show 0 < _ + _
      linarith
  · simp [Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 * s - 1 by linarith)]

/-- A compact surface has a regular equation of the boundary which is the coordinate along a
collar, near the boundary. -/
theorem exists_boundaryEquation (F : Type*) [TopologicalSpace F] [T2Space F] [CompactSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary F) :=
      BoundaryChart.boundaryChartedSpace 2 F
    haveI : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary F) := BoundaryChart.isManifold_boundary 2 F
    ∃ (η : F → ℝ) (c : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary F → F),
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c ∧ Injective c ∧
      (∀ b, c (halfLineMk 0, b) = b) ∧
      (∀ t b, 0 < halfLineCoord t → (𝓡∂ 2).IsInteriorPoint (c (t, b))) ∧
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ η ∧ (∀ x, 0 ≤ η x) ∧
      (∀ x, η x = 0 ↔ x ∈ (𝓡∂ 2).boundary F) ∧
      (∀ x ∈ (𝓡∂ 2).boundary F, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) η x ≠ 0) ∧
      ∀ p, halfLineCoord p.1 ≤ 1 / 2 → η (c p) = halfLineCoord p.1 := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary F) :=
    BoundaryChart.boundaryChartedSpace 2 F
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary F) := BoundaryChart.isManifold_boundary 2 F
  have : CompactSpace ((𝓡∂ 2).boundary F) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := F) (n := ∞) (by simp)).isCompact
  obtain ⟨c, hc, hinj, h0, hint, -⟩ := exists_collar_boundary (F := F)
  obtain ⟨θ, hθ, hid, hpos, hone⟩ := exists_collarProfile
  set η : F → ℝ := fun x => 1 - collarFun c (fun s => 1 - θ s) x with hη
  have hηc : ∀ p, η (c p) = θ (halfLineCoord p.1) := fun p => by
    simp [hη, collarFun_apply hinj]
  have hθnn : ∀ s : ℝ, 0 ≤ s → 0 ≤ θ s := fun s hs => by
    rcases hs.eq_or_lt with h | h
    · rw [← h, hid 0 (by norm_num)]
    · exact (hpos s h).le
  have hout : ∀ x, x ∉ range c → η x = 1 := fun x hx => by
    simp [hη, collarFun_of_notMem_range hx]
  have hsm : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ η :=
    contMDiff_const.sub (contMDiff_collarFun hc hinj (contDiff_const.sub hθ) (R := 1)
      fun t ht => by simp [hone t ht])
  have hzero : ∀ x, η x = 0 ↔ x ∈ (𝓡∂ 2).boundary F := fun x => by
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · by_cases hr : x ∈ range c
      · obtain ⟨⟨t, b⟩, rfl⟩ := hr
        rw [hηc] at hx
        rcases (halfLineCoord_nonneg t).eq_or_lt with h | h
        · rw [← halfLineMk_coord t, ← h, h0]
          exact b.2
        · exact absurd hx (hpos _ h).ne'
      · exact absurd ((hout x hr).symm.trans hx) one_ne_zero
    · rw [show x = c (halfLineMk 0, ⟨x, hx⟩) from (h0 ⟨x, hx⟩).symm, hηc,
        halfLineCoord_mk_of_nonneg le_rfl, hid 0 (by norm_num)]
  refine ⟨η, c, hc, hinj, h0, hint, hsm, fun x => ?_, hzero, fun x hx hd => ?_, fun p hp => ?_⟩
  · by_cases hr : x ∈ range c
    · obtain ⟨p, rfl⟩ := hr
      rw [hηc]
      exact hθnn _ (halfLineCoord_nonneg _)
    · rw [hout x hr]
      exact zero_le_one
  · set b : (𝓡∂ 2).boundary F := ⟨x, hx⟩
    have hηat : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) η (c (halfLineMk 0, b)) :=
      hsm.mdifferentiableAt (by simp)
    have hrate : halfLineRate (I := 𝓡 1) (η ∘ c) (halfLineMk 0, b) = 0 := by
      unfold halfLineRate
      rw [mfderiv_comp _ hηat (hc.contMDiff.mdifferentiableAt (by simp))]
      rw [show c (halfLineMk 0, b) = x from h0 b, hd]
      rfl
    have h1 := hasDerivWithinAt_halfLine (I := 𝓡 1) (g := η ∘ c) (hsm.comp hc.contMDiff)
      le_rfl b
    rw [hrate] at h1
    have h2 : HasDerivWithinAt (fun t => (η ∘ c) (halfLineMk t, b)) 1 (Ici 0) 0 := by
      refine (hasDerivWithinAt_id (0 : ℝ) (Ici 0)).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
          with t ht ht'
        simp only [comp_apply, hηc, id_eq]
        rw [halfLineCoord_mk_of_nonneg ht, hid t (le_of_lt ht')]
      · simp only [comp_apply, hηc, id_eq]
        rw [halfLineCoord_mk_of_nonneg le_rfl, hid 0 (by norm_num)]
    exact zero_ne_one ((uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h1 h2)
  · rw [hηc, hid _ hp]

end Manifold

end
