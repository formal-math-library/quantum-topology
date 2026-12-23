/-
Copies of the surface in holomorphic curves over a part of the plane.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.Crossings
import Canon.Lemmas.FloerAnalysis.SheetCurves.LocalTuples

/-!
# Whole pages

A holomorphic curve in the product of the plane with a surface contains the copy of a connected part
of the surface over a parameter if it contains a piece of it. Then it meets the planes of all points
of this part over the parameter.

## Main results

* `FloerAnalysis.eq_top_of_isPreconnected`: the curve contains all of a connected part or nothing.
* `FloerAnalysis.MeetsPlaneAt.ne_zero`: whole pages meet the planes of the points.
-/

open Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {N : ℂ → S → ℕ∞}

/-- **Whole pages**: over a connected part of the surface the curve contains everything or nothing
of the copy of the surface over `σ`. -/
theorem eq_top_of_isPreconnected [RiemannSurface S] {σ : ℂ} {U : Set S} (hU : IsPreconnected U)
    (h : ∀ p ∈ U, IsSheetCurveAt N (σ, p)) {p₀ p : S} (hp₀ : p₀ ∈ U) (hp : p ∈ U)
    (h0 : N σ p₀ = ⊤) : N σ p = ⊤ := by
  have : Nonempty S := ⟨p₀⟩
  have h1 (p : S) (hp : p ∈ U) : ∀ᶠ q in 𝓝 p, N σ q = ⊤ ↔ N σ p = ⊤ := by
    obtain ⟨V, -, hV, hpV, d, u, -, -, -, -, h2⟩ := (h p hp).exists_tuple univ_mem
    filter_upwards [hV.mem_nhds hpV] with q hq
    obtain h2 | h2 := h2
    · simp [h2 q hq, h2 p hpV]
    · simp [← h2 q hq, ← h2 p hpV]
  classical
  have h2 : ContinuousOn (fun p => decide (N σ p = ⊤)) U := fun p hp =>
    ((continuousAt_const (y := decide (N σ p = ⊤))).congr
      ((h1 p hp).mono fun q hq => by simp [hq])).continuousWithinAt
  simpa [h0] using hU.constant h2 hp hp₀

variable [IsManifold 𝓘(ℂ) ω S] {q : ℂ × S} {m : ℕ}

/-- A curve with a multiplicity at the plane of a point is a curve near this point. -/
theorem MeetsPlaneAt.isSheetCurveAt (h : MeetsPlaneAt N q m) : IsSheetCurveAt N q := by
  obtain ⟨κ, hκ, hq, f, hf, hm, hN⟩ := h
  refine ⟨κ, hκ, hq, f, hf, fun h0 => ?_, hN⟩
  have h1 : ∀ᶠ σ in 𝓝 q.1, f (σ, κ q.2) = 0 :=
    (Continuous.prodMk_left (κ q.2)).continuousAt.eventually (h0.mono fun x hx => not_not.1 hx)
  rw [analyticOrderAt_eq_top.2 h1] at hm
  exact ENat.top_ne_natCast m hm

/-- Such a curve does not contain the point for other parameters close by. -/
theorem MeetsPlaneAt.eventually_eq_zero (h : MeetsPlaneAt N q m) :
    ∀ᶠ σ in 𝓝[≠] q.1, N σ q.2 = 0 := by
  obtain ⟨κ, hκ, hq, f, hf, hm, hN⟩ := h
  have h1 : ∀ᶠ σ in 𝓝 q.1, N σ (κ.symm (κ q.2)) = analyticOrderAt (fun w => f (σ, w)) (κ q.2) :=
    (Continuous.prodMk_left (κ q.2)).continuousAt.eventually hN
  have h2 : ∀ᶠ σ in 𝓝 q.1, AnalyticAt ℂ f (σ, κ q.2) :=
    (Continuous.prodMk_left (κ q.2)).continuousAt.eventually hf.eventually_analyticAt
  have h3 := hf.along_fst.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h3 =>
    ENat.top_ne_natCast m ((analyticOrderAt_eq_top.2 h3).symm.trans hm)
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, h2.filter_mono nhdsWithin_le_nhds, h3]
    with σ h1 h2 h3
  rw [κ.left_inv hq] at h1
  exact h1.trans (h2.along_snd.analyticOrderAt_eq_zero.2 h3)

/-- A curve with the multiplicity zero at the plane of a point does not contain the point. -/
theorem MeetsPlaneAt.eq_zero (h : MeetsPlaneAt N q m) (hm : m = 0) : N q.1 q.2 = 0 := by
  obtain ⟨κ, -, hq, f, hf, h1, hN⟩ := h
  have h2 := hN.self_of_nhds
  rw [κ.left_inv hq] at h2
  rw [hm, Nat.cast_zero] at h1
  exact h2.trans (hf.along_snd.analyticOrderAt_eq_zero.2
    (hf.along_fst.analyticOrderAt_eq_zero.1 h1))

/-- A curve that contains a piece of the copy of the surface meets the plane of the point there. -/
theorem MeetsPlaneAt.ne_zero (h : MeetsPlaneAt N q m) (h0 : N q.1 q.2 = ⊤) : m ≠ 0 := fun hm =>
  ENat.zero_ne_top ((h.eq_zero hm).symm.trans h0)

end FloerAnalysis
