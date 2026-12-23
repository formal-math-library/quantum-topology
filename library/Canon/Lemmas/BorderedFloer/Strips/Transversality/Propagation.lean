/-
Vanishing of cokernel functionals on a connected surface covered by charts.
-/
import Canon.Lemmas.FloerAnalysis.TR.CokernelVanishing
import Mathlib.Topology.Connected.Basic

/-!
# Propagation of zeros of cokernel functionals

On each of several charts let a functional on test maps annihilate the range of a Cauchy–Riemann
operator, the functionals having the same zeros at corresponding points.  If the charts cover a
connected surface and at each point of an open set of one chart the functional kills bumps of
every field, then all the functionals vanish.

## Main results

* `BorderedFloer.Strips.vanishesNear_of_bumps`: bumps of every field give a zero.
* `BorderedFloer.Strips.eq_zero_of_chartFamily`: the zeros propagate.
-/

open MeasureTheory Set Filter Metric FloerAnalysis
open scoped ENNReal NNReal Topology

noncomputable section

namespace BorderedFloer.Strips

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {p : ℝ≥0}

/-- A functional killing the range of `∂_s + a ∂_t + B` and, at the points of a neighbourhood of a
point, bumps of every field, kills all test maps supported near the point. -/
theorem vanishesNear_of_bumps {Ω : Set ℂ} (hΩ : IsOpen Ω) {a B : ℂ → E →L[ℝ] E}
    (ha : ContDiffOn ℝ 1 a Ω) (ha2 : ∀ z ∈ Ω, ∀ x, a z (a z x) = -x) (hB : ContinuousOn B Ω)
    (hp : 2 ≤ p) {C : ℝ} (hC : 0 ≤ C) {l : continuousTests E Ω →ₗ[ℝ] ℝ}
    (hl : ∀ f, |l f| ≤ C * (eLpNorm (f : ℂ → E) p volume).toReal)
    (hker : ∀ ξ : ℂ → E, ContDiff ℝ 1 ξ → HasCompactSupport ξ → tsupport ξ ⊆ Ω →
      ∀ f : continuousTests E Ω, (∀ z, (f : ℂ → E) z =
        fderiv ℝ ξ z 1 + a z (fderiv ℝ ξ z Complex.I) + B z (ξ z)) → l f = 0)
    {z₁ : ℂ} {U : Set ℂ} (hU : U ∈ 𝓝 z₁) (hz₁ : z₁ ∈ Ω)
    (hbump : ∀ z ∈ U, ∀ v : E, ∃ w : ℂ → E,
      ContinuousAt w z ∧ w z = v ∧ ∀ W ∈ 𝓝 z, ∃ β : ℂ → ℝ, (∀ y, 0 ≤ β y) ∧ 0 < β z ∧
        Continuous (fun y => β y • w y) ∧ HasCompactSupport (fun y => β y • w y) ∧
        tsupport (fun y => β y • w y) ⊆ W ∧
        ∀ f : continuousTests E Ω, (f : ℂ → E) = (fun y => β y • w y) → l f = 0) :
    VanishesNear l z₁ := by
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 (inter_mem hU (hΩ.mem_nhds hz₁))
  have hsub : ball z₁ r ⊆ Ω := fun z hz => (hrs hz).2
  have hle : continuousTests E (ball z₁ r) ≤ continuousTests E Ω :=
    fun f hf => ⟨hf.1, hf.2.1, hf.2.2.trans hsub⟩
  have h0 : l.comp (Submodule.inclusion hle) = 0 := by
    refine eq_zero_on_continuousTests isOpen_ball (convex_ball z₁ r).isPreconnected (ha.mono hsub)
      (fun z hz => ha2 z (hsub hz)) (hB.mono hsub) hp hC (fun f => hl _)
      (fun ξ hξ hξc hξs f hf => hker ξ hξ hξc (hξs.trans hsub) _ hf)
      ⟨ball z₁ r, isOpen_ball, ⟨z₁, mem_ball_self hr⟩, subset_rfl, fun z hz v => ?_⟩
    obtain ⟨w, hw, hwz, hW⟩ := hbump z (hrs hz).1 v
    refine ⟨w, hw, hwz, fun W hWn => ?_⟩
    obtain ⟨β, h1, h2, h3, h4, h5, h6⟩ := hW W hWn
    exact ⟨β, h1, h2, h3, h4, h5, fun f hf => h6 _ hf⟩
  refine ⟨r / 2, half_pos hr, fun f hf => ?_⟩
  exact LinearMap.congr_fun h0
    ⟨f, f.2.1, f.2.2.1, hf.trans (closedBall_subset_ball (half_lt_self hr))⟩

/-- **Propagation.** Charts `π i` on open sets `Ω i` cover a connected set `S`, and functionals on
their test maps annihilate Cauchy–Riemann operators and have the same zeros at corresponding
points.  If one of them vanishes near one point, then all vanish. -/
theorem eq_zero_of_chartFamily {X ι : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {Ω : ι → Set ℂ} (hΩ : ∀ i, IsOpen (Ω i)) {π : ι → ℂ → X}
    (hπ : ∀ i, ∀ z ∈ Ω i, map (π i) (𝓝 z) = 𝓝 (π i z)) (hπS : ∀ i, MapsTo (π i) (Ω i) S)
    (hcov : S ⊆ ⋃ i, π i '' Ω i) {a B : ι → ℂ → E →L[ℝ] E}
    (ha : ∀ i, ContDiffOn ℝ 1 (a i) (Ω i)) (ha2 : ∀ i, ∀ z ∈ Ω i, ∀ x, a i z (a i z x) = -x)
    (hB : ∀ i, ContinuousOn (B i) (Ω i)) (hp : 2 ≤ p) {C : ι → ℝ} (hC : ∀ i, 0 ≤ C i)
    {l : ∀ i, continuousTests E (Ω i) →ₗ[ℝ] ℝ}
    (hl : ∀ i f, |l i f| ≤ C i * (eLpNorm (f : ℂ → E) p volume).toReal)
    (hker : ∀ i, ∀ ξ : ℂ → E, ContDiff ℝ 1 ξ → HasCompactSupport ξ → tsupport ξ ⊆ Ω i →
      ∀ f : continuousTests E (Ω i), (∀ z, (f : ℂ → E) z =
        fderiv ℝ ξ z 1 + a i z (fderiv ℝ ξ z Complex.I) + B i z (ξ z)) → l i f = 0)
    (hcompat : ∀ i j, ∀ z ∈ Ω i, ∀ z' ∈ Ω j, π i z = π j z' →
      VanishesNear (l j) z' → VanishesNear (l i) z)
    (hstart : ∃ i, ∃ z ∈ Ω i, VanishesNear (l i) z) (i : ι) : l i = 0 := by
  set Z := {p | ∃ j, ∃ z ∈ Ω j, π j z = p ∧ VanishesNear (l j) z}
  have hnear : ∀ j z, VanishesNear (l j) z → ∀ᶠ y in 𝓝 z, VanishesNear (l j) y := by
    rintro j z ⟨δ, hδ, h⟩
    filter_upwards [ball_mem_nhds z (half_pos hδ)] with y hy
    exact ⟨δ / 2, half_pos hδ, fun f hf => h f (hf.trans
      (closedBall_subset_closedBall' (by linarith [mem_ball.1 hy])))⟩
  have hZ : IsOpen Z := isOpen_iff_mem_nhds.2 fun q ⟨j, z, hz, hq, hv⟩ => by
    rw [← hq, ← hπ j z hz]
    exact mem_of_superset (image_mem_map (inter_mem ((hΩ j).mem_nhds hz) (hnear j z hv)))
      fun _ ⟨y, hy, he⟩ => ⟨j, y, hy.1, he, hy.2⟩
  have hall : S ⊆ Z := by
    obtain ⟨j₀, z₀, hz₀, hv₀⟩ := hstart
    refine hS.subset_of_closure_inter_subset hZ
      ⟨π j₀ z₀, hπS j₀ hz₀, j₀, z₀, hz₀, rfl, hv₀⟩ ?_
    rintro q ⟨hqc, hqS⟩
    obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 (hcov hqS)
    obtain ⟨-, W, hW, hWs⟩ :=
      exists_local_density (hΩ j) (ha j) (ha2 j) (hB j) hp (hC j) (hl j) (hker j) hz
    have hn : π j '' (W ∩ Ω j) ∈ 𝓝 (π j z) := by
      rw [← hπ j z hz]
      exact image_mem_map (inter_mem hW ((hΩ j).mem_nhds hz))
    obtain ⟨_, ⟨y, hy, rfl⟩, m, z', hz', he, hv⟩ := mem_closure_iff_nhds.1 hqc _ hn
    exact ⟨j, z, hz, rfl, hWs y hy.1 (hcompat j m y hy.2 z' hz' he.symm hv)⟩
  refine eq_zero_of_forall_vanishesNear fun z hz => ?_
  obtain ⟨m, z', hz', he, hv⟩ := hall (hπS i hz)
  exact hcompat i m z hz z' hz' he.symm hv

end BorderedFloer.Strips
