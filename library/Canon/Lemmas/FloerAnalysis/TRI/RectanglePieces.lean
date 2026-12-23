/-
What the bounded pieces of rectangles give at points.
-/
import Canon.Lemmas.FloerAnalysis.TRI.BoundedPiece
import Canon.Lemmas.FloerAnalysis.TRI.RectangleCharts
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEquicontinuity
import Canon.Lemmas.FloerAnalysis.TRI.VertexLimit

/-!
# Bounded pieces of rectangles

A bounded piece in the coordinates of the strip, from some index on, makes the maps equicontinuous
at the points of the disc over it.

## Main results

* `FloerAnalysis.CornerBreaking.Input.shift`: the input of breaking read from another time.
* `FloerAnalysis.eventually_dist_lt_of_piece`: equicontinuity over a piece.
-/

open Complex Filter Set Topology Metric
open HeegaardFloer (diskExtension stripMap stripInv)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis

/-- The input of breaking for paths read from the time `d` on. -/
theorem CornerBreaking.Input.shift {P : Type*} [MetricSpace P] {Line : (ℝ → P) → Prop} {G : Set P}
    {ε κ : ℝ} {γ : ℕ → ℝ → P} {b b' : ℕ → ℝ} {E : ℕ → ℝ → ℝ}
    (hI : CornerBreaking.Input Line G ε κ γ b E) (d : ℝ) (hb : ∀ n, b n ≤ b' n + d) :
    CornerBreaking.Input Line G ε κ (fun n t => γ n (t + d)) b' (fun n t => E n (t + d)) where
  pos_radius := hI.pos_radius
  pos_quantum := hI.pos_quantum
  continuousOn n := (hI.continuousOn n).comp (by fun_prop) fun t ht =>
    (hb n).trans (add_le_add_left (mem_Ici.1 ht) d)
  nonneg n t ht := hI.nonneg n _ (by linarith [hb n])
  antitone n s hs t ht h := hI.antitone n (mem_Ici.2 (by linarith [hb n, mem_Ici.1 hs]))
    (mem_Ici.2 (by linarith [hb n, mem_Ici.1 ht])) (add_le_add_left h d)
  exists_translatesTo φ hφ τ hτ := by
    obtain ⟨ψ, hψ, v, hv, hlim⟩ := hI.exists_translatesTo φ hφ (fun n => τ n + d)
      (tendsto_atTop_mono (fun n => by linarith [hb (φ n)]) hτ)
    refine ⟨ψ, hψ, v, hv, fun L δ hδ => (hlim L δ hδ).mono fun n hn t ht => ?_⟩
    simpa only [add_right_comm] using hn t ht
  exists_tendsto_atBot := hI.exists_tendsto_atBot
  exists_tendsto_atTop := hI.exists_tendsto_atTop
  eq_of_forall_dist_le := hI.eq_of_forall_dist_le
  separated := hI.separated
  exists_drop φ hφ τ v hv hne hτ hlim := by
    obtain ⟨L, hL⟩ := hI.exists_drop φ hφ (fun n => τ n + d) v hv hne
      (tendsto_atTop_mono (fun n => by linarith [hb (φ n)]) hτ)
      fun L δ hδ => (hlim L δ hδ).mono fun n hn t ht => by
        simpa only [add_right_comm] using hn t ht
    exact ⟨L, hL.mono fun n hn => by simpa only [add_sub_right_comm, add_right_comm] using hn⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {T₀ T₁ : Set X} {e : X → W} {D : Set (ℝ × ℝ)}
  {J : ℕ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {J' : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

omit [FiniteDimensional ℝ W] in
/-- A bounded piece in the strip from some index on makes the maps equicontinuous over it. -/
theorem eventually_dist_lt_of_piece {f : ℕ → C(closedBall (0 : ℂ) 1, X)} {N : ℕ}
    (h : IsBoundedPiece T₀ T₁ e D J J' fun n => cornerForm 1 (diskExtension (f (n + N))))
    {z₀ : closedBall (0 : ℂ) 1} (hne : (z₀ : ℂ) ∉ ({-I, I} : Set ℂ))
    (hz₀ : ((stripInv z₀).re, (stripInv z₀).im) ∈ D) {ε : ℝ} (hε : 0 < ε) :
    ∃ O ∈ 𝓝 z₀, ∀ᶠ n in atTop, ∀ y ∈ O, dist (f n z₀) (f n y) < ε := by
  obtain ⟨C, hC⟩ := h.exists_bounds
  obtain ⟨O, hO, hlt⟩ := exists_nhds_dist_lt_of_gradient_bound h.target.isClosedEmbedding.continuous
    h.target.isClosedEmbedding.injective h.isOpen (u := fun n => f (n + N))
    (fun n => ((h.solution n).contDiffOn_embedding h.target.contMDiff).differentiableOn (by simp)
      |>.mono fun p hp => ⟨hp.2, hp.1⟩)
    (fun r hr => exists_gradient_bound_away hC hr) hne hz₀ hε
  refine ⟨O, hO, (eventually_ge_atTop N).mono fun n hn y hy => ?_⟩
  simpa [Nat.sub_add_cancel hn] using hlt (n - N) y hy

end FloerAnalysis
