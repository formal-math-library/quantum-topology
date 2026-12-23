/-
The almost complex structures at the times of the curves with a node.
-/
import Canon.Lemmas.BareCurves.Nodes

/-!
# Structures at the times of curves

The curves `B.curve r` with a band or a hole belong to the structures at the times `B.time r`.  For
`r = e ^ 2` these are a smooth family with the parameter `e`.

## Main results

* `BareCurves.IsSmoothFamily.comp`: smooth changes of the parameters.
* `BareCurves.Band.isSmoothFamily`, `BareCurves.Hole.isSmoothFamily`: the structures.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The times of curves with a node. -/
private theorem exists_mem_nhds {ρ : ℝ} (hρ : 0 < ρ) {τ : ℝ → ℝ}
    (hτ : ContDiffOn ℝ ∞ τ (ball 0 (ρ ^ 2))) :
    ∃ O ∈ 𝓝 (0 : ℝ), ContDiffOn ℝ ∞ (fun e => τ (e ^ 2)) O := by
  refine ⟨(fun e : ℝ => e ^ 2) ⁻¹' ball 0 (ρ ^ 2), ?_, ?_⟩
  · exact (continuous_pow 2).continuousAt.preimage_mem_nhds (by
      simpa using ball_mem_nhds (0 : ℝ) (pow_pos hρ 2))
  · exact hτ.comp (contDiff_id.pow 2).contDiffOn fun e he => he

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} {i : M → X} {J' : ℝ → EndoField E X} {t₀ : ℝ}
  {u : BareMap (range i)}

/-- The times of the curves with a band. -/
theorem Band.tendsto_time (B : Band J' i t₀ u) :
    Tendsto (fun e => B.time (e ^ 2)) (𝓝 0) (𝓝 t₀) := by
  obtain ⟨O, hO, h⟩ := exists_mem_nhds B.radius_pos B.contDiffOn_time
  simpa [ContinuousAt, B.time_zero] using h.continuousOn.continuousAt hO

/-- The times of the curves with a hole. -/
theorem Hole.tendsto_time (B : Hole J' i t₀ u) :
    Tendsto (fun e => B.time (e ^ 2)) (𝓝 0) (𝓝 t₀) := by
  obtain ⟨O, hO, h⟩ := exists_mem_nhds B.radius_pos B.contDiffOn_time
  simpa [ContinuousAt, B.time_zero] using h.continuousOn.continuousAt hO

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Smooth families of structures after a smooth change of the parameters. -/
theorem IsSmoothFamily.comp {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {J' : Q → EndoField E X} {g : P → Q} {e₀ : P}
    (hJ : IsSmoothFamily J' (g e₀)) {O : Set P} (hO : O ∈ 𝓝 e₀) (hg : ContDiffOn ℝ ∞ g O) :
    IsSmoothFamily (fun e => J' (g e)) e₀ := by
  obtain ⟨U, hU, hJ, hs⟩ := hJ
  have h1 : g ⁻¹' U ∈ 𝓝 e₀ := (hg.continuousOn.continuousAt hO).preimage_mem_nhds hU
  refine ⟨O ∩ g ⁻¹' U, inter_mem hO h1, fun e he => hJ _ he.2, ?_⟩
  have h2 : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, E)) (𝓘(ℝ, Q).prod 𝓘(ℝ, E)) ∞
      (fun q : P × X => (g q.1, q.2)) ((O ∩ g ⁻¹' U) ×ˢ univ) :=
    (hg.contMDiffOn.comp contMDiffOn_fst fun q hq => hq.1.1).prodMk contMDiffOn_snd
  exact hs.comp h2 fun q hq => ⟨hq.1.2, mem_univ _⟩

/-- The structures at the times of the curves with a band. -/
theorem Band.isSmoothFamily (B : Band J' i t₀ u) (hJ : IsSmoothFamily J' t₀) :
    IsSmoothFamily (fun e => J' (B.time (e ^ 2))) 0 := by
  obtain ⟨O, hO, h⟩ := exists_mem_nhds B.radius_pos B.contDiffOn_time
  refine IsSmoothFamily.comp (g := fun e => B.time (e ^ 2)) ?_ hO h
  simpa [B.time_zero] using hJ

/-- The structures at the times of the curves with a hole. -/
theorem Hole.isSmoothFamily (B : Hole J' i t₀ u) (hJ : IsSmoothFamily J' t₀) :
    IsSmoothFamily (fun e => J' (B.time (e ^ 2))) 0 := by
  obtain ⟨O, hO, h⟩ := exists_mem_nhds B.radius_pos B.contDiffOn_time
  refine IsSmoothFamily.comp (g := fun e => B.time (e ^ 2)) ?_ hO h
  simpa [B.time_zero] using hJ

end BareCurves

end
