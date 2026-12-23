/-
Tangent vectors converge if their coordinates do.
-/
import Canon.Lemmas.BareCurves.SmoothLimits

/-!
# Convergence of tangent vectors in a chart

## Main result

* `BareCurves.tendsto_tangentMap_of_chart`: maps to a manifold converge with their derivatives if
  they do so in a chart.
-/

open Filter Manifold Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {D X : Type*} [TopologicalSpace D] [ChartedSpace H D]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {Φ : OpenPartialHomeomorph X V}

/-- A tangent vector with given coordinates. -/
private theorem continuousAt_tangentMap_symm (hΦ : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ Φ.symm Φ.target)
    {z : V × V} (hz : z.1 ∈ Φ.target) : ContinuousAt (fun z : V × V =>
      tangentMap 𝓘(ℝ, V) 𝓘(ℝ, E) Φ.symm (⟨z.1, z.2⟩ : TangentBundle 𝓘(ℝ, V) V)) z :=
  ContinuousAt.comp (f := fun z : V × V => (⟨z.1, z.2⟩ : TangentBundle 𝓘(ℝ, V) V))
    (continuousAt_tangentMap (((hΦ.contMDiffAt (Φ.open_target.mem_nhds hz)).of_le (by simp))))
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).symm.continuous.continuousAt

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A tangent vector through its coordinates. -/
private theorem tangentMap_eq (hΦ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Φ Φ.source)
    (hΦ' : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ Φ.symm Φ.target) {w : D → X} {ξ : TangentBundle I D}
    (hw : MDifferentiableAt I 𝓘(ℝ, E) w ξ.1) (h : w ξ.1 ∈ Φ.source) :
    tangentMap I 𝓘(ℝ, E) w ξ = tangentMap 𝓘(ℝ, V) 𝓘(ℝ, E) Φ.symm
      (⟨Φ (w ξ.1), mfderiv I 𝓘(ℝ, V) (Φ ∘ w) ξ.1 ξ.2⟩ : TangentBundle 𝓘(ℝ, V) V) := by
  have h1 : w =ᶠ[𝓝 ξ.1] Φ.symm ∘ (Φ ∘ w) := by
    filter_upwards [hw.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds h)] with x hx
      using (Φ.left_inv hx).symm
  have h2 : tangentMap I 𝓘(ℝ, E) w ξ = tangentMap I 𝓘(ℝ, E) (Φ.symm ∘ (Φ ∘ w)) ξ := by
    simp only [tangentMap]
    rw [h1.mfderiv_eq, h1.self_of_nhds]
  rw [h2, tangentMap_comp_at ξ ((hΦ'.contMDiffAt (Φ.open_target.mem_nhds
    (Φ.map_source h))).mdifferentiableAt (by simp)) (MDifferentiableAt.comp ξ.1
      ((hΦ.contMDiffAt (Φ.open_source.mem_nhds h)).mdifferentiableAt (by simp)) hw)]
  rfl

/-- Tangent vectors converge if their coordinates do. -/
theorem tendsto_tangentMap_of_chart (hΦ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Φ Φ.source)
    (hΦ' : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ Φ.symm Φ.target) {α : Type*} {l : Filter α}
    {w : α → D → X} {ξ : α → TangentBundle I D} {u : D → X} {ξ₀ : TangentBundle I D}
    (hu : MDifferentiableAt I 𝓘(ℝ, E) u ξ₀.1) (hu₀ : u ξ₀.1 ∈ Φ.source)
    (hw : ∀ᶠ a in l, MDifferentiableAt I 𝓘(ℝ, E) (w a) (ξ a).1 ∧ w a (ξ a).1 ∈ Φ.source)
    (h : Tendsto (fun a => Φ (w a (ξ a).1)) l (𝓝 (Φ (u ξ₀.1))))
    (h' : Tendsto (fun a => (show V from mfderiv I 𝓘(ℝ, V) (Φ ∘ w a) (ξ a).1 (ξ a).2)) l
      (𝓝 (show V from mfderiv I 𝓘(ℝ, V) (Φ ∘ u) ξ₀.1 ξ₀.2))) :
    Tendsto (fun a => tangentMap I 𝓘(ℝ, E) (w a) (ξ a)) l (𝓝 (tangentMap I 𝓘(ℝ, E) u ξ₀)) := by
  rw [tangentMap_eq hΦ hΦ' hu hu₀]
  refine ((continuousAt_tangentMap_symm hΦ' (z := (Φ (u ξ₀.1), _))
    (Φ.map_source hu₀)).tendsto.comp (h.prodMk_nhds h')).congr' ?_
  filter_upwards [hw] with a ha using (tangentMap_eq hΦ hΦ' ha.1 ha.2).symm

end BareCurves
