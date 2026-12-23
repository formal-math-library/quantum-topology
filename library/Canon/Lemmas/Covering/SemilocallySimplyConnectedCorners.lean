/-
Manifolds with boundary and corners are semilocally simply connected.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnected
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Manifolds with boundary are semilocally simply connected

A space charted on the model space `H` of a real model with corners `I : ModelWithCorners ℝ E H`
- a topological manifold with boundary and corners - is semilocally simply connected: near a
point, the chart followed by `I` maps a neighbourhood into a ball of `E` which the continuous
left inverse of `I` maps into the target of the chart, and two paths with the same end points
inside this neighbourhood are homotopic by the image of the straight-line homotopy in the ball.

* `ChartedSpace.semilocallySimplyConnected_of_modelWithCorners`: the statement.

The case without boundary is `ChartedSpace.semilocallySimplyConnected`.
-/

open Topology Set

/-- A space charted on the model space of a real model with corners, that is, a topological
manifold with boundary and corners, is semilocally simply connected: in a chart followed by the
model with corners, two paths inside the preimage of a small ball are homotopic by the image,
under the left inverse of the model and the inverse of the chart, of the straight-line homotopy
in the ball. -/
theorem ChartedSpace.semilocallySimplyConnected_of_modelWithCorners {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] : SemilocallySimplyConnected M := by
  intro x
  set φ := chartAt H x with hφ
  have hx : x ∈ φ.source := mem_chart_source H x
  have hnhds : I.symm ⁻¹' φ.target ∈ 𝓝 (I (φ x)) := by
    refine I.continuous_symm.continuousAt.preimage_mem_nhds ?_
    rw [I.left_inv]
    exact φ.open_target.mem_nhds (φ.map_source hx)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨φ.source ∩ φ ⁻¹' (I ⁻¹' Metric.ball (I (φ x)) r), ?_, ?_⟩
  · exact Filter.inter_mem (φ.open_source.mem_nhds hx)
      ((I.continuous.continuousAt.comp (φ.continuousAt hx)) (Metric.ball_mem_nhds _ hr))
  · intro a b γ γ' hγ hγ'
    have hc : Continuous fun t : unitInterval => I (φ (γ t)) :=
      I.continuous.comp (φ.continuousOn.comp_continuous γ.continuous fun t => (hγ t).1)
    have hc' : Continuous fun t : unitInterval => I (φ (γ' t)) :=
      I.continuous.comp (φ.continuousOn.comp_continuous γ'.continuous fun t => (hγ' t).1)
    have hmem : ∀ p : unitInterval × unitInterval,
        (1 - (p.1 : ℝ)) • I (φ (γ p.2)) + (p.1 : ℝ) • I (φ (γ' p.2)) ∈
          Metric.ball (I (φ x)) r := fun p =>
      convex_ball (I (φ x)) r (hγ p.2).2 (hγ' p.2).2 (by unit_interval) (by unit_interval)
        (by ring)
    refine ⟨{ toFun := fun p =>
                φ.symm (I.symm ((1 - (p.1 : ℝ)) • I (φ (γ p.2)) + (p.1 : ℝ) • I (φ (γ' p.2))))
              continuous_toFun := ?_
              map_zero_left := ?_
              map_one_left := ?_
              prop' := ?_ }⟩
    · refine φ.continuousOn_symm.comp_continuous (I.continuous_symm.comp ?_)
        fun p => hball (hmem p)
      have h₁ : Continuous fun p : unitInterval × unitInterval => I (φ (γ p.2)) :=
        hc.comp continuous_snd
      have h₂ : Continuous fun p : unitInterval × unitInterval => I (φ (γ' p.2)) :=
        hc'.comp continuous_snd
      have h₀ : Continuous fun p : unitInterval × unitInterval => (p.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      exact ((continuous_const.sub h₀).smul h₁).add (h₀.smul h₂)
    · intro t
      simp [I.left_inv, φ.left_inv (hγ t).1]
    · intro t
      simp [I.left_inv, φ.left_inv (hγ' t).1]
    · rintro s t (rfl | rfl)
      · have := φ.left_inv (hγ 0).1
        simp only [Path.source] at this
        simp [← add_smul, I.left_inv, this]
      · have := φ.left_inv (hγ 1).1
        simp only [Path.target] at this
        simp [← add_smul, I.left_inv, this]
