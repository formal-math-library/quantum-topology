import Canon.Lemmas.CobordismLow.Submanifold
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Submanifolds are locally path connected

A submanifold is locally homeomorphic to an open subset of the parameters, so its points have
neighbourhood bases of path-connected sets.
-/

open Set Topology Filter

namespace CobordismLow

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ} {S : Set V}

/-- A submanifold is locally path connected. -/
theorem IsSubmanifold.locallyPathConnectedSpace (hS : IsSubmanifold d S) :
    LocallyPathConnectedSpace S where
  path_connected_basis p := by
    refine hasBasis_self.2 fun t ht ↦ ?_
    obtain ⟨c, hc⟩ := hS p p.2
    have hx := c.coord_mem p hc
    obtain ⟨O, hOt, hO, hpO⟩ := mem_nhds_iff.1 ht
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hO
    have hpar : c.param (c.coord p) = p := c.param_coord p ⟨p.2, hc⟩
    have hU : c.domain ∩ c.param ⁻¹' W ∈ 𝓝 (c.coord p) :=
      (c.contDiffOn_param.continuousOn.isOpen_inter_preimage c.isOpen_domain hW).mem_nhds
        ⟨hx, by simpa [hpar] using hpO⟩
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    let F : Metric.ball (c.coord p) ε → S := fun x ↦ ⟨c.param x, (c.param_mem x (hεU x.2).1).1⟩
    have hF : Continuous F :=
      (c.contDiffOn_param.continuousOn.comp_continuous continuous_subtype_val
        fun x ↦ (hεU x.2).1).subtype_mk _
    refine ⟨range F, ?_, ?_, ?_⟩
    · have h1 : ∀ᶠ q : S in 𝓝 p, (q : V) ∈ c.source :=
        (c.isOpen_source.preimage continuous_subtype_val).mem_nhds hc
      have h2 : ∀ᶠ q : S in 𝓝 p, c.coord q ∈ Metric.ball (c.coord p) ε :=
        ((c.contDiffOn_coord.continuousOn.continuousAt (c.isOpen_source.mem_nhds hc)).comp
          continuous_subtype_val.continuousAt).eventually (Metric.ball_mem_nhds _ hε)
      filter_upwards [h1, h2] with q hq hqb
      exact ⟨⟨c.coord q, hqb⟩, Subtype.ext (c.param_coord q ⟨q.2, hq⟩)⟩
    · have : PathConnectedSpace (Metric.ball (c.coord p) ε) :=
        isPathConnected_iff_pathConnectedSpace.1
          ((convex_ball _ _).isPathConnected ⟨_, Metric.mem_ball_self hε⟩)
      exact isPathConnected_range hF
    · rintro _ ⟨x, rfl⟩
      exact hOt (hεU x.2).2

end CobordismLow
