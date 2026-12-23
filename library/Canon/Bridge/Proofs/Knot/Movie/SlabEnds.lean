import Canon.Bridge.Proofs.Knot.Cobordism
import Canon.Bridge.Proofs.Diagram.Projection

/-!
# The surface in the slab near its ends and over a part of the plane

Near its ends the surface of a cobordism in the slab is upright: the upward vector is tangent to it.

## Main results

* `Knot.LinkCobordism.eventually_upright_toSlab`;
* `Knot.vertProj_coords`: the plane point of a space point, in coordinates.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Knot

open Canon (SpaceTime tangentSpan)

variable {n₀ n₁ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- The plane point of a space point, in coordinates. -/
theorem vertProj_coords (x : EuclideanSpace ℝ (Fin 3)) :
    Diagram.coordPairL (Diagram.vertProj x) = (x 0, x 1) := by
  simp [Diagram.vertProj]

namespace LinkCobordism

/-- Near an end the upward vector is tangent to the surface in the slab. -/
theorem eventually_upright_toSlab (S : LinkCobordism L₀ L₁) {p : SpaceTime}
    (hp : p ∈ S.surface) (hend : p.2 ∉ Ioo (0 : ℝ) 1) :
    ∀ᶠ q in 𝓝[S.surface] p, ((0, 1) : SpaceTime) ∈ tangentSpan S.toSlab.carrier q := by
  obtain ⟨n, L, J, hJ, hpJ, hcol⟩ : ∃ (n : ℕ)
      (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (J : Set ℝ),
      IsOpen J ∧ p.2 ∈ J ∧ IsCollarOn S.carrier S.coframe J L := by
    rcases hp.2.1.lt_or_eq with h0 | h0
    · obtain ⟨ε, hε, hcol⟩ := S.top'
      have h1 : 1 ≤ p.2 := not_lt.1 fun h1 => hend ⟨h0, h1⟩
      exact ⟨n₁, L₁, _, isOpen_Ioi, show 1 - ε < p.2 from sub_lt_iff_lt_add.2
          (lt_add_of_le_of_pos h1 hε), fun t ht => hcol t ht⟩
    · obtain ⟨ε, hε, hcol⟩ := S.bottom'
      exact ⟨n₀, L₀, _, isOpen_Iio, show p.2 < ε from h0.symm.trans_lt hε, fun t ht => hcol t ht⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (continuous_snd.continuousAt.eventually (hJ.mem_nhds hpJ)), self_mem_nhdsWithin] with q hqJ hq
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hJ _ hqJ
  let A : Set ℝ := Icc 0 1 ∩ Metric.closedBall q.2 (δ / 2)
  have hA : AccPt q.2 (𝓟 A) := by
    rw [accPt_iff_frequently_nhdsNE]
    have h1 := accPt_iff_frequently_nhdsNE.1 (uniqueDiffOn_Icc one_pos q.2 hq.2).accPt
    exact (h1.and_eventually (eventually_nhdsWithin_of_eventually_nhds
      (Metric.closedBall_mem_nhds _ (half_pos hδ)))).mono fun t ht => ht
  have hv : ∀ t ∈ A, ((q.1, t) : SpaceTime) ∈ S.surface := fun t ht =>
    ⟨((hcol t (hsub (Metric.closedBall_subset_ball (half_lt_self hδ) ht.2))).1 q.1).2
      (((hcol q.2 hqJ).1 q.1).1 hq.1), ht.1⟩
  exact Canon.mem_tangentSpan_of_hasDerivWithinAt (S := S.surface) (γ := fun t => (q.1, t))
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id _)).hasDerivWithinAt hA hv

end LinkCobordism

end Knot
