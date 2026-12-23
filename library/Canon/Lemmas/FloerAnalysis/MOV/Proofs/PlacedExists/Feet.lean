/-
The crossings of a carried knot with the middle surface.
-/
import Canon.Bridge.Proofs.Heegaard.KnotFlowAngle
import Canon.Bridge.Proofs.Heegaard.NodeSides
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.Placed

/-!
# The two feet of a carried knot

A knot carried by a flow meets the middle surface in its two feet: it leaves the low side at the
upper foot and comes back at the lower foot.

## Main results

* `FloerAnalysis.MOV.crossesOut_upperFoot`, `FloerAnalysis.MOV.crossesIn_lowerFoot`.
* `FloerAnalysis.MOV.range_inter_frontier_lowSide`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology Real

namespace FloerAnalysis.MOV

open Canon

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)
  {K : Circle → M.carrier} (hc : H.toLinearZeroFlow.CarriesKnot K)
include hc

/-- A carried knot leaves the low side at the upper foot. -/
theorem crossesOut_upperFoot : CrossesOut K m.lowSide (m.collar (m.upperFoot K, 0)) := by
  obtain ⟨t, ht, hKt, hside⟩ := m.exists_angle_upperFoot hc
  refine ⟨t, hKt, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min ht.1 (sub_pos.2 ht.2))] with u hu
  have hu₁ := hu.2.trans_le (min_le_left _ _)
  have hu₂ := hu.2.trans_le (min_le_right _ _)
  refine ⟨fun h => ?_, ?_⟩
  · rw [← Bridge.sideBelow_zero] at h
    have := (hside (t + u) ⟨by linarith [ht.1, hu.1], by linarith⟩).1.1 h
    linarith [hu.1]
  · by_contra h
    rw [← mem_compl_iff, ← Bridge.reverse_sideBelow_zero, neg_zero] at h
    have := (hside (t - u) ⟨by linarith, by linarith [ht.2, hu.1]⟩).2.1 h
    linarith [hu.1]

/-- A carried knot comes back to the low side at the lower foot. -/
theorem crossesIn_lowerFoot : CrossesIn K m.lowSide (m.collar (m.lowerFoot K, 0)) := by
  obtain ⟨θ, hθ, hev⟩ := crossesOut_upperFoot m hc.mirror
  have hfoot : m.upperFoot (fun z => K z⁻¹) = m.lowerFoot K := by
    simp [HeegaardFlow.MiddleSurface.upperFoot, HeegaardFlow.MiddleSurface.lowerFoot,
      Circle.exp_neg]
  rw [hfoot] at hθ
  refine ⟨-θ, by rw [Circle.exp_neg]; exact hθ, hev.mono fun u hu => ⟨?_, ?_⟩⟩
  · have := hu.2
    rwa [show -θ + u = -(θ - u) by ring, Circle.exp_neg]
  · have := hu.1
    rwa [show -θ - u = -(θ + u) by ring, Circle.exp_neg]

/-- A carried knot meets the frontier of the low side in the two feet. -/
theorem range_inter_frontier_lowSide :
    range K ∩ frontier m.lowSide =
      (fun p => m.collar (p, 0)) '' {m.upperFoot K, m.lowerFoot K} := by
  rw [m.closure_lowSide.1]
  ext x
  constructor
  · rintro ⟨hx, ⟨p, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩
    exact ⟨p, (m.collar_mem_range_iff hc p 0).1 hx, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(m.collar_mem_range_iff hc p 0).2 hp, (p, 0), ⟨mem_univ _, rfl⟩, rfl⟩

end FloerAnalysis.MOV

end
