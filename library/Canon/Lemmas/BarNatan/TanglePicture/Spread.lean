/-
Sets of a surface, prolonged into its holes.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Collar
import Canon.Lemmas.BarNatan.ArcPicture.Diameter

/-!
# Sets of a surface, prolonged into its holes

A set of points of a disc with holes is prolonged along the radii of the holes, up to but not
including their centres. The components of the prolonged set are the prolonged components.

## Main definitions

* `BarNatan.HoledDisc.spread`: the prolonged set.

## Main results

* `BarNatan.HoledDisc.connectedComponentIn_spread`: its components.
-/

open Set Metric Topology

namespace BarNatan.HoledDisc

variable {ι : Type}

/-- The radii of a hole in its coordinate. -/
theorem exists_coord_eq_spoke (H : HoledDisc ι) (i : ι) {w : ℂ} (h0 : w ≠ 0) (h1 : ‖w‖ ≤ 1) :
    ∃ u s, 0 ≤ s ∧ H.coord i w = H.spoke (some i) u s ∧
      H.circleMap (some i) u = H.coord i (w / ‖w‖) := by
  have hn : 0 < ‖w‖ := norm_pos_iff.2 h0
  obtain ⟨v, hv⟩ : ∃ v : Circle, (v : ℂ) = w / ‖w‖ :=
    ⟨⟨w / ‖w‖, by simp [Submonoid.unitSphere, h0]⟩, rfl⟩
  refine ⟨H.start (some i) * v, ‖w‖⁻¹ - 1, sub_nonneg.2 ((one_le_inv₀ hn).2 h1), ?_, ?_⟩
  · rw [coord, spoke, Option.elim_some, Option.elim_some, add_sub_cancel, div_inv_eq_mul,
      Circle.coe_mul, hv]
    push_cast
    rw [mul_assoc, mul_assoc, mul_left_comm (‖w‖ : ℂ),
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hn.ne')]
  · rw [coord, circleMap, Option.elim_some, Option.elim_some, Circle.coe_mul, hv, mul_assoc]

variable [Fintype ι] {H : HoledDisc ι} {C : Set ℂ} {z : ℂ}

variable (H) in
/-- The set `C` of points of the surface, prolonged along the radii of the holes, without the
centres of the holes. -/
def spread (C : Set ℂ) : Set ℂ := {z | ‖z‖ ≤ 1 ∧ (∀ i, z ≠ H.centre i) ∧ H.retract z ∈ C}

/-- On the surface nothing is added. -/
theorem mem_spread_iff (hz : z ∈ H.surface) : z ∈ H.spread C ↔ z ∈ C := by
  rw [spread, mem_ofPred_eq, retract_eq hz]
  exact ⟨fun h => h.2.2, fun h =>
    ⟨(H.mem_surface_iff.1 hz).1, ne_centre (H.surface_subset_collar hz), h⟩⟩

theorem subset_spread (hC : C ⊆ H.surface) : C ⊆ H.spread C := fun _ hz =>
  (mem_spread_iff (hC hz)).2 hz

theorem injOn_spread : InjOn H.spread {C | C ⊆ H.surface} := by
  have key : ∀ C ⊆ H.surface, H.spread C ∩ H.surface = C := fun C hC => by
    ext z
    exact ⟨fun hz => (mem_spread_iff hz.2).1 hz.1, fun hz => ⟨subset_spread hC hz, hC hz⟩⟩
  intro C hC C' hC' h
  rw [← key C hC, ← key C' hC', h]

/-- A set of points off the circles is not prolonged. -/
theorem spread_eq (hC : C ⊆ H.inner) : H.spread C = C := by
  ext z
  by_cases hs : z ∈ H.surface
  · exact mem_spread_iff hs
  refine iff_of_false ?_ fun h => hs (H.inner_subset_surface (hC h))
  rintro ⟨-, hc, h⟩
  obtain ⟨c, u, s, h0, rfl⟩ := H.exists_spoke hs hc
  rw [H.retract_spoke _ _ h0.le] at h
  exact (H.disjoint_inner_range c).notMem_of_mem_left (hC h) ⟨u, rfl⟩

/-- The retraction in the coordinate of a hole. -/
theorem retract_coord (i : ι) {w : ℂ} (h0 : w ≠ 0) (h1 : ‖w‖ ≤ 1) :
    H.retract (H.coord i w) = H.coord i (w / ‖w‖) := by
  obtain ⟨u, s, hs, h, h'⟩ := H.exists_coord_eq_spoke i h0 h1
  rw [h, H.retract_spoke _ _ hs, h']

/-- The points of the prolonged set in the coordinate of a hole. -/
theorem coord_mem_spread_iff (i : ι) {w : ℂ} (h0 : w ≠ 0) (h1 : ‖w‖ ≤ 1) :
    H.coord i w ∈ H.spread C ↔ H.coord i (w / ‖w‖) ∈ C := by
  rw [← retract_coord i h0 h1]
  refine ⟨fun h => h.2.2, fun h3 => ⟨?_, fun j => ?_, h3⟩⟩
  · exact (mem_ball_zero_iff.1 (H.closedBall_subset i ((H.coord_mem_closedBall i).2 h1))).le
  · obtain ⟨u, s, hs, h, -⟩ := H.exists_coord_eq_spoke i h0 h1
    rw [h]
    exact H.spoke_ne_centre _ _ hs j

/-- A point of the prolonged set is joined to the surface along a radius. -/
theorem retract_mem_connectedComponentIn (hz : z ∈ H.spread C) :
    H.retract z ∈ connectedComponentIn (H.spread C) z := by
  by_cases hs : z ∈ H.surface
  · rw [retract_eq hs]
    exact mem_connectedComponentIn hz
  obtain ⟨hz1, hzc, hzC⟩ := id hz
  obtain ⟨c, u, s, h0, rfl⟩ := H.exists_spoke hs hzc
  obtain - | i := c
  · rw [H.norm_spoke_none u h0.le] at hz1
    linarith
  have hc : ContinuousOn (H.spoke (some i) u) (Icc 0 s) := fun t ht =>
    (continuousAt_spoke continuousAt_const continuousAt_id ht.1).continuousWithinAt
  refine (isPreconnected_Icc.image _ hc).subset_connectedComponentIn
    (mem_image_of_mem _ (right_mem_Icc.2 h0.le)) ?_ ⟨0, left_mem_Icc.2 h0.le, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨(mem_ball_zero_iff.1 (H.closedBall_subset i (mem_closedBall_iff_norm.2
      (H.norm_spoke_some_le i u ht.1)))).le, H.spoke_ne_centre _ u ht.1, ?_⟩
    rwa [H.retract_spoke _ _ ht.1, ← H.retract_spoke _ _ h0.le]
  · rw [H.retract_spoke _ _ h0.le, H.spoke_zero]

/-- **The components of the prolonged set** are the prolonged components. -/
theorem connectedComponentIn_spread (hC : C ⊆ H.surface) (hz : z ∈ H.spread C) :
    connectedComponentIn (H.spread C) z = H.spread (connectedComponentIn C (H.retract z)) := by
  ext w
  constructor
  · intro hw
    have hwC := connectedComponentIn_subset _ _ hw
    refine ⟨hwC.1, hwC.2.1, ?_⟩
    refine (isPreconnected_connectedComponentIn.image _ (continuousOn_retract.mono fun q hq =>
      (connectedComponentIn_subset _ _ hq).2.1)).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hz)) ?_ (mem_image_of_mem _ hw)
    rintro _ ⟨q, hq, rfl⟩
    exact (connectedComponentIn_subset _ _ hq).2.2
  · intro hw
    have hwC : w ∈ H.spread C := ⟨hw.1, hw.2.1, connectedComponentIn_subset _ _ hw.2.2⟩
    rw [connectedComponentIn_eq (retract_mem_connectedComponentIn hz)]
    have h := connectedComponentIn_mono _ (subset_spread hC) hw.2.2
    rw [connectedComponentIn_eq h,
      ← connectedComponentIn_eq (retract_mem_connectedComponentIn hwC)]
    exact mem_connectedComponentIn hwC

end BarNatan.HoledDisc
