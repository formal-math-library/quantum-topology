/-
The pieces of the strands of a tangle diagram between its crossings, and its regions.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Record
import Canon.Lemmas.BarNatan.TanglePicture.Drawing
import Canon.Lemmas.BarNatan.TanglePicture.Spread

/-!
# The parts of a tangle diagram

The crossings of a tangle diagram cut its strands into pieces, and the strands cut the disc into
regions. These are the arcs and the regions of a drawing of the diagram, prolonged to the crossings.

## Main results

* `BarNatan.TangleDiagram.Drawing.connectedComponentIn_of_mem_arcs`: the pieces of the strands.
* `BarNatan.TangleDiagram.Drawing.connectedComponentIn_of_mem_regions`: the regions.
* `BarNatan.TangleDiagram.Drawing.mem_sides_iff`: the regions on the two sides of a closed piece.
-/

open Set Metric Filter Topology Jordan

namespace BarNatan

/-- The components of the union of the arcs are the arcs. -/
theorem ArcPicture.connectedComponentIn_sUnion_arcs {ι : Type} {ks : ι → ℕ} {k : ℕ}
    {P : ArcPicture ι ks k} {A : Set ℂ} (hA : A ∈ P.arcs) {z : ℂ} (hz : z ∈ A) :
    connectedComponentIn (⋃₀ P.arcs) z = A := by
  have hd : Disjoint A (⋃₀ (P.arcs \ {A})) :=
    disjoint_sUnion_right.2 fun B hB => P.disjoint_arcs hA hB.1 (Ne.symm hB.2)
  refine Subset.antisymm ?_
    ((isPreconnected_of_mem_arcs hA).subset_connectedComponentIn hz (subset_sUnion_of_mem hA))
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn A
    (⋃₀ (P.arcs \ {A})) (isCompact_of_mem_arcs hA).isClosed (isClosed_sUnion sdiff_subset) ?_
    (by rw [hd.inter_eq, inter_empty])).resolve_right fun h =>
      disjoint_left.1 hd hz (h (mem_connectedComponentIn ⟨A, hA, hz⟩))
  rintro w hw
  obtain ⟨B, hB, hwB⟩ := connectedComponentIn_subset _ _ hw
  by_cases h : B = A
  exacts [.inl (h ▸ hwB), .inr ⟨B, ⟨hB, h⟩, hwB⟩]

namespace TangleDiagram.Drawing

variable {k : ℕ} {T : TangleDiagram k} (P : T.Drawing)

theorem mem_curve_iff_retract {z : ℂ} (hz : ‖z‖ ≤ 1) (hc : ∀ c, z ≠ P.centre c) :
    z ∈ P.curve ↔ P.retract z ∈ ⋃₀ P.arcs := by
  obtain ⟨δ, h⟩ := P.exists_hasCollar
  by_cases hzc : ∃ c w, ‖w‖ ≤ 1 ∧ P.coord c w = z
  · obtain ⟨c, w, hw, rfl⟩ := hzc
    have h0 : w ≠ 0 := fun h0 => hc c (by rw [h0, HoledDisc.coord, mul_zero, add_zero])
    have h1 : ‖w / ‖w‖‖ = 1 := by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)]
    rw [HoledDisc.retract_coord c h0 hw, coord_mem_curve_iff h (by linarith [h.pos]),
      ← div_norm_mem_circlePoints_four h0, h.coord_mem_iff c _ h1.ge (by linarith [h.pos]), h1,
      Complex.ofReal_one, div_one]
  · have hs : z ∈ P.surface :=
      P.mem_surface_iff_coord.2 ⟨hz, fun c w hw e => hzc ⟨c, w, hw.le, e⟩⟩
    rw [HoledDisc.retract_eq hs, curve, mem_union, or_iff_left]
    simp only [mem_iUnion]
    rintro ⟨c, b, w, hw, e⟩
    exact hzc ⟨c, w, hw.1, e⟩

/-- The strands without the crossings are the arcs, prolonged to the crossings. -/
theorem curve_sdiff : P.curve \ range P.centre = P.spread (⋃₀ P.arcs) := by
  ext z
  constructor
  · rintro ⟨hz, hc⟩
    have h1 := mem_closedBall_zero_iff.1 (P.picture.curve_subset hz)
    have h2 : ∀ c, z ≠ P.centre c := fun c e => hc ⟨c, e.symm⟩
    exact ⟨h1, h2, (P.mem_curve_iff_retract h1 h2).1 hz⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(P.mem_curve_iff_retract h1 h2).2 h3, fun ⟨c, e⟩ => h2 c e.symm⟩

/-- The disc without the strands is the union of the regions, prolonged to the crossings. -/
theorem closedBall_sdiff_curve :
    closedBall 0 1 \ P.curve = P.spread (P.surface \ ⋃₀ P.arcs) := by
  ext z
  constructor
  · rintro ⟨hz, hc⟩
    have h1 := mem_closedBall_zero_iff.1 hz
    have h2 : ∀ c, z ≠ P.centre c := by
      rintro c rfl
      exact hc (.inr (mem_iUnion₂.2
        ⟨c, true, 0, by simp, by rw [HoledDisc.coord, mul_zero, add_zero]⟩))
    exact ⟨h1, h2, HoledDisc.retract_mem_surface h2,
      fun h3 => hc ((P.mem_curve_iff_retract h1 h2).2 h3)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨mem_closedBall_zero_iff.2 h1, fun h => h3.2 ((P.mem_curve_iff_retract h1 h2).1 h)⟩

variable {P} {A : Set ℂ} {z : ℂ}

/-- The pieces of the strands between the crossings are the arcs, prolonged to the crossings. -/
theorem connectedComponentIn_of_mem_arcs (hA : A ∈ P.arcs) (hz : z ∈ P.spread A) :
    z ∈ P.curve \ range P.centre ∧
      connectedComponentIn (P.curve \ range P.centre) z = P.spread A := by
  have h1 : z ∈ P.spread (⋃₀ P.arcs) := ⟨hz.1, hz.2.1, A, hA, hz.2.2⟩
  rw [curve_sdiff, HoledDisc.connectedComponentIn_spread P.sUnion_arcs_subset h1,
    ArcPicture.connectedComponentIn_sUnion_arcs hA hz.2.2]
  exact ⟨h1, rfl⟩

variable (P) in
/-- The piece of a strand, up to the next crossings, on which the marked point `x` lies. -/
def piece (x : ArcEnd T.Crossing (fun _ => 4) k) : Set ℂ :=
  connectedComponentIn (P.curve \ range P.centre) (P.mark x)

theorem piece_eq (hA : A ∈ P.arcs) {x : ArcEnd T.Crossing (fun _ => 4) k} (hx : P.mark x ∈ A) :
    P.piece x = P.spread A :=
  (connectedComponentIn_of_mem_arcs hA
    (HoledDisc.subset_spread ((subset_sUnion_of_mem hA).trans P.sUnion_arcs_subset) hx)).2

variable (P) in
theorem mark_mem_strands (x : ArcEnd T.Crossing (fun _ => 4) k) :
    P.mark x ∈ P.curve \ range P.centre := by
  obtain ⟨A, hA, hx⟩ := P.exists_arc x
  exact (connectedComponentIn_of_mem_arcs hA
    (HoledDisc.subset_spread ((subset_sUnion_of_mem hA).trans P.sUnion_arcs_subset) hx)).1

variable (P) in
/-- The points of a strand near the end, at the marked point `x`, of the piece on which `x` lies:
the end of the diagram, or the points of the strand near the crossing. -/
noncomputable def tip : ArcEnd T.Crossing (fun _ => 4) k → Filter ℂ
  | .inl q => pure (P.mark (.inl q))
  | .inr ⟨c, p⟩ => map (fun r : ℝ => P.coord c (r * Circle.exp (markAngle 4 p))) (𝓝[>] 0)

instance (x : ArcEnd T.Crossing (fun _ => 4) k) : (P.tip x).NeBot := by
  rcases x with q | ⟨c, p⟩
  exacts [pure_neBot, map_neBot]

/-- The regions of a tangle diagram are the regions of a drawing, prolonged to the crossings. -/
theorem connectedComponentIn_of_mem_regions (hA : A ∈ P.regions) (hz : z ∈ P.spread A) :
    z ∈ closedBall 0 1 \ P.curve ∧
      connectedComponentIn (closedBall 0 1 \ P.curve) z = P.spread A := by
  have h1 : z ∈ P.spread (P.surface \ ⋃₀ P.arcs) :=
    ⟨hz.1, hz.2.1, ArcPicture.subset_of_mem_regions hA hz.2.2⟩
  rw [closedBall_sdiff_curve, HoledDisc.connectedComponentIn_spread sdiff_subset h1]
  refine ⟨h1, congrArg _ ?_⟩
  obtain ⟨a, -, rfl⟩ := hA
  rw [connectedComponentIn_eq hz.2.2]

variable {L : Fin T.arcs.loops → Set ℂ} {R : Fin T.regions → Set ℂ}
  (h : P.IsNumbering T.outside L R)
include h

theorem region_subset (r : Fin T.regions) : R r ⊆ P.surface := fun _ hz =>
  (ArcPicture.subset_of_mem_regions (h.regions.mapsTo (mem_univ r)) hz).1

theorem injective_spread : Function.Injective fun r => P.spread (R r) := fun r s hrs =>
  h.regions.injOn (mem_univ r) (mem_univ s)
    (HoledDisc.injOn_spread (region_subset h r) (region_subset h s) hrs)

/-- The regions on the two sides of a closed piece of a strand. -/
theorem mem_sides_iff (l : Fin T.arcs.loops) (r : Fin T.regions) :
    r ∈ T.sides l ↔ (L l ∩ closure (P.spread (R r))).Nonempty := by
  obtain ⟨hA, hJ⟩ := h.closed_arcs.mapsTo (mem_univ l)
  have hi := ArcPicture.subset_inner_of_isJordanCurve hA hJ
  refine (h.sides l r).trans (iff_of_eq (congrArg _ ?_))
  refine Subset.antisymm (inter_subset_inter_right _ (closure_mono
    (HoledDisc.subset_spread (region_subset h r)))) fun z hz => ⟨hz.1, ?_⟩
  refine closure_mono ?_ (P.isOpen_inner.inter_closure ⟨hi hz.1, hz.2⟩)
  exact fun w hw => (HoledDisc.mem_spread_iff (P.inner_subset_surface hw.1)).1 hw.2

/-- A region lies inside a closed piece of a strand if its part off the crossings does. -/
theorem spread_subset_inside_iff (l : Fin T.arcs.loops)
    (r : Fin T.regions) : P.spread (R r) ⊆ inside (L l) ↔ R r ⊆ inside (L l) := by
  have hr := h.regions.mapsTo (mem_univ r)
  refine ⟨(HoledDisc.subset_spread (region_subset h r)).trans, fun h1 => ?_⟩
  obtain ⟨z, hz⟩ := ArcPicture.nonempty_of_mem_regions hr
  have hz' := HoledDisc.subset_spread (region_subset h r) hz
  have h2 := fun w (hw : w ∈ P.spread (R r)) => (connectedComponentIn_of_mem_regions hr hw).1
  refine subset_inside_of_isPreconnected ?_ ?_ hz' (h1 hz)
  · rw [← (connectedComponentIn_of_mem_regions hr hz').2]
    exact isPreconnected_connectedComponentIn
  · exact disjoint_left.2 fun w hw hl =>
      (h2 w hw).2 (.inl ⟨_, (h.closed_arcs.mapsTo (mem_univ l)).1, hl⟩)

/-- The piece of a strand at a marked point ends at the partner of the point. -/
theorem piece_pair (x : ArcEnd T.Crossing (fun _ => 4) k) :
    P.piece (T.arcs.pair x) = P.piece x := by
  obtain ⟨A, hA, hA'⟩ := h.pair x
  exact (piece_eq hA hA'.right_mem).trans (piece_eq hA hA'.left_mem).symm

/-- A piece of a strand has no further marked points than its two ends. -/
theorem eq_or_of_piece_eq {x y : ArcEnd T.Crossing (fun _ => 4) k} (hxy : P.piece x = P.piece y) :
    y = x ∨ y = T.arcs.pair x := by
  obtain ⟨A, hA, hA'⟩ := h.pair x
  obtain ⟨B, hB, hB'⟩ := h.pair y
  rw [piece_eq hA hA'.left_mem, piece_eq hB hB'.left_mem] at hxy
  obtain rfl : A = B := HoledDisc.injOn_spread
    ((subset_sUnion_of_mem hA).trans P.sUnion_arcs_subset)
    ((subset_sUnion_of_mem hB).trans P.sUnion_arcs_subset) hxy
  exact (hB'.left_eq_or hA').imp (fun e => P.mark_injective e) fun e => P.mark_injective e

end TangleDiagram.Drawing

end BarNatan
