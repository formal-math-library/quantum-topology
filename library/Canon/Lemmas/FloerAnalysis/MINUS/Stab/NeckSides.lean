/-
The two sides of a circle of the long neck, and the number of points of a tuple on a side.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.FreeSegment
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckScale
import Canon.Lemmas.SymmetricProduct.Topology

/-!
# The sides of a circle of the neck

A circle `|ζ| = ρ` of the long neck cuts the model into the side of the torus and the side of the
old surface.  Along a connected set of times at which no point of a continuous family of tuples is
on the circle, the number of points on the side of the torus is constant; so, far from finitely
many small squares about the times at which a point is on the circle, it is the number on the
edge.

## Main definitions

* `FloerAnalysis.Stab.innerSide c c₀ ρ`, `FloerAnalysis.Stab.neckCircle c c₀ ρ`: the side of the
  torus and the circle.

## Main results

* `FloerAnalysis.Stab.IsShrunkCoordinate.frontier_innerSide`: the boundary of the side.
* `FloerAnalysis.Stab.countP_eq_of_isPreconnected`: the number of points is constant.
* `FloerAnalysis.Stab.countP_eq_of_far`: far from the squares it is the number on the edge.
-/

open Set Metric Topology Filter SymmetricProductSpace
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Stab

open BoundaryCoordinates HeegaardFloer

section Count

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

open Classical in
/-- The number of points of a tuple in an open set is constant along a connected set of times at
which no point is in the boundary of that set. -/
theorem countP_eq_of_isPreconnected {T : Type*} [TopologicalSpace T] {L : Set T}
    (hL : IsPreconnected L) {v : T → SymmetricProductSpace S d} (hv : ContinuousOn v L)
    {U : Set S} (hU : IsOpen U) (hfr : ∀ z ∈ L, ∀ p ∈ points (v z), p ∉ frontier U)
    {z w : T} (hz : z ∈ L) (hw : w ∈ L) :
    (points (v z)).countP (· ∈ U) = (points (v w)).countP (· ∈ U) := by
  refine hL.constant (f := fun z => (points (v z)).countP (· ∈ U)) (fun y hy => ?_) hz hw
  obtain ⟨q, hq⟩ := mk_surjective (v y)
  set N : Set (Fin d → S) := Set.univ.pi fun k => if q k ∈ U then U else (closure U)ᶜ with hN
  have hNo : IsOpen N := isOpen_set_pi finite_univ fun k _ => by
    split_ifs
    exacts [hU, isClosed_closure.isOpen_compl]
  have hqN : q ∈ N := fun k _ => by
    dsimp only
    split_ifs with h
    · exact h
    · intro hcl
      refine hfr y hy (q k) (hq ▸ mem_points_mk.2 ⟨k, rfl⟩) ?_
      rw [hU.frontier_eq]
      exact ⟨hcl, h⟩
  have hev : ∀ᶠ z in 𝓝[L] y, v z ∈ SymmetricProductSpace.mk '' N :=
    (hv y hy).eventually ((SymmetricProductSpace.isOpenMap_mk _ hNo).mem_nhds ⟨q, hqN, hq⟩)
  refine tendsto_nhds_of_eventually_eq (hev.mono fun z hz => ?_)
  obtain ⟨r, hr, hrz⟩ := hz
  simp only [← hrz, ← hq, points_mk, Multiset.coe_countP]
  rw [List.ofFn_eq_map, List.ofFn_eq_map, List.countP_map, List.countP_map]
  refine List.countP_congr fun k _ => ?_
  have hk := hr k (mem_univ k)
  simp only [Function.comp_apply, decide_eq_true_eq]
  dsimp only at hk
  split_ifs at hk with h
  · exact iff_of_true hk h
  · exact iff_of_false (fun h' => hk (subset_closure h')) h

open Classical in
/-- **Far from the squares** the number of points in `U` is the number on the edge. -/
theorem countP_eq_of_far {v : ℝ × ℝ → SymmetricProductSpace S d}
    (hv : ContinuousOn v (Icc (0 : ℝ) 1 ×ˢ univ)) {U : Set S} (hU : IsOpen U) {m : ℕ}
    (hedge : ∀ t : ℝ, (points (v (0, t))).countP (· ∈ U) = m) {ι : Type*} [Finite ι]
    {c : ι → ℝ × ℝ} {δ : ℝ} {N : ℕ} (hN : Nat.card ι ≤ N)
    (hfr : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ i, δ < dist z (c i)) →
      ∀ p ∈ points (v z), p ∉ frontier U)
    {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hfar : ∀ i, (4 * N + 5) * δ < dist z (c i)) :
    (points (v z)).countP (· ∈ U) = m := by
  obtain ⟨L, hL, hLT, hzL, ⟨t, ht⟩, hfree⟩ := exists_free_segment hN hz hfar
  rw [countP_eq_of_isPreconnected hL (hv.mono hLT) hU
    (fun w hw => hfr w (hLT hw) fun i => hfree i w hw) hzL ht, hedge t]

end Count

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  (c c₀ : BoundaryCoordinates X 1)

/-- The side of the torus of the circle `|ζ| = ρ`. -/
def innerSide (ρ : ℝ) : Set (ModelSurface c) :=
  (newMap c).target ∪
    oldMap c '' ((oldMap c).source ∩ ((c₀.coord 0).source ∩ c₀.coord 0 ⁻¹' ball 0 ρ))

/-- The circle `|ζ| = ρ` of the model. -/
def neckCircle (ρ : ℝ) : Set (ModelSurface c) :=
  oldMap c '' ((oldMap c).source ∩ ((c₀.coord 0).source ∩ c₀.coord 0 ⁻¹' sphere 0 ρ))

/-- The side is open. -/
theorem isOpen_innerSide (ρ : ℝ) : IsOpen (innerSide c c₀ ρ) :=
  (newMap c).open_target.union ((oldMap c).isOpen_image_of_subset_source
    ((oldMap c).open_source.inter ((c₀.coord 0).isOpen_inter_preimage isOpen_ball))
    inter_subset_left)

variable {c c₀} {l ρ : ℝ} (hc : IsShrunkCoordinate c c₀ l)
include hc

/-- A point of the disc of radius `4 l` of the coordinate is on the torus piece. -/
theorem IsShrunkCoordinate.oldMap_mem_newMap_target {x : X} (hx : x ∈ (oldMap c).source)
    (hx₀ : x ∈ (c₀.coord 0).source) (h : ‖c₀.coord 0 x‖ < 4 * l) :
    oldMap c x ∈ (newMap c).target :=
  Stab.oldMap_mem_newMap_target c hx ((hc.mem_source x).2 ⟨hx₀, h⟩)

/-- A point of the old piece that is on the torus piece is in that disc. -/
theorem IsShrunkCoordinate.norm_lt_of_mem_newMap_target {x : X} (hx : x ∈ (oldMap c).source)
    (h : oldMap c x ∈ (newMap c).target) :
    x ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 x‖ < 4 * l :=
  (hc.mem_source x).1 (mem_coord_source_of_mem_newMap_target c hx h)

/-- Membership of a point of the old piece in the side. -/
theorem IsShrunkCoordinate.oldMap_mem_innerSide_iff (hρ : 4 * l ≤ ρ) {x : X}
    (hx : x ∈ (oldMap c).source) :
    oldMap c x ∈ innerSide c c₀ ρ ↔ x ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 x‖ < ρ := by
  constructor
  · rintro (h | ⟨y, ⟨hy, hy₀, hyρ⟩, he⟩)
    · exact ⟨(hc.norm_lt_of_mem_newMap_target hx h).1,
        (hc.norm_lt_of_mem_newMap_target hx h).2.trans_le hρ⟩
    · obtain rfl := (oldMap c).injOn hy hx he
      exact ⟨hy₀, mem_ball_zero_iff.1 hyρ⟩
  · exact fun h => Or.inr ⟨x, ⟨hx, h.1, mem_ball_zero_iff.2 h.2⟩, rfl⟩

/-- **The boundary of the side** is in the circle. -/
theorem IsShrunkCoordinate.frontier_innerSide [CompactSpace X] (hρ : 4 * l ≤ ρ)
    (hρ4 : ρ < 4) : frontier (innerSide c c₀ ρ) ⊆ neckCircle c c₀ ρ := by
  rw [(isOpen_innerSide c c₀ ρ).frontier_eq]
  rintro z ⟨hcl, hz⟩
  rcases mem_oldMap_target_or c z with h | h
  swap
  · exact absurd (Or.inl h) hz
  set x := (oldMap c).symm z with hxdef
  have hx : x ∈ (oldMap c).source := (oldMap c).map_target h
  have hxz : oldMap c x = z := (oldMap c).right_inv h
  by_contra hnc
  have hK : IsClosed ((c₀.coord 0).symm '' closedBall 0 ρ) :=
    ((isCompact_closedBall _ _).image_of_continuousOn ((c₀.coord 0).continuousOn_symm.mono (by
      rw [hc.target₀]; exact closedBall_subset_ball hρ4))).isClosed
  have hxK : x ∉ (c₀.coord 0).symm '' closedBall 0 ρ := by
    rintro ⟨w, hw, he⟩
    have hwt : w ∈ (c₀.coord 0).target := by
      rw [hc.target₀]; exact closedBall_subset_ball hρ4 hw
    have hx₀ : x ∈ (c₀.coord 0).source := he ▸ (c₀.coord 0).map_target hwt
    have hxw : c₀.coord 0 x = w := by rw [← he, (c₀.coord 0).right_inv hwt]
    rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with hlt | heq
    · exact hz (hxz ▸ (hc.oldMap_mem_innerSide_iff hρ hx).2 ⟨hx₀, hxw.symm ▸ hlt⟩)
    · exact hnc ⟨x, ⟨hx, hx₀, mem_sphere_zero_iff_norm.2 (hxw.symm ▸ heq)⟩, hxz⟩
  have hO : oldMap c '' ((oldMap c).source ∩ ((c₀.coord 0).symm '' closedBall 0 ρ)ᶜ) ∈ 𝓝 z :=
    ((oldMap c).isOpen_image_of_subset_source ((oldMap c).open_source.inter hK.isOpen_compl)
      inter_subset_left).mem_nhds ⟨x, ⟨hx, hxK⟩, hxz⟩
  obtain ⟨-, ⟨y, ⟨hy, hyK⟩, rfl⟩, hyin⟩ := mem_closure_iff_nhds.1 hcl _ hO
  obtain ⟨hy₀, hyρ⟩ := (hc.oldMap_mem_innerSide_iff hρ hy).1 hyin
  exact hyK ⟨c₀.coord 0 y, mem_closedBall_zero_iff.2 hyρ.le, (c₀.coord 0).left_inv hy₀⟩

end FloerAnalysis.Stab
