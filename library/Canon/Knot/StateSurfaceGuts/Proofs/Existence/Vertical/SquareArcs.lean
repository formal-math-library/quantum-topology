/-
The arcs in which normal squares of a family meet thin slabs.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.SquareCrossings
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalBandSides
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalRim

/-!
# The arcs of squares on the discs

At its crossings a normal square of a family meets the middle discs in arcs with exactly their
ends on the rims, inside edges; in thin slabs it is their product.

## Main results

* `SkeinStructure.Guts.SquareCrossings.slab_mem_range_iff`
* `SkeinStructure.Guts.SquareCrossings.norm_chord_eq_one_iff`,
  `SkeinStructure.Guts.SquareCrossings.im_pow_chord_pos`
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m} {η : ℝ}

/-- A point of the rim off the parabolic part lies inside an edge. -/
theorem DiscSystem.im_pow_pos_of_slab_mem {i : Fin m} (hk : D.sides i ≠ 0)
    {z : closedBall (0 : ℂ) 1} {t : ℝ}
    (h : D.slab i (z, t) ∈ P \ parabolic P) : 0 < ((z : ℂ) ^ D.sides i).im := by
  obtain ⟨θ, rfl⟩ := DiscSystem.exists_eq_rimPoint ((D.slab_mem_iff i (z, t)).1 h.1).1
  rw [DiscSystem.im_pow_rimPoint]
  exact (DiscSystem.slab_rimPoint_mem_iff hk θ t).1 h

namespace SquareCrossings

variable {c : C(I × I, X)}

/-- At a crossing the square is the arc on the middle disc. -/
theorem apply_times (J : SquareCrossings D c η) (w : J.times) (u : I) :
    c ((w : I), u) = D.slab (J.disc w) (J.chord w u, 0) := by
  rw [J.eq_slab w w (by simpa using J.width_pos.le) u]
  simp

/-- The arcs of a square are embedded. -/
theorem isEmbedding_chord (J : SquareCrossings D c η) (hc : Function.Injective c) (w : J.times) :
    IsEmbedding (J.chord w) := by
  refine ((J.chord w).continuous.isClosedEmbedding fun u v h => ?_).isEmbedding
  exact (Prod.mk.inj (hc (show c ((w : I), u) = c ((w : I), v) by
    rw [J.apply_times, J.apply_times, h]))).2

/-- In a thin slab a square is the product of its arcs. -/
theorem slab_mem_range_iff (J : SquareCrossings D c η) {i : Fin m} {z : closedBall (0 : ℂ) 1}
    {t : ℝ} (ht : |t| ≤ η) :
    D.slab i (z, t) ∈ range c ↔ ∃ w, J.disc w = i ∧ z ∈ range (J.chord w) := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨w, hwi, hwz, -⟩ := J.eq_of_slab i z t ht p hp
    exact ⟨w, hwi, _, hwz⟩
  · rintro ⟨w, rfl, u, rfl⟩
    obtain ⟨hlo, hhi⟩ := J.width_lt w
    have hsg : |J.sign w * t| ≤ η := by
      rcases J.sign_eq w with e | e <;> rw [e] <;> simpa using ht
    refine ⟨(⟨((w : I) : ℝ) + J.sign w * t, by linarith [(abs_le.1 hsg).1],
      by linarith [(abs_le.1 hsg).2]⟩, u), ?_⟩
    rw [J.eq_slab w _ (by simpa using hsg) u]
    congr 2
    show J.sign w * (((w : I) : ℝ) + J.sign w * t - (w : I)) = t
    rcases J.sign_eq w with e | e <;> rw [e] <;> ring

variable {k l : ℕ} {a : Fin k → C(Circle × I, X)} {q : Fin l → C(I × I, X)}
  {j : Fin l}

/-- A crossing is inside the unit interval. -/
private theorem times_ne (J : SquareCrossings D c η) (w : J.times) :
    (w : I) ≠ 0 ∧ (w : I) ≠ 1 := by
  obtain ⟨hlo, hhi⟩ := J.width_lt w
  have hpos := J.width_pos
  constructor <;> intro e
  · rw [e, Icc.coe_zero] at hlo
    linarith
  · rw [e, Icc.coe_one] at hhi
    linarith

/-- The ends of an arc are the points on the rim. -/
theorem norm_chord_eq_one_iff (H : IsBandFamily P a q) (J : SquareCrossings D (q j) η)
    (w : J.times) (u : I) : ‖(J.chord w u : ℂ)‖ = 1 ↔ u = 0 ∨ u = 1 := by
  refine ⟨fun h => ?_, fun h => ((D.slab_mem_iff _ _).1
    (show D.slab (J.disc w) (J.chord w u, 0) ∈ P from
      J.apply_times w u ▸ ((H.square j).2.2 _).2 h)).1⟩
  have hb : q j ((w : I), u) ∈ TopManifold.boundary 3 X := by
    rw [J.apply_times]
    exact (D.slab_mem_boundary_iff _ _).2 h
  exact ((H.square_boundary j _).1 hb).resolve_left (not_or.2 (J.times_ne w))

/-- The ends of an arc are inside edges. -/
theorem im_pow_chord_pos (H : IsBandFamily P a q) (J : SquareCrossings D (q j) η) (w : J.times)
    (hk : D.sides (J.disc w) ≠ 0) {u : I} (hu : u = 0 ∨ u = 1) :
    0 < ((J.chord w u : ℂ) ^ D.sides (J.disc w)).im := by
  refine DiscSystem.im_pow_pos_of_slab_mem hk (t := 0) ?_
  rw [← J.apply_times]
  refine ⟨((H.square j).2.2 _).2 hu, fun h => ?_⟩
  exact not_or.2 (J.times_ne w) (H.corner j _ (((H.square j).2.2 _).2 hu) h)

/-- Different crossings of a family have disjoint arcs. -/
theorem disjoint_range_chord (H : IsBandFamily P a q) {j' : Fin l} {η' : ℝ}
    (J : SquareCrossings D (q j) η) (J' : SquareCrossings D (q j') η') {w : J.times}
    {w' : J'.times} (hne : j = j' → (w : I) ≠ w') (hd : J.disc w = J'.disc w') :
    Disjoint (range (J.chord w)) (range (J'.chord w')) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  have he : q j' ((w' : I), v) = q j ((w : I), u) := by
    rw [J.apply_times, J'.apply_times, hv, hd]
  obtain rfl : j = j' := by
    by_contra h
    exact disjoint_left.1 (H.disjoint (i := Sum.inr j) (j := Sum.inr j')
      fun e => h (Sum.inr_injective e)) ⟨_, rfl⟩ ⟨_, he⟩
  exact hne rfl (Prod.mk.inj ((H.square j).1.injective he.symm)).1

end SquareCrossings

end SkeinStructure.Guts

end
