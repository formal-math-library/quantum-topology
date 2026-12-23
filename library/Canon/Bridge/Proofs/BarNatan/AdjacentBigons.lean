/-
Two bigons on the same two crossings.
-/
import Canon.Bridge.Proofs.BarNatan.BigonPair
import Canon.Bridge.Proofs.BarNatan.OtherLobe
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.DiagonalChainMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.RelabelledMap
import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Identify

/-!
# A second move at an adjacent bigon

Two second moves that add the same two crossings, read in opposite orders, may take away two bigons
with a common side.  Their states with a small circle are then exchanged, and the small circle of
each is the circle of one free circle of the diagram before the move.  The inclusion of the one
followed by the retraction of the other is the flip of that circle, so the two maps differ by
twists.

## Main definitions

* `Canon.LinkHomology.ReidemeisterTwoData.HaveCommonSide`,
  `Canon.LinkHomology.ReidemeisterTwoData.IsAdjacent`.

## Main results

* `Canon.LinkHomology.ReidemeisterTwoData.IsAdjacent.bigonPair`: the circles of the two mixed
  states;
* `Canon.LinkHomology.ReidemeisterTwoData.IsAdjacent.compat`: compatible colourings of the one move
  are compatible with the other up to the free circle;
* `Canon.LinkHomology.ReidemeisterTwoData.IsAdjacent.compat_other`: they are compatible with the
  other after that circle has changed its colour;
* `Canon.LinkHomology.ReidemeisterTwoData.IsAdjacent.toKobUpToSign_map` and
  `Canon.LinkHomology.ReidemeisterTwoData.IsAdjacent.toKobUpToSign_map_inverse`: their maps differ
  by the twists.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology.ReidemeisterTwoData

open _root_.Canon.BarNatan _root_.BarNatan UnorientedVirtualTangleDiagram

variable {D D' D'' : LinkDiagram}

/-- The two bigons of `M` and `N` have a common side and their corners in opposite order. -/
structure HaveCommonSide (M : ReidemeisterTwoData D D') (N : ReidemeisterTwoData D D'')
    (R : D''.Relabelling D') : Prop where
  /-- The old crossings correspond. -/
  crossing_old : ∀ c, R.crossing (N.old c) = M.old c
  /-- The first corner of the one is the second of the other. -/
  crossing_a : R.crossing N.crossingA = M.crossingB
  /-- The second corner of the one is the first of the other. -/
  crossing_b : R.crossing N.crossingB = M.crossingA
  /-- The bigons have one side in common. -/
  slots : (N.s = M.t ∧ N.t = M.s) ∨ (N.s = M.t + 2 ∧ N.t = M.s + 2)

/-- Two bigons with a common side, and `k` is the free circle that becomes their circle. -/
structure IsAdjacent (M : ReidemeisterTwoData D D') (N : ReidemeisterTwoData D D'')
    (R : D''.Relabelling D') (k : Fin D.numFreeCircles) : Prop extends HaveCommonSide M N R where
  /-- The circle of the second bigon is that of `k`. -/
  circle_self : ∃ p, N.IsInnerPoint p ∧
    markedCircle (R.point p) {M.crossingB} = markedCircle (M.freeCircle k) {M.crossingB}
  /-- The other free circles have one point off the two bigons. -/
  circle_ne : ∀ j, j ≠ k → ∃ p, ¬ N.IsInnerPoint p ∧ ¬ M.IsInnerPoint (R.point p) ∧
    markedCircle (R.point p) {M.crossingB} = markedCircle (M.freeCircle j) {M.crossingB} ∧
    markedCircle p {N.crossingB} = markedCircle (N.freeCircle j) {N.crossingB}

/-- The points that a state in the mixed resolution puts on the circle of a free circle. -/
theorem markedCircle_freeCircle (M : ReidemeisterTwoData D D') {j : Fin D.numFreeCircles}
    {q : MarkedPoint D'.toUnorientedDiagram}
    (h : markedCircle q {M.crossingB} = markedCircle (M.freeCircle j) {M.crossingB})
    {S : Finset (Fin D'.numCrossings)} (ha : M.crossingA ∉ S) (hb : M.crossingB ∈ S) :
    markedCircle q S = markedCircle (M.freeCircle j) S := by
  obtain ⟨p, hp⟩ := M.exists_identify q
  have h₀ := (hp _ (by simp [M.crossingA_ne_crossingB]) (Finset.mem_singleton_self _)).symm.trans h
  rcases p with z | l
  · exact absurd (((markedCircle_inl_eq_iff _).2 (Setoid.refl' _ _)).trans h₀)
      fun e => by
        obtain hne := (M.freeCircle_range _).1 ⟨j, rfl⟩ z.1 z.2
        exact hne e
  · exact M.freeCircle_injective h₀ ▸ hp S ha hb

/-- With both corners `0`-smoothed all slots at the first corner lie on one circle. -/
theorem markedCircle_crossingA (M : ReidemeisterTwoData D D') {S : Finset (Fin D'.numCrossings)}
    (ha : M.crossingA ∉ S) (hb : M.crossingB ∉ S) (u : Fin 4) :
    markedCircle (.inl (M.crossingA, u)) S = markedCircle (.inl (M.crossingA, M.s)) S := by
  have inner : ∀ x, M.IsInner x →
      markedCircle (.inl x) S = markedCircle (.inl (M.crossingA, M.s + 1)) S := fun x hx =>
    (M.markedCircle_retractA ha hb (.inl x)).symm.trans
      (congrArg (markedCircle · S) (if_pos ⟨x, rfl, hx⟩))
  have hs := inner _ (Or.inl rfl)
  refine Eq.trans ?_ hs.symm
  obtain rfl | rfl | rfl | rfl : u = M.s ∨ u = M.s + 3 ∨ u = M.s + 1 ∨ u = M.s + 2 := by
    generalize M.s = s
    revert s u
    decide
  · exact hs
  · exact inner _ (Or.inr (Or.inl rfl))
  · rfl
  · refine Eq.trans ?_ (inner _ (Or.inr (Or.inl rfl)))
    exact (markedCircle_inl_eq_iff _).2
      (.rel _ _ (Or.inr ((smoothPartner_even S M.crossingA M.s_even).2 ha).2.2.1))

/-- A point is off the bigon exactly when it avoids the ends of the two new sides. -/
theorem not_isInnerPoint_iff (M : ReidemeisterTwoData D D')
    (p : MarkedPoint D'.toUnorientedDiagram) :
    ¬ M.IsInnerPoint p ↔
      ∀ y ∈ (ReidemeisterMove.two M).newSides, p ≠ .inl y ∧ p ≠ .inl (D'.edge y) := by
  constructor
  · intro hp y hy
    have hy' : y = (M.crossingA, M.s) ∨ y = (M.crossingA, M.s + 3) := by
      simpa [ReidemeisterMove.newSides] using hy
    refine ⟨fun e => hp ⟨y, e, ?_⟩, fun e => hp ⟨_, e, ?_⟩⟩
    · rcases hy' with rfl | rfl <;> simp [IsInner]
    · rcases hy' with rfl | rfl <;> simp [IsInner, M.edge_s, M.edge_s_add_three]
  · rintro hn ⟨y, e₀, hy⟩
    have hs : ∀ z ∈ (ReidemeisterMove.two M).newSides, y ≠ z ∧ y ≠ D'.edge z := fun z hz =>
      ⟨fun h => (hn z hz).1 (h ▸ e₀), fun h => (hn z hz).2 (h ▸ e₀)⟩
    simp [ReidemeisterMove.newSides, M.edge_s, M.edge_s_add_three] at hs
    rcases hy with rfl | rfl | rfl | rfl <;> simp at hs

theorem isInnerPoint_inl (M : ReidemeisterTwoData D D') (x : Fin D'.numCrossings × Fin 4) :
    M.IsInnerPoint (.inl x) ↔ M.IsInner x :=
  ⟨fun ⟨_, e, h⟩ => Sum.inl_injective e ▸ h, fun h => ⟨x, rfl, h⟩⟩

namespace HaveCommonSide

variable {M : ReidemeisterTwoData D D'} {N : ReidemeisterTwoData D D''}
  {R : D''.Relabelling D'} (H : HaveCommonSide M N R)

include H

theorem image_old (B : Finset (Fin D.numCrossings)) :
    (B.image N.old).image R.crossing = B.image M.old := by
  rw [Finset.image_image]
  exact Finset.image_congr fun c _ => H.crossing_old c

theorem image_straight (B : Finset (Fin D.numCrossings)) :
    (insert N.crossingB (B.image N.old)).image R.crossing =
      insert M.crossingA (B.image M.old) := by
  rw [Finset.image_insert, H.crossing_b, H.image_old]

theorem image_small (B : Finset (Fin D.numCrossings)) :
    (insert N.crossingA (B.image N.old)).image R.crossing =
      insert M.crossingB (B.image M.old) := by
  rw [Finset.image_insert, H.crossing_a, H.image_old]

theorem inner_corner {p : MarkedPoint D''.toUnorientedDiagram} (hp : N.IsInnerPoint p) :
    ∃ u, R.point p = .inl (M.crossingA, u) ∨ R.point p = .inl (M.crossingB, u) := by
  obtain ⟨x, rfl, rfl | rfl | rfl | rfl⟩ := hp
  exacts [⟨N.s, .inr (congrArg Sum.inl (Prod.ext H.crossing_a rfl))⟩,
    ⟨N.s + 3, .inr (congrArg Sum.inl (Prod.ext H.crossing_a rfl))⟩,
    ⟨N.t, .inl (congrArg Sum.inl (Prod.ext H.crossing_b rfl))⟩,
    ⟨N.t + 1, .inl (congrArg Sum.inl (Prod.ext H.crossing_b rfl))⟩]

omit H in
theorem point_surjective : Function.Surjective R.point := fun q => by
  rcases q with ⟨c, u⟩ | l
  · exact ⟨.inl (R.crossing.symm c, u),
      congrArg Sum.inl (Prod.ext (R.crossing.apply_symm_apply c) rfl)⟩
  · exact ⟨.inr (R.circle.symm l), congrArg Sum.inr (R.circle.apply_symm_apply l)⟩

/-- A point of the second bigon off the first has its opposite in the first off the second. -/
theorem exists_opposite {p : MarkedPoint D''.toUnorientedDiagram} (hp : N.IsInnerPoint p)
    (hq : ¬ M.IsInnerPoint (R.point p)) : ∃ x, p = .inl x ∧
      M.IsInnerPoint (R.point (.inl (D''.opposite x))) ∧
      ¬ N.IsInnerPoint (.inl (D''.opposite x)) := by
  obtain ⟨x, rfl, hx⟩ := hp
  refine ⟨x, rfl, ?_⟩
  have hM : ∀ (c : Fin D''.numCrossings) (u : Fin 4),
      M.IsInnerPoint (R.point (.inl (c, u))) ↔ M.IsInner (R.crossing c, u) := fun c u =>
    ⟨fun ⟨y, e, hy⟩ => by cases Sum.inl_injective e; exact hy, fun h => ⟨_, rfl, h⟩⟩
  simp only [UnorientedDiagram.opposite, hM, N.isInnerPoint_inl]
  rcases hx with rfl | rfl | rfl | rfl <;>
    simp only [hM, H.crossing_a, H.crossing_b, isInner_crossingA_iff,
      isInner_crossingB_iff] at hq ⊢ <;> revert hq <;>
    rcases H.slots with ⟨e, e'⟩ | ⟨e, e'⟩ <;> simp only [e, e'] <;>
    generalize M.s = s <;> generalize M.t = t <;> revert s t <;> decide

/-- A point of the first bigon off the second has its opposite in the second off the first. -/
theorem exists_opposite_inner {p : MarkedPoint D''.toUnorientedDiagram}
    (hp : M.IsInnerPoint (R.point p)) (hq : ¬ N.IsInnerPoint p) : ∃ x, p = .inl x ∧
      N.IsInnerPoint (.inl (D''.opposite x)) ∧
      ¬ M.IsInnerPoint (R.point (.inl (D''.opposite x))) := by
  rcases p with ⟨c, u⟩ | l
  swap
  · exact absurd hp fun ⟨_, e, _⟩ => Sum.inr_ne_inl e
  have hM : ∀ (c : Fin D''.numCrossings) (u : Fin 4),
      M.IsInnerPoint (R.point (.inl (c, u))) ↔ M.IsInner (R.crossing c, u) := fun c u =>
    ⟨fun ⟨y, e, hy⟩ => by cases Sum.inl_injective e; exact hy, fun h => ⟨_, rfl, h⟩⟩
  rw [hM] at hp
  obtain rfl | rfl : c = N.crossingB ∨ c = N.crossingA := by
    rcases hp with e | e | e | e <;> have e' := congrArg Prod.fst e
    · exact .inl (R.crossing.injective (e'.trans H.crossing_b.symm))
    · exact .inl (R.crossing.injective (e'.trans H.crossing_b.symm))
    · exact .inr (R.crossing.injective (e'.trans H.crossing_a.symm))
    · exact .inr (R.crossing.injective (e'.trans H.crossing_a.symm))
  all_goals
    refine ⟨_, rfl, ?_⟩
    simp only [UnorientedDiagram.opposite, hM, N.isInnerPoint_inl, H.crossing_a, H.crossing_b,
      isInner_crossingA_iff, isInner_crossingB_iff] at hp hq ⊢
    revert hp hq
    rcases H.slots with ⟨e, e'⟩ | ⟨e, e'⟩ <;> simp only [e, e'] <;>
      generalize M.s = s <;> generalize M.t = t <;> revert s t u <;> decide

/-- The first bigon has a point off the second. -/
theorem exists_inner : ∃ p, M.IsInnerPoint (R.point p) ∧ ¬ N.IsInnerPoint p := by
  have point : ∀ u, R.point (.inl (N.crossingB, u)) = .inl (M.crossingA, u) := fun u =>
    congrArg Sum.inl (Prod.ext H.crossing_b rfl)
  rcases H.slots with ⟨-, e⟩ | ⟨-, e⟩
  · refine ⟨.inl (N.crossingB, M.s + 3), ⟨_, point _, Or.inr (Or.inl rfl)⟩, ?_⟩
    rw [N.isInnerPoint_inl, isInner_crossingB_iff, e]
    generalize M.s = s
    revert s; decide
  · refine ⟨.inl (N.crossingB, M.s), ⟨_, point _, Or.inl rfl⟩, ?_⟩
    rw [N.isInnerPoint_inl, isInner_crossingB_iff, e]
    generalize M.s = s
    revert s; decide

/-- A slot at the corners outside both bigons. -/
theorem exists_outer : ∃ u, ¬ M.IsInnerPoint (R.point (.inl (N.crossingB, u))) ∧
    ¬ N.IsInnerPoint (.inl (N.crossingB, u)) := by
  have hM : ∀ u, M.IsInnerPoint (R.point (.inl (N.crossingB, u))) ↔
      M.IsInner (M.crossingA, u) := fun u => by
    rw [show R.point (.inl (N.crossingB, u)) = .inl (M.crossingA, u) from
      congrArg Sum.inl (Prod.ext H.crossing_b rfl)]
    exact ⟨fun ⟨z, e, hz⟩ => Sum.inl_injective e ▸ hz, fun h => ⟨_, rfl, h⟩⟩
  simp only [hM, N.isInnerPoint_inl, isInner_crossingA_iff, isInner_crossingB_iff]
  rcases H.slots with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;>
    generalize M.s = s <;> revert s <;> decide

variable (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
  (hD'' : (VirtualTangleDiagram.ofLinkDiagram D'').IsPlanar)

omit H in
include hD' hD'' in
/-- Renamed points are on one circle exactly when the points are. -/
theorem markedCircle_point_iff (S : Finset (Fin D''.numCrossings))
    (p q : MarkedPoint D''.toUnorientedDiagram) :
    markedCircle (R.point p) (S.image R.crossing) = markedCircle (R.point q) (S.image R.crossing) ↔
      markedCircle p S = markedCircle q S := by
  rw [← closedCircleOf_eq_iff_markedCircle hD', ← closedCircleOf_eq_iff_markedCircle hD'']
  exact closedCircleOf_relabel_iff hD'' hD' R S p q

omit H in
theorem not_mem_image_old (B : Finset (Fin D.numCrossings)) :
    M.crossingA ∉ B.image M.old ∧ M.crossingB ∉ B.image M.old := by
  simp [M.old_ne_crossingA, M.old_ne_crossingB]

include hD' hD'' in
/-- Off the two bigons the two mixed states have the same circles. -/
theorem outer_iff (B : Finset (Fin D.numCrossings))
    {p q : MarkedPoint D''.toUnorientedDiagram} (hp : ¬ N.IsInnerPoint p)
    (hp' : ¬ M.IsInnerPoint (R.point p)) (hq : ¬ N.IsInnerPoint q)
    (hq' : ¬ M.IsInnerPoint (R.point q)) :
    markedCircle (R.point p) (insert M.crossingA (B.image M.old)) =
        markedCircle (R.point q) (insert M.crossingA (B.image M.old)) ↔
      markedCircle (R.point p) (insert M.crossingB (B.image M.old)) =
        markedCircle (R.point q) (insert M.crossingB (B.image M.old)) := by
  rw [M.markedCircle_iff₀₀ (isPlanar_of_ofLinkDiagram hD') (not_mem_image_old B).1
    (not_mem_image_old B).2 hp' hq', ← H.image_small, ← H.image_old,
    markedCircle_point_iff hD' hD'', markedCircle_point_iff hD' hD'']
  exact (N.markedCircle_iff₀₀ (isPlanar_of_ofLinkDiagram hD'') (not_mem_image_old B).1
    (not_mem_image_old B).2 hp hq).symm

include hD' hD'' in
/-- With both corners `0`-smoothed all their slots lie on one circle. -/
theorem markedCircle_corner (B : Finset (Fin D.numCrossings)) {c : Fin D'.numCrossings}
    (hc : c = M.crossingA ∨ c = M.crossingB) (u : Fin 4) :
    markedCircle (.inl (c, u)) (B.image M.old) =
      markedCircle (.inl (M.crossingA, M.s)) (B.image M.old) := by
  have atA := M.markedCircle_crossingA (not_mem_image_old (M := M) B).1 (not_mem_image_old B).2
  have atB : ∀ v, markedCircle (.inl (M.crossingB, v)) (B.image M.old) =
      markedCircle (.inl (M.crossingB, N.s)) (B.image M.old) := fun v => by
    have := (markedCircle_point_iff (R := R) hD' hD'' (B.image N.old) _ _).2
      (N.markedCircle_crossingA (not_mem_image_old (M := N) B).1 (not_mem_image_old B).2 v)
    rwa [H.image_old, show ∀ w, R.point (.inl (N.crossingA, w)) = .inl (M.crossingB, w) from
      fun w => congrArg Sum.inl (Prod.ext H.crossing_a rfl),
      show R.point (.inl (N.crossingA, N.s)) = .inl (M.crossingB, N.s) from
      congrArg Sum.inl (Prod.ext H.crossing_a rfl)] at this
  rcases hc with rfl | rfl
  · exact atA u
  · exact ((atB u).trans (atB M.t).symm).trans
      ((markedCircle_inl_eq_iff _).2 (.rel _ _ (Or.inl M.edge_t)))

include hD' hD'' in
/-- A point of one bigon is beside the outer slot where it is not small. -/
theorem side_outer {u : Fin 4} (hu : ¬ M.IsInnerPoint (R.point (.inl (N.crossingB, u))))
    (hu' : ¬ N.IsInnerPoint (.inl (N.crossingB, u))) (B : Finset (Fin D.numCrossings))
    (p : MarkedPoint D''.toUnorientedDiagram) :
    (N.IsInnerPoint p → ¬ M.IsInnerPoint (R.point p) →
        markedCircle (R.point p) (insert M.crossingA (B.image M.old)) =
          markedCircle (R.point (.inl (N.crossingB, u))) (insert M.crossingA (B.image M.old))) ∧
      (M.IsInnerPoint (R.point p) → ¬ N.IsInnerPoint p →
        markedCircle (R.point p) (insert M.crossingB (B.image M.old)) =
          markedCircle (R.point (.inl (N.crossingB, u))) (insert M.crossingB (B.image M.old))) := by
  have key : ∀ (v : MarkedPoint D''.toUnorientedDiagram) (w : Fin 4) (c : Fin D'.numCrossings),
      (c = M.crossingA ∨ c = M.crossingB) → R.point v = .inl (c, w) →
      markedCircle (R.point v) (B.image M.old) =
        markedCircle (R.point (.inl (N.crossingB, u))) (B.image M.old) := fun v w c hc e => by
    rw [e, show R.point (.inl (N.crossingB, u)) = .inl (M.crossingA, u) from
      congrArg Sum.inl (Prod.ext H.crossing_b rfl)]
    exact (H.markedCircle_corner hD' hD'' B hc w).trans
      (H.markedCircle_corner hD' hD'' B (.inl rfl) u).symm
  refine ⟨fun hp hp' => ?_, fun hp hp' => ?_⟩
  · refine (M.markedCircle_iff₀₀ (isPlanar_of_ofLinkDiagram hD') (not_mem_image_old B).1
      (not_mem_image_old B).2 hp' hu).2 ?_
    obtain ⟨w, e | e⟩ := H.inner_corner hp
    exacts [key p w _ (.inl rfl) e, key p w _ (.inr rfl) e]
  · rw [← H.image_small, markedCircle_point_iff hD' hD'']
    refine (N.markedCircle_iff₀₀ (isPlanar_of_ofLinkDiagram hD'') (not_mem_image_old B).1
      (not_mem_image_old B).2 hp' hu').2 ((markedCircle_point_iff (R := R) hD' hD'' _ _ _).1 ?_)
    rw [H.image_old]
    obtain ⟨x, e, rfl | rfl | rfl | rfl⟩ := hp
    exacts [key p _ _ (.inl rfl) e, key p _ _ (.inl rfl) e, key p _ _ (.inr rfl) e,
      key p _ _ (.inr rfl) e]

end HaveCommonSide

namespace IsAdjacent

open HaveCommonSide (markedCircle_point_iff not_mem_image_old point_surjective)

variable {M : ReidemeisterTwoData D D'} {N : ReidemeisterTwoData D D''}
  {R : D''.Relabelling D'} {k : Fin D.numFreeCircles} (H : IsAdjacent M N R k)
  (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
  (hD'' : (VirtualTangleDiagram.ofLinkDiagram D'').IsPlanar)

include H

include hD' hD'' in
theorem small_self (B : Finset (Fin D.numCrossings)) (p : MarkedPoint D''.toUnorientedDiagram) :
    markedCircle (R.point p) (insert M.crossingB (B.image M.old)) =
        markedCircle (M.freeCircle k) (insert M.crossingB (B.image M.old)) ↔
      N.IsInnerPoint p := by
  obtain ⟨p₀, hp₀, h⟩ := H.circle_self
  rw [← M.markedCircle_freeCircle h (by simp [M.crossingA_ne_crossingB, M.old_ne_crossingA])
    (Finset.mem_insert_self _ _), ← H.image_small, markedCircle_point_iff hD' hD'']
  have ha := Finset.mem_insert_self N.crossingA (B.image N.old)
  have hb : N.crossingB ∉ insert N.crossingA (B.image N.old) := by
    simp [N.crossingA_ne_crossingB.symm, N.old_ne_crossingB]
  rw [(N.markedCircle_small ha hb).2 hp₀]
  exact N.markedCircle_small ha hb

include hD' hD'' in
theorem small_other (B : Finset (Fin D.numCrossings)) (p : MarkedPoint D''.toUnorientedDiagram) :
    markedCircle (R.point p) (insert M.crossingA (B.image M.old)) =
        markedCircle (R.point (N.freeCircle k)) (insert M.crossingA (B.image M.old)) ↔
      M.IsInnerPoint (R.point p) := by
  have ha := Finset.mem_insert_self M.crossingA (B.image M.old)
  have hb : M.crossingB ∉ insert M.crossingA (B.image M.old) := by
    simp [M.crossingA_ne_crossingB.symm, M.old_ne_crossingB]
  have hN₁ : N.crossingA ∉ insert N.crossingB (B.image N.old) := by
    simp [N.crossingA_ne_crossingB, N.old_ne_crossingA]
  have hN₂ := Finset.mem_insert_self N.crossingB (B.image N.old)
  obtain ⟨r, hr, -⟩ := H.exists_inner
  obtain ⟨q, hq⟩ := N.exists_identify r
  have h := hq _ hN₁ hN₂
  rw [← markedCircle_point_iff (R := R) hD' hD'', H.image_straight] at h
  have hinner : M.IsInnerPoint (R.point (N.identify q)) :=
    (M.markedCircle_small ha hb).1 (h.symm.trans ((M.markedCircle_small ha hb).2 hr))
  suffices hk : N.identify q = N.freeCircle k by
    rw [hk] at hinner
    rw [(M.markedCircle_small ha hb).2 hinner]
    exact M.markedCircle_small ha hb
  rcases q with z | j
  · obtain ⟨x, e, hx⟩ := hinner
    cases Sum.inl_injective e
    refine absurd ?_ (M.not_isInner_old z.1 z.2)
    rw [← H.crossing_old z.1]
    exact hx
  · by_cases hj : j = k
    · rw [hj]; rfl
    obtain ⟨p₁, -, hp', -, e⟩ := H.circle_ne j hj
    have e' := N.markedCircle_freeCircle e hN₁ hN₂
    rw [← markedCircle_point_iff (R := R) hD' hD'', H.image_straight] at e'
    exact absurd ((M.markedCircle_small ha hb).1
      (e'.trans ((M.markedCircle_small ha hb).2 hinner))) hp'

include hD hD' hD'' in
/-- **The circles of the two mixed states.** -/
theorem bigonPair (B : Finset (Fin D.numCrossings)) :
    ∃ (ea : (stateSmoothing hD B).Circle ≃
        (stateSmoothing hD' (insert M.crossingA (B.image M.old))).Circle)
      (eb : (stateSmoothing hD B).Circle ≃
        (stateSmoothing hD' (insert M.crossingB (B.image M.old))).Circle)
      (P : (stateSmoothing hD B).Circle),
      (∀ p, ea (closedCircleOf hD B p) = closedCircleOf hD' _ (R.point (N.identify p))) ∧
      (∀ p, eb (closedCircleOf hD B p) = closedCircleOf hD' _ (M.identify p)) ∧
      BigonPair (closedCircleOf hD' _ ∘ R.point) (closedCircleOf hD' _ ∘ R.point) ea eb
        (M.IsInnerPoint ∘ R.point) N.IsInnerPoint (closedCircleOf hD B (.inr k)) P := by
  have mc := fun S p q => closedCircleOf_eq_iff_markedCircle (D := D') (B := S) hD' p q
  have hMs : M.liftState B = insert M.crossingB (B.image M.old) := Finset.union_singleton ..
  have hNs : N.liftState B = insert N.crossingB (B.image N.old) := Finset.union_singleton ..
  have ha : M.crossingA ∉ insert M.crossingB (B.image M.old) := by
    simp [M.crossingA_ne_crossingB, M.old_ne_crossingA]
  have hN₁ : N.crossingA ∉ insert N.crossingB (B.image N.old) := by
    simp [N.crossingA_ne_crossingB, N.old_ne_crossingA]
  have hsa : ∀ q, ∃ p, markedCircle q (insert M.crossingA (B.image M.old)) =
      markedCircle (R.point (N.identify p)) (insert M.crossingA (B.image M.old)) := fun q => by
    obtain ⟨q, rfl⟩ := point_surjective (R := R) q
    obtain ⟨p, hp⟩ := N.exists_identify q
    exact ⟨p, H.image_straight B ▸
      (markedCircle_point_iff hD' hD'' _ _ _).2 (hp _ hN₁ (Finset.mem_insert_self _ _))⟩
  obtain ⟨ea, hea⟩ := exists_circleEquiv_of_agree hD hD' (B := B) (φ := R.point ∘ N.identify)
    (B' := insert M.crossingA (B.image M.old))
    (fun p q => by
      rw [← H.image_straight, ← hNs]
      exact (markedCircle_point_iff hD' hD'' _ _ _).trans (N.circlesAgree_identify B p q)) hsa
  obtain ⟨eb, heb⟩ := exists_circleEquiv_of_agree hD hD' (B := B) (φ := M.identify)
    (B' := insert M.crossingB (B.image M.old)) (hMs ▸ M.circlesAgree_identify B)
    fun q => (M.exists_identify q).imp fun p hp => hp _ ha (Finset.mem_insert_self _ _)
  have off : ∀ p, ¬ M.IsInnerPoint (R.point p) → ¬ N.IsInnerPoint p → ∃ x,
      closedCircleOf hD' _ (R.point p) = ea x ∧ closedCircleOf hD' _ (R.point p) = eb x := by
    intro p hp' hp
    obtain ⟨x, hx⟩ := M.exists_identify (R.point p)
    have hb := hx _ ha (Finset.mem_insert_self M.crossingB (B.image M.old))
    refine ⟨closedCircleOf hD B x, ?_, ((mc _ _ _).2 hb).trans (heb x).symm⟩
    refine ((mc _ _ _).2 ?_).trans (hea x).symm
    rcases x with z | j
    · have hz : R.point (N.identify (.inl z)) = M.identify (.inl z) :=
        congrArg Sum.inl (Prod.ext (H.crossing_old z.1) rfl)
      refine (H.outer_iff hD' hD'' B hp hp' ?_ ?_).2 (hz ▸ hb)
      · rintro ⟨y, e, hy⟩
        exact N.not_isInner_old z.1 z.2 (Sum.inl_injective e ▸ hy)
      · rintro ⟨y, e, hy⟩
        exact M.not_isInner_old z.1 z.2 (Sum.inl_injective (hz.symm.trans e) ▸ hy)
    · by_cases hj : j = k
      · exact absurd ((H.small_self hD' hD'' B p).1 (hj ▸ hb)) hp
      obtain ⟨p₁, h₁, h₁', e, e'⟩ := H.circle_ne j hj
      refine ((H.outer_iff hD' hD'' B hp hp' h₁ h₁').2
        (hb.trans (M.markedCircle_freeCircle e ha (Finset.mem_insert_self _ _)).symm)).trans ?_
      rw [← H.image_straight]
      exact (markedCircle_point_iff hD' hD'' _ _ _).2
        (N.markedCircle_freeCircle e' hN₁ (Finset.mem_insert_self _ _))
  obtain ⟨u, hu, hu'⟩ := H.exists_outer
  obtain ⟨P, hPa, hPb⟩ := off _ hu hu'
  have hside := H.side_outer hD' hD'' hu hu' B
  refine ⟨ea, eb, P, hea, heb, fun p => ?_, fun p => ?_, fun p hp hp' => ?_, fun p hp hp' => ?_,
    off, ⟨_, hu, hu', hPa⟩, ?_, ?_, ?_, ?_⟩
  · rw [hea]
    exact (mc _ _ _).trans (H.small_other hD' hD'' B p)
  · rw [heb]
    exact (mc _ _ _).trans (H.small_self hD' hD'' B p)
  · exact ((mc _ _ _).2 ((hside p).1 hp hp')).trans hPa
  · exact ((mc _ _ _).2 ((hside p).2 hp hp')).trans hPb
  · exact H.exists_inner
  · obtain ⟨p, hp, -⟩ := H.circle_self
    by_cases hp' : M.IsInnerPoint (R.point p)
    · have hN : ∀ y, N.IsInnerPoint (.inl y) ↔ N.IsInner y := fun y =>
        ⟨fun ⟨z, e, hz⟩ => Sum.inl_injective e ▸ hz, fun h => ⟨_, rfl, h⟩⟩
      rcases H.slots with ⟨-, e⟩ | ⟨-, e⟩
      · refine ⟨.inl (N.crossingB, N.t + 1), ⟨_, rfl, Or.inr (Or.inr (Or.inr rfl))⟩, ?_⟩
        rintro ⟨y, ey, hy⟩
        cases Sum.inl_injective ey
        change M.IsInner (R.crossing N.crossingB, N.t + 1) at hy
        rw [H.crossing_b, isInner_crossingA_iff, e] at hy
        revert hy; generalize M.s = s; revert s; decide
      · refine ⟨.inl (N.crossingB, N.t), ⟨_, rfl, Or.inr (Or.inr (Or.inl rfl))⟩, ?_⟩
        rintro ⟨y, ey, hy⟩
        cases Sum.inl_injective ey
        change M.IsInner (R.crossing N.crossingB, N.t) at hy
        rw [H.crossing_b, isInner_crossingA_iff, e] at hy
        revert hy; generalize M.s = s; revert s; decide
    · exact ⟨p, hp, hp'⟩
  · exact (closedCircleOf_surjective hD').comp point_surjective
  · exact (closedCircleOf_surjective hD').comp point_surjective

omit H in
/-- Relabelled circles. -/
theorem exists_circle_point (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
    (hD'' : (VirtualTangleDiagram.ofLinkDiagram D'').IsPlanar)
    {S : Finset (Fin D''.numCrossings)} {T : Finset (Fin D'.numCrossings)}
    (h : S.image R.crossing = T) :
    ∃ e : (stateSmoothing hD'' S).Circle ≃ (stateSmoothing hD' T).Circle,
      ∀ p, e (closedCircleOf hD'' S p) = closedCircleOf hD' T (R.point p) := by
  subst h
  exact ⟨relabelCircle hD'' hD' R S, relabelCircle_closedCircleOf hD'' hD' R S⟩

include hD hD' hD'' in
/-- **The core**: through the two mixed states the inclusion at the one bigon and the retraction
at the other make the flip of the circle of the two bigons. -/
theorem comp_entries_eq_flip (B : Finset (Fin D.numCrossings)) :
    pointSurface ℤ hD hD'' B (insert N.crossingA (B.image N.old)) (fun p q =>
          markedCircle (N.identify p) (insert N.crossingB (B.image N.old)) =
              markedCircle q (insert N.crossingB (B.image N.old)) ∧
            markedCircle q (insert N.crossingA (B.image N.old)) ≠
              markedCircle (.inl (N.crossingA, N.s)) (insert N.crossingA (B.image N.old))) ≫
        pointSurface ℤ hD'' hD' _ (insert M.crossingB (B.image M.old)) (fun p q => q = R.point p) ≫
        pointSurface ℤ hD' hD _ B (fun q p => q = M.identify p) -
      pointSurface ℤ hD hD'' B (insert N.crossingB (B.image N.old)) (fun p q => q = N.identify p) ≫
        pointSurface ℤ hD'' hD' _ (insert M.crossingA (B.image M.old)) (fun p q => q = R.point p) ≫
        pointSurface ℤ hD' hD _ B (fun q p =>
          markedCircle (M.identify p) (insert M.crossingB (B.image M.old)) =
              markedCircle q (insert M.crossingB (B.image M.old)) ∧
            markedCircle q (insert M.crossingA (B.image M.old)) ≠
              markedCircle (.inl (M.crossingA, M.s)) (insert M.crossingA (B.image M.old))) =
      flipCircles (stateSmoothing hD B) {closedCircleOf hD B (.inr k)} := by
  classical
  obtain ⟨ea, eb, P, hea, heb, h⟩ := H.bigonPair hD hD' hD'' B
  obtain ⟨ra, hra⟩ := exists_circle_point hD' hD'' (H.image_straight B)
  obtain ⟨rb, hrb⟩ := exists_circle_point hD' hD'' (H.image_small B)
  have hN : ∀ p, (ea.trans ra.symm) (closedCircleOf hD B p) =
      closedCircleOf hD'' _ (N.identify p) := fun p =>
    ra.symm_apply_eq.2 ((hea p).trans (hra _).symm)
  have h' := h.comap id Function.surjective_id
    (closedCircleOf hD'' (insert N.crossingB (B.image N.old)))
    (closedCircleOf hD'' (insert N.crossingA (B.image N.old))) ra.symm rb.symm
    (fun q => (ra.symm_apply_eq.2 (hra q).symm).symm)
    fun q => (rb.symm_apply_eq.2 (hrb q).symm).symm
  have hne := h.ne
  have haM := Finset.mem_insert_self M.crossingA (B.image M.old)
  have hbM : M.crossingB ∉ insert M.crossingA (B.image M.old) := by
    simp [M.crossingA_ne_crossingB.symm, M.old_ne_crossingB]
  have haN := Finset.mem_insert_self N.crossingA (B.image N.old)
  have hbN : N.crossingB ∉ insert N.crossingA (B.image N.old) := by
    simp [N.crossingA_ne_crossingB.symm, N.old_ne_crossingB]
  rw [pointSurface_eq_capCylinders hD hD' eb heb,
    pointSurface_eq_cupCylinders hD'' hD' ra hra, pointSurface_eq_cupCylinders hD'' hD' rb hrb,
    pointSurface_eq_cupCylinders hD hD'' (ea.trans ra.symm) hN]
  have hcap : labelledSurface (Sum.elim rb id) (fun _ => 0) ≫
      labelledSurface (Sum.elim id eb) (fun _ => 0) =
        labelledSurface (Sum.elim id (eb.trans rb.symm)) fun _ => 0 := by
    rw [cupCylinders_comp _ _ _ fun y => ⟨.inl (rb.symm y), by simp⟩]
    refine labelledSurface_congr (fun u v => ?_) fun _ => rfl
    rcases u with u | u <;> rcases v with v | v <;>
      simp [Equiv.eq_symm_apply, Equiv.symm_apply_eq]
  have hcup : labelledSurface (Sum.elim (ea.trans ra.symm) id) (fun _ => 0) ≫
      labelledSurface (Sum.elim ra id) (fun _ => 0) =
        labelledSurface (Sum.elim ea id) fun _ => 0 := by
    rw [cupCylinders_comp _ _ _ fun y => ⟨.inr (ra y), rfl⟩]
    refine labelledSurface_congr (fun u v => ?_) fun _ => rfl
    rcases u with u | u <;> rcases v with v | v <;> simp
  rw [hcap, ← Category.assoc (labelledSurface (Sum.elim (ea.trans ra.symm) id) _), hcup]
  have hsaddle : pointSurface ℤ hD hD'' B (insert N.crossingA (B.image N.old)) (fun p q =>
        markedCircle (N.identify p) (insert N.crossingB (B.image N.old)) =
            markedCircle q (insert N.crossingB (B.image N.old)) ∧
          markedCircle q (insert N.crossingA (B.image N.old)) ≠
            markedCircle (.inl (N.crossingA, N.s)) (insert N.crossingA (B.image N.old))) =
      labelledSurface (saddleLabel (eb.trans rb.symm) (closedCircleOf hD B (.inr k)) P)
        fun _ => 0 := by
    refine pointSurface_eq_labelledSurface hD hD'' _ ∅ _ _ (fun p q r => ?_) ?_ fun _ => rfl
    · exact h'.saddleLabel_link (((closedCircleOf_eq_iff_markedCircle hD'' _ _).2 r.1).symm.trans
        (hN p).symm) fun i => r.2 ((N.markedCircle_small haN hbN).2 i)
    · intro u v e
      refine Relation.EqvGen.mono (fun a b r => ?_) _ _ ((h'.saddleLabel_eq_iff u v).1 e)
      obtain ⟨q, hq, rfl, rfl⟩ := r
      obtain ⟨p, hp⟩ := closedCircleOf_surjective hD
        ((ea.trans ra.symm).symm (closedCircleOf hD'' (insert N.crossingB (B.image N.old)) q))
      exact ⟨p, q, ⟨(closedCircleOf_eq_iff_markedCircle hD'' _ _).1 ((hN p).symm.trans
        ((congrArg _ hp).trans (Equiv.apply_symm_apply _ _))),
        fun i => hq ((N.markedCircle_small haN hbN).1 i)⟩, congrArg Sum.inl hp.symm, rfl⟩
  have hsaddle' : pointSurface ℤ hD' hD (insert M.crossingA (B.image M.old)) B (fun q p =>
        markedCircle (M.identify p) (insert M.crossingB (B.image M.old)) =
            markedCircle q (insert M.crossingB (B.image M.old)) ∧
          markedCircle q (insert M.crossingA (B.image M.old)) ≠
            markedCircle (.inl (M.crossingA, M.s)) (insert M.crossingA (B.image M.old))) =
      labelledSurface (saddleLabel ea (closedCircleOf hD B (.inr k)) P ∘ Sum.swap) fun _ => 0 := by
    refine pointSurface_eq_labelledSurface hD' hD _ ∅ _ _ (fun q p r => ?_) ?_ fun _ => rfl
    · obtain ⟨q, rfl⟩ := point_surjective (R := R) q
      exact (h.symm.saddleLabel_link
        (((closedCircleOf_eq_iff_markedCircle hD' _ _).2 r.1).symm.trans
        (heb p).symm) fun i => r.2 ((M.markedCircle_small haM hbM).2 i)).symm
    · intro u v e
      have key : ∀ a b, Relation.EqvGen (fun a b => ∃ q, ¬ M.IsInnerPoint (R.point q) ∧
          a = Sum.inl (eb.symm (closedCircleOf hD' _ (R.point q))) ∧
          b = Sum.inr (closedCircleOf hD' (insert M.crossingA (B.image M.old)) (R.point q))) a b →
          Relation.EqvGen (fun a b => ∃ q p,
            (markedCircle (M.identify p) (insert M.crossingB (B.image M.old)) =
                markedCircle q (insert M.crossingB (B.image M.old)) ∧
              markedCircle q (insert M.crossingA (B.image M.old)) ≠
                markedCircle (.inl (M.crossingA, M.s)) (insert M.crossingA (B.image M.old))) ∧
            a = Sum.inl (closedCircleOf hD' _ q) ∧ b = Sum.inr (closedCircleOf hD B p))
          a.swap b.swap := by
        intro a b r
        induction r with
        | rel a b r =>
          obtain ⟨q, hq, rfl, rfl⟩ := r
          obtain ⟨p, hp⟩ := closedCircleOf_surjective hD
            (eb.symm (closedCircleOf hD' (insert M.crossingB (B.image M.old)) (R.point q)))
          exact .symm _ _ (.rel _ _ ⟨R.point q, p, ⟨(closedCircleOf_eq_iff_markedCircle hD' _ _).1
            ((heb p).symm.trans ((congrArg _ hp).trans (eb.apply_symm_apply _))),
            fun i => hq ((M.markedCircle_small haM hbM).1 i)⟩, rfl, congrArg Sum.inr hp.symm⟩)
        | refl => exact .refl _
        | symm _ _ _ ih => exact .symm _ _ ih
        | trans _ _ _ _ _ i j => exact .trans _ _ _ i j
      have := key _ _ ((h.symm.saddleLabel_eq_iff u.swap v.swap).1 e)
      rwa [Sum.swap_swap, Sum.swap_swap] at this
  rw [hsaddle, hsaddle',
    comp_capCylinders _ _ _ fun y => ⟨.inr ((eb.trans rb.symm).symm y), by simp⟩,
    cupCylinders_comp _ _ _ fun y => ⟨.inl (ea.symm y), by simp⟩,
    labelledSurface_saddleLabel _ hne, labelledSurface_saddleLabel_swap _ hne]
  exact flipCircles_eq_update_sub_update _ hne

include H in
theorem inversionsOn_eq_zero {B : Finset (Fin D.numCrossings)} {c : Fin D''.numCrossings}
    (hc : c = N.crossingA ∨ c = N.crossingB) :
    inversionsOn R.crossing (insert c (B.image N.old)) = 0 := by
  refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg fun ⟨hlt, hgt⟩ => ?_
  have hN : ∀ i, (N.old i).val = i.val := fun _ => rfl
  have hM : ∀ i, (M.old i).val = i.val := fun _ => rfl
  have hcv : D.numCrossings ≤ c.val := by
    rcases hc with rfl | rfl
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_right _ _
  have hRc : D.numCrossings ≤ (R.crossing c).val := by
    rcases hc with rfl | rfl
    · rw [H.crossing_a]; exact Nat.le_add_right _ _
    · rw [H.crossing_b]; exact Nat.le_add_right _ _
  rw [Fin.lt_def] at hlt hgt
  simp only [Finset.mem_insert, Finset.mem_image] at hx hy
  rcases hx with rfl | ⟨i, -, rfl⟩ <;> rcases hy with rfl | ⟨j, -, rfl⟩
  · omega
  · rw [hN] at hlt; omega
  · rw [H.crossing_old, hM] at hgt; omega
  · rw [H.crossing_old, H.crossing_old, hM, hM] at hgt
    rw [hN, hN] at hlt; omega

/-- The inclusion at the one bigon and the retraction at the other are the twist of the free
circle. -/
theorem toKobUpToSign_map_comp
    {φ' : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D'').bracket ℤ hD''}
    {ρ : (VirtualTangleDiagram.ofLinkDiagram D'').bracket ℤ hD'' ⟶
      (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD'}
    {ψ : (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD' ⟶
      (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD}
    (hφ' : (ReidemeisterMove.two N).IsFormalMoveMap ℤ hD hD'' φ')
    (hρ : (MovieStep.relabel R).IsFormalStepMap ℤ hD'' hD' ρ)
    (hψ : (ReidemeisterMove.two M).IsFormalInverseMoveMap ℤ hD hD' ψ) :
    φ' ≫ ρ ≫ ψ = twistHom hD _ (isPieceLabelling_circleLabel k) := by
  classical
  refine eq_of_chainEntry_eq fun r B B₁ => ?_
  obtain ⟨T, ⟨hdeg, -⟩, -, -, hT⟩ := N.exists_retraction ℤ hD hD''
  rw [chainEntry_twistHom, chainEntry_comp]
  let G : ∀ S : Finset (Fin D''.numCrossings), StateHom ℤ hD hD (layerState B) (layerState B₁) :=
    fun S => N.formalEntry ℤ hD hD'' (layerState B) S ≫
      MovieStep.relabelEntry ℤ hD'' hD' R S (S.image R.crossing) ≫
        M.retractEntry ℤ hD hD' (S.image R.crossing) (layerState B₁)
  have hterm : ∀ A : (VirtualTangleDiagram.ofLinkDiagram D'').Layer r,
      chainEntry ℤ hD hD'' φ' r B A ≫ chainEntry ℤ hD'' hD (ρ ≫ ψ) r A B₁ = G (layerState A) := by
    intro A
    let C : (VirtualTangleDiagram.ofLinkDiagram D').Layer r :=
      ⟨(layerState A).image R.crossing, by
        refine Eq.trans ?_ A.2
        show (((layerState A).image R.crossing).card : ℤ) - D'.numNegative =
          (layerState A).card - D''.numNegative
        rw [Finset.card_image_of_injective _ R.crossing.injective,
          numNegative_eq_of_relabelling R]⟩
    rw [hφ' r B A, chainEntry_comp, Finset.sum_eq_single C (fun C' _ hC' => ?_)
      fun h => absurd (Finset.mem_univ _) h, hρ r A C, hψ r C B₁]
    · rw [hρ r A C', MovieStep.relabelEntry, if_neg fun e => hC' (Subtype.ext e), Limits.zero_comp]
  rw [Finset.sum_congr rfl fun A _ => hterm A]
  have hzero : ∀ S, S ≠ insert N.crossingB ((layerState B).image N.old) →
      S ≠ insert N.crossingA ((layerState B).image N.old) → G S = 0 := fun S h₁ h₂ => by
    simp only [G, formalEntry, if_neg h₁, if_neg h₂, Limits.zero_comp]
  have hlayer : ∑ A : (VirtualTangleDiagram.ofLinkDiagram D'').Layer r, G (layerState A) =
      ∑ S, G S := by
    refine (Finset.sum_bij_ne_zero (fun A _ _ => layerState A) (fun _ _ _ => Finset.mem_univ _)
      (fun _ _ _ _ _ _ e => Subtype.ext e) (fun S _ hS => ?_) fun _ _ _ => rfl)
    by_cases hd : (VirtualTangleDiagram.ofLinkDiagram D'').stateDegree S = r
    · exact ⟨⟨S, hd⟩, Finset.mem_univ _, hS, rfl⟩
    refine absurd ?_ hS
    have h0 := (hT (layerState B) S).symm.trans (hdeg _ _ fun e =>
      hd ((e.trans (add_zero _)).trans B.2))
    simp only [G, h0, Limits.zero_comp]
  have hne : insert N.crossingB ((layerState B).image N.old) ≠
      insert N.crossingA ((layerState B).image N.old) := fun e => by
    have := e ▸ Finset.mem_insert_self N.crossingB ((layerState B).image N.old)
    simp [N.crossingA_ne_crossingB.symm, N.old_ne_crossingB] at this
  rw [hlayer, ← Finset.sum_subset (Finset.subset_univ {insert N.crossingB
      ((layerState B).image N.old), insert N.crossingA ((layerState B).image N.old)})
      (fun S _ hS => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
        exact hzero S hS.1 hS.2), Finset.sum_pair hne]
  have key : ∀ S T, S.image R.crossing = T → G S = N.formalEntry ℤ hD hD'' (layerState B) S ≫
      MovieStep.relabelEntry ℤ hD'' hD' R S T ≫ M.retractEntry ℤ hD hD' T (layerState B₁) := by
    rintro S T rfl
    rfl
  rw [key _ _ (H.image_straight _), key _ _ (H.image_small _)]
  simp only [formalEntry, MovieStep.relabelEntry, H.image_straight, H.image_small, if_pos,
    if_neg hne.symm, H.inversionsOn_eq_zero (Or.inl rfl), H.inversionsOn_eq_zero (Or.inr rfl),
    pow_zero, one_smul]
  by_cases hB : layerState B = layerState B₁
  · obtain rfl : B = B₁ := Subtype.ext hB
    have hAB : insert M.crossingA ((layerState B).image M.old) ≠
        insert M.crossingB ((layerState B).image M.old) := fun e => by
      have := e ▸ Finset.mem_insert_self M.crossingA ((layerState B).image M.old)
      simp [M.crossingA_ne_crossingB, M.old_ne_crossingA] at this
    rw [twistMatrix, dif_pos rfl, twistEntry_circleLabel]
    simp only [retractEntry, if_pos, if_neg hAB, Preadditive.comp_neg]
    rw [← sub_eq_neg_add]
    exact H.comp_entries_eq_flip hD hD' hD'' (layerState B)
  · have hold : ∀ c, (c = M.crossingA ∨ c = M.crossingB) →
        M.retractEntry ℤ hD hD' (insert c ((layerState B).image M.old)) (layerState B₁) = 0 := by
      intro c hc
      have : ∀ d, (d = M.crossingA ∨ d = M.crossingB) →
          insert c ((layerState B).image M.old) ≠ insert d ((layerState B₁).image M.old) := by
        intro d hd e
        refine hB (Finset.ext fun x => ?_)
        have := congrArg (fun T => M.old x ∈ T) e
        have hx : M.old x ≠ c ∧ M.old x ≠ d := by
          constructor
          · rcases hc with rfl | rfl <;> [exact M.old_ne_crossingA x; exact M.old_ne_crossingB x]
          · rcases hd with rfl | rfl <;> [exact M.old_ne_crossingA x; exact M.old_ne_crossingB x]
        simpa [hx.1, hx.2, M.old_injective.eq_iff] using this
      simp only [retractEntry, if_neg (this _ (.inr rfl)), if_neg (this _ (.inl rfl))]
    rw [hold _ (.inl rfl), hold _ (.inr rfl), Limits.comp_zero, Limits.comp_zero, Limits.comp_zero,
      Limits.comp_zero, add_zero, twistMatrix, dif_neg hB]

include hD' hD'' in
/-- Colourings compatible with the one move differ from colourings compatible with the other by
labellings that correspond across the move, up to the circle of the two bigons. -/
theorem compat {c e : MarkedPoint D.toUnorientedDiagram → Bool}
    {c' e' : MarkedPoint D'.toUnorientedDiagram → Bool} (he' : D'.IsLeftColouring e')
    (hcc : (ReidemeisterMove.two M).Compat c c')
    (hee : (ReidemeisterMove.two N).Compat e fun p => e' (R.point p)) :
    (ReidemeisterMove.two M).Compat (fun p => (c p ^^ e p) ^^ circleLabel k p)
      fun q => c' q ^^ e' q := by
  refine ⟨fun x => ?_, fun j q' hq hn => ?_⟩
  · have h : R.point (.inl (N.old x.1, x.2)) = .inl (M.old x.1, x.2) :=
      congrArg Sum.inl (Prod.ext (H.crossing_old x.1) rfl)
    have h' : e' (R.point (.inl (N.old x.1, x.2))) = e (.inl x) := hee.1 x
    rw [h] at h'
    simp [hcc.1 x, h', circleLabel_inl]
  obtain ⟨q, rfl⟩ := point_surjective (R := R) q'
  have hMi : ¬ M.IsInnerPoint (R.point q) := (M.not_isInnerPoint_iff _).2 hn
  have avoid := fun p => (N.not_isInnerPoint_iff p).1
  have sB : insert M.crossingB ((∅ : Finset (Fin D.numCrossings)).image M.old) = {M.crossingB} := by
    simp
  have sA : insert N.crossingB ((∅ : Finset (Fin D.numCrossings)).image N.old) = {N.crossingB} := by
    simp
  have hcq := hcc.2 j _ hq hn
  have small := H.small_self hD' hD'' ∅ q
  rw [sB] at small
  by_cases hj : j = k
  · subst hj
    obtain ⟨x, rfl, hx, hx'⟩ := H.exists_opposite (small.1 hq) hMi
    have h := (H.small_other hD' hD'' ∅ _).2 hx
    rw [← H.image_straight, markedCircle_point_iff hD' hD'', sA] at h
    have he : e' (R.point (.inl (D''.opposite x))) = e (.inr j) := hee.2 j _ h (avoid _ hx')
    have ho : e' (R.point (.inl (D''.opposite x))) = !e' (R.point (.inl x)) :=
      he'.opposite (R.crossing x.1, x.2)
    rw [ho] at he
    simp [hcq, circleLabel, ← he]
  · have hNi : ¬ N.IsInnerPoint q := fun hi =>
      hj (M.freeCircle_injective (hq.symm.trans (small.2 hi)))
    obtain ⟨p, hp, hp', e₁, e₂⟩ := H.circle_ne j hj
    have h := (H.outer_iff hD' hD'' ∅ hNi hMi hp hp').2 (sB ▸ hq.trans e₁.symm)
    rw [← H.image_straight, markedCircle_point_iff hD' hD'', sA] at h
    have he : e' (R.point q) = e (.inr j) := hee.2 j q (h.trans e₂) (avoid q hNi)
    simp [hcq, he, circleLabel, hj]

include hD' hD'' in
/-- Colourings compatible with the one move are compatible with the other after the circle of the
two bigons has changed its colour. -/
theorem compat_other {c : MarkedPoint D.toUnorientedDiagram → Bool}
    {c' : MarkedPoint D'.toUnorientedDiagram → Bool} (hc' : D'.IsLeftColouring c')
    (hcc : (ReidemeisterMove.two M).Compat c c') :
    (ReidemeisterMove.two N).Compat (fun p => c p ^^ circleLabel k p) fun p => c' (R.point p) := by
  refine ⟨fun x => ?_, fun j q hq hn => ?_⟩
  · have h : R.point (.inl (N.old x.1, x.2)) = .inl (M.old x.1, x.2) :=
      congrArg Sum.inl (Prod.ext (H.crossing_old x.1) rfl)
    simp [h, hcc.1 x, circleLabel_inl]
  have hNi : ¬ N.IsInnerPoint q := (N.not_isInnerPoint_iff _).2 hn
  have sB : insert M.crossingB ((∅ : Finset (Fin D.numCrossings)).image M.old) = {M.crossingB} := by
    simp
  have sA : insert N.crossingB ((∅ : Finset (Fin D.numCrossings)).image N.old) = {N.crossingB} := by
    simp
  have other := H.small_other hD' hD'' ∅ q
  rw [← H.image_straight, markedCircle_point_iff hD' hD'', sA] at other
  by_cases hj : j = k
  · subst hj
    obtain ⟨x, rfl, hx, hx'⟩ := H.exists_opposite_inner (other.1 hq) hNi
    have h := (H.small_self hD' hD'' ∅ _).2 hx
    rw [sB] at h
    have he : c' (R.point (.inl (D''.opposite x))) = c (.inr j) :=
      hcc.2 j _ h ((M.not_isInnerPoint_iff _).1 hx')
    have ho : c' (R.point (.inl (D''.opposite x))) = !c' (R.point (.inl x)) :=
      hc'.opposite (R.crossing x.1, x.2)
    rw [ho] at he
    simp [circleLabel, ← he]
  · have hMi : ¬ M.IsInnerPoint (R.point q) := fun hi =>
      hj (N.freeCircle_injective (hq.symm.trans (other.2 hi)))
    obtain ⟨p, hp, hp', e₁, e₂⟩ := H.circle_ne j hj
    have h : markedCircle (R.point q) (insert M.crossingB ((∅ : Finset _).image M.old)) =
        markedCircle (R.point p) (insert M.crossingB ((∅ : Finset _).image M.old)) := by
      refine (H.outer_iff hD' hD'' ∅ hNi hMi hp hp').1 ?_
      rw [← H.image_straight, markedCircle_point_iff hD' hD'', sA]
      exact hq.trans e₂.symm
    rw [sB] at h
    simp [hcc.2 j _ (h.trans e₁) ((M.not_isInnerPoint_iff _).1 hMi), circleLabel, hj]

include H in
/-- **The adjacent bigon**: the two maps differ by the twists by where colourings differ that agree
away from the one and the other bigon. -/
theorem toKobUpToSign_map
    {c e : MarkedPoint D.toUnorientedDiagram → Bool}
    {c' e' : MarkedPoint D'.toUnorientedDiagram → Bool}
    (hc : D.IsLeftColouring c) (he : D.IsLeftColouring e) (hc' : D'.IsLeftColouring c')
    (he' : D'.IsLeftColouring e') (hcc : (ReidemeisterMove.two M).Compat c c')
    (hee : (ReidemeisterMove.two N).Compat e fun p => e' (R.point p))
    {φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD'}
    {φ' : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D'').bracket ℤ hD''}
    {ρ : (VirtualTangleDiagram.ofLinkDiagram D'').bracket ℤ hD'' ⟶
      (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD'}
    (hφ : (ReidemeisterMove.two M).IsFormalMoveMap ℤ hD hD' φ)
    (hφ' : (ReidemeisterMove.two N).IsFormalMoveMap ℤ hD hD'' φ')
    (hρ : (MovieStep.relabel R).IsFormalStepMap ℤ hD'' hD' ρ) :
    colourTwist hD hc he ≫ (toKobUpToSign ℤ).map φ =
      ((toKobUpToSign ℤ).map φ' ≫ (toKobUpToSign ℤ).map ρ) ≫ colourTwist hD' hc' he' := by
  obtain ⟨-, ψ, hψ, -⟩ := M.exists_isFormalMoveMap ℤ hD hD'
  have h₀ := isPieceLabelling_circleLabel (D := D) k
  have hδ := hc.isPieceLabelling he
  have hδ' := hc'.isPieceLabelling he'
  have hδ₁ : D.IsPieceLabelling fun p => (c p ^^ e p) ^^ circleLabel k p :=
    ⟨fun x => congrArg₂ _ (hδ.edge x) (h₀.edge x), fun x => congrArg₂ _ (hδ.turn x) (h₀.turn x)⟩
  have nat := MovieStep.IsFormalStepMap.toKobUpToSign_map_comp_twistHom hδ₁ hδ'
    (show (MovieStep.move (.two M)).IsFormalStepMap ℤ hD hD' φ from hφ)
    (H.compat hD' hD'' he' hcc hee)
  obtain ⟨h⟩ := hφ.nonempty_homotopy_inverse_comp_two hψ
  have hinv : (toKobUpToSign ℤ).map φ' ≫ (toKobUpToSign ℤ).map ρ =
      (toKobUpToSign ℤ).map (twistHom hD _ h₀) ≫ (toKobUpToSign ℤ).map φ := by
    rw [← H.toKobUpToSign_map_comp hD hD' hD'' hφ' hρ hψ, Functor.map_comp, Functor.map_comp,
      Category.assoc, Category.assoc, ← Functor.map_comp _ ψ φ, toKobUpToSign_map_eq (.inl ⟨h⟩),
      CategoryTheory.Functor.map_id, Category.comp_id]
  have hsq : twistHom hD _ h₀ ≫ twistHom hD _ hδ₁ = twistHom hD _ hδ := by
    have h' : D.IsPieceLabelling fun p => circleLabel k p ^^ ((c p ^^ e p) ^^ circleLabel k p) :=
      ⟨fun x => congrArg₂ _ (h₀.edge x) (hδ₁.edge x), fun x => congrArg₂ _ (h₀.turn x) (hδ₁.turn x)⟩
    rw [twistHom_comp hD h₀ hδ₁ h']
    congr 1
    funext p
    cases c p <;> cases e p <;> cases circleLabel k p <;> rfl
  simp only [Functor.map_comp] at nat
  simp only [colourTwist, hinv, Category.assoc]
  rw [nat, ← Category.assoc, ← (toKobUpToSign ℤ).map_comp (twistHom hD _ h₀) (twistHom hD _ hδ₁),
    hsq]

include H in
/-- **The adjacent bigon, undone**: the maps of the inverse moves differ by the same twists. -/
theorem toKobUpToSign_map_inverse
    {c e : MarkedPoint D.toUnorientedDiagram → Bool}
    {c' e' : MarkedPoint D'.toUnorientedDiagram → Bool}
    (hc : D.IsLeftColouring c) (he : D.IsLeftColouring e) (hc' : D'.IsLeftColouring c')
    (he' : D'.IsLeftColouring e') (hcc : (ReidemeisterMove.two M).Compat c c')
    (hee : (ReidemeisterMove.two N).Compat e fun p => e' (R.point p))
    {ψ : (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD' ⟶
      (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD}
    {ψ' : (VirtualTangleDiagram.ofLinkDiagram D'').bracket ℤ hD'' ⟶
      (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD}
    {ρ : (VirtualTangleDiagram.ofLinkDiagram D'').bracket ℤ hD'' ⟶
      (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD'}
    (hψ : (ReidemeisterMove.two M).IsFormalInverseMoveMap ℤ hD hD' ψ)
    (hψ' : (ReidemeisterMove.two N).IsFormalInverseMoveMap ℤ hD hD'' ψ')
    (hρ : (MovieStep.relabel R).IsFormalStepMap ℤ hD'' hD' ρ) :
    (toKobUpToSign ℤ).map ρ ≫ colourTwist hD' hc' he' ≫ (toKobUpToSign ℤ).map ψ =
      (toKobUpToSign ℤ).map ψ' ≫ colourTwist hD hc he := by
  obtain ⟨φ, hφ, -⟩ := (M.exists_isFormalMoveMap ℤ hD hD').1
  obtain ⟨φ', hφ', -⟩ := (N.exists_isFormalMoveMap ℤ hD hD'').1
  have key := H.toKobUpToSign_map hD hD' hD'' hc he hc' he' hcc hee hφ hφ' hρ
  have h₁ : (toKobUpToSign ℤ).map φ ≫ (toKobUpToSign ℤ).map ψ = 𝟙 _ :=
    ((toKobUpToSign ℤ).map_comp φ ψ).symm.trans
      ((toKobUpToSign_map_eq (.inl (hφ.nonempty_homotopy_comp hψ))).trans
        ((toKobUpToSign ℤ).map_id _))
  have h₂ : (toKobUpToSign ℤ).map ψ' ≫ (toKobUpToSign ℤ).map φ' = 𝟙 _ :=
    ((toKobUpToSign ℤ).map_comp ψ' φ').symm.trans
      ((toKobUpToSign_map_eq (.inl (hφ'.nonempty_homotopy_inverse_comp_two hψ'))).trans
        ((toKobUpToSign ℤ).map_id _))
  calc (toKobUpToSign ℤ).map ρ ≫ colourTwist hD' hc' he' ≫ (toKobUpToSign ℤ).map ψ
      = ((toKobUpToSign ℤ).map ψ' ≫ (toKobUpToSign ℤ).map φ') ≫
          (toKobUpToSign ℤ).map ρ ≫ colourTwist hD' hc' he' ≫ (toKobUpToSign ℤ).map ψ := by
        rw [h₂, Category.id_comp]
    _ = (toKobUpToSign ℤ).map ψ' ≫ colourTwist hD hc he ≫
          ((toKobUpToSign ℤ).map φ ≫ (toKobUpToSign ℤ).map ψ) := by
        have key' := congrArg (· ≫ (toKobUpToSign ℤ).map ψ) key
        simp only [Category.assoc] at key' ⊢
        rw [key']
    _ = _ := by rw [h₁, Category.comp_id]

end IsAdjacent

end Canon.LinkHomology.ReidemeisterTwoData

end
