/-
The other bigon of two crossings.
-/
import Canon.Bridge.Proofs.BarNatan.AdjacentBigons
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.RenumberedDrawing

/-!
# The second move at the other bigon

When a bigon beside that of a second move has the same corners, its corners come in the other
order, so it gives a second move to the diagram with the two crossings renumbered.  The points on
the free circles are those of the first move, except on the circle of the two bigons, where the
opposite slot is taken.

## Main definitions

* `Canon.LinkHomology.ReidemeisterTwoData.swapped`, `swapBack`: the corners in the other order.

## Main results

* `Canon.LinkHomology.ReidemeisterTwoData.exists_isAdjacent`: the move at the other bigon, with
  the same relations.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Canon.LinkHomology.ReidemeisterTwoData

open UnorientedDiagram

variable {D D' : LinkDiagram} (M : ReidemeisterTwoData D D')

/-- The exchange of the two corners. -/
abbrev cornerSwap : Equiv.Perm (Fin D'.numCrossings) := Equiv.swap M.crossingA M.crossingB

/-- The diagram with the two corners in the other order. -/
abbrev swapped : LinkDiagram := D'.renumber M.cornerSwap

/-- The renumbering back. -/
abbrev swapBack : M.swapped.Relabelling D' := D'.renumberRelabellingBack M.cornerSwap

theorem isPlanar_swapped (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar) :
    (VirtualTangleDiagram.ofLinkDiagram M.swapped).IsPlanar := by
  have h : D'.toUnorientedDiagram.IsIso M.swapped.toUnorientedDiagram :=
    ⟨rfl, M.cornerSwap, fun _ => false, fun x => by
      simp only [Bool.false_eq_true, if_false, add_zero]
      exact (LinkDiagram.renumber_edge M.cornerSwap x).symm⟩
  exact (UnorientedVirtualTangleDiagram.isPlanar_toUnorientedDiagram
    (C := (VirtualTangleDiagram.ofLinkDiagram M.swapped).toUnorientedVirtualTangleDiagram)).1
    (h.isPlanar_iff.1 (isPlanar_of_ofLinkDiagram hD'))

theorem cornerSwap_old (c : Fin D.numCrossings) : M.cornerSwap (M.old c) = M.old c :=
  Equiv.swap_apply_of_ne_of_ne (M.old_ne_crossingA c) (M.old_ne_crossingB c)

/-- A beside bigon is a bigon of the renumbered diagram, and erasing it gives the same diagram. -/
theorem exists_data_swapped {u v : Fin 4} (hu : (u : ℕ) % 2 = 0) (hv : (v : ℕ) % 2 = 0)
    (h₁ : D'.edge (M.crossingB, u) = (M.crossingA, v))
    (h₂ : D'.edge (M.crossingB, u + 3) = (M.crossingA, v + 1)) :
    ∃ N : ReidemeisterTwoData D M.swapped, N.s = u ∧ N.t = v := by
  classical
  have hA : M.cornerSwap M.crossingB = M.crossingA := Equiv.swap_apply_right ..
  have hB : M.cornerSwap M.crossingA = M.crossingB := Equiv.swap_apply_left ..
  have key : ∀ (a b : Fin M.swapped.numCrossings)
      (f : Fin D.numCrossings → Fin M.swapped.numCrossings),
      M.cornerSwap M.crossingB = a → M.cornerSwap M.crossingA = b → M.cornerSwap ∘ M.old = f →
      M.swapped.IsBigon a b u v ∧ M.swapped.IsErasure {a, b} D.toUnorientedDiagram f := by
    rintro _ _ _ rfl rfl rfl
    refine ⟨⟨M.cornerSwap.injective.ne M.crossingA_ne_crossingB.symm,
      (LinkDiagram.renumber_edge M.cornerSwap (M.crossingB, u)).trans (by rw [h₁]; rfl),
      (LinkDiagram.renumber_edge M.cornerSwap (M.crossingB, u + 3)).trans (by rw [h₂]; rfl),
      hu.trans hv.symm⟩, ?_⟩
    have := LinkDiagram.isErasure_renumber M.cornerSwap M.isErasure
    have hm : ({M.crossingA, M.crossingB} : Finset _).map M.cornerSwap.toEmbedding =
        {M.cornerSwap M.crossingB, M.cornerSwap M.crossingA} := by
      rw [Finset.map_insert, Finset.map_singleton, Finset.pair_comm]
      rfl
    exact hm ▸ this
  obtain ⟨hb, he⟩ := key (newCrossing M.numCrossings_eq 0) (newCrossing M.numCrossings_eq 1)
    (oldCrossing M.numCrossings_eq) hA hB (funext M.cornerSwap_old)
  let φ := (Finite.equivFinOfCardEq (IsBigon.card_circle_avoiding hb hu he)).symm
  choose p hp using fun k => markedCircle_surjective (D := M.swapped.toUnorientedDiagram) _ (φ k).1
  exact ⟨{
    numCrossings_eq := M.numCrossings_eq
    s := u
    t := v
    s_even := hu
    isBigon := hb
    isErasure := he
    isPositive_eq := fun c => (M.isPositive_eq c).trans
      (congrArg D'.isPositive (M.cornerSwap.symm_apply_eq.2 (M.cornerSwap_old c).symm)).symm
    freeCircle := p
    freeCircle_injective := fun k k' h =>
      φ.injective (Subtype.ext ((hp k).symm.trans (h.trans (hp k'))))
    freeCircle_range := fun C => ⟨fun ⟨k, hk⟩ => hk ▸ (hp k).symm ▸ (φ k).2,
      fun hC => ⟨φ.symm ⟨C, hC⟩, by rw [hp, φ.apply_symm_apply]⟩⟩ }, rfl, rfl⟩

variable (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
  (hM : ∀ k x, M.freeCircle k = .inl x → ¬ M.IsInner x) {u v : Fin 4}
  (hadj : (u = M.t ∧ v = M.s ∧ D'.edge (M.crossingA, M.s + 1) = (M.crossingB, M.t + 3)) ∨
    (u = M.t + 2 ∧ v = M.s + 2 ∧ D'.edge (M.crossingA, M.s + 2) = (M.crossingB, M.t + 2)))

include hD' hM hadj

open Classical in
/-- **The move at the other bigon**: it has the same relations, is adjacent to the first and has
its points on the free circles off its bigon. -/
theorem exists_isAdjacent :
    ∃ (N : ReidemeisterTwoData D M.swapped) (k : Fin D.numFreeCircles),
      M.IsAdjacent N M.swapBack k ∧ N.s = u ∧ N.t = v ∧
      (∀ j x, N.freeCircle j = .inl x → ¬ N.IsInner x) ∧
      (ReidemeisterMove.two N).stepRel.comp (relabelRel M.swapBack) =
        (ReidemeisterMove.two M).stepRel := by
  have hD'' := M.isPlanar_swapped hD'
  have hu : (u : ℕ) % 2 = 0 := by
    rcases hadj with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact M.t_even
    · have := M.t_even; revert this; generalize M.t = t; revert t; decide
  have hv : (v : ℕ) % 2 = 0 := by
    rcases hadj with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
    · exact M.s_even
    · have := M.s_even; revert this; generalize M.s = s; revert s; decide
  have h12 : D'.edge (M.crossingB, u) = (M.crossingA, v) ∧
      D'.edge (M.crossingB, u + 3) = (M.crossingA, v + 1) := by
    rcases hadj with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩
    · exact ⟨M.edge_t, by rw [← e, D'.edge_edge]⟩
    · have h₃ : M.t + 2 + 3 = M.t + 1 := by generalize M.t = t; revert t; decide
      have h₄ : M.s + 2 + 1 = M.s + 3 := by generalize M.s = s; revert s; decide
      exact ⟨by rw [← e, D'.edge_edge], by rw [h₃, h₄]; exact M.edge_t_add_one⟩
  obtain ⟨N₀, hs, ht⟩ := M.exists_data_swapped hu hv h12.1 h12.2
  set R := M.swapBack with hR
  have hold : ∀ c, R.crossing (N₀.old c) = M.old c := fun c =>
    M.cornerSwap.symm_apply_eq.2 (M.cornerSwap_old c).symm
  have side : HaveCommonSide M N₀ R := by
    refine ⟨hold, Equiv.swap_apply_left .., Equiv.swap_apply_right .., ?_⟩
    rw [hs, ht]
    exact hadj.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1⟩
  have sB : insert M.crossingB ((∅ : Finset (Fin D.numCrossings)).image M.old) = {M.crossingB} := by
    simp
  have sN : insert N₀.crossingA ((∅ : Finset (Fin D.numCrossings)).image N₀.old) =
      {N₀.crossingA} := by simp
  have sN' : insert N₀.crossingB ((∅ : Finset (Fin D.numCrossings)).image N₀.old) =
      {N₀.crossingB} := by simp
  have hNa : N₀.crossingA ∈ ({N₀.crossingA} : Finset _) := Finset.mem_singleton_self _
  have hNb : N₀.crossingB ∉ ({N₀.crossingA} : Finset _) := by
    simpa using N₀.crossingA_ne_crossingB.symm
  have relB : ∀ p q,
      markedCircle (R.point p) {M.crossingB} = markedCircle (R.point q) {M.crossingB} ↔
      markedCircle p {N₀.crossingA} = markedCircle q {N₀.crossingA} := fun p q => by
    rw [← sB, ← side.image_small, sN]
    exact HaveCommonSide.markedCircle_point_iff hD' hD'' _ p q
  have old_outer : ∀ c w, ¬ N₀.IsInnerPoint (.inl (N₀.old c, w)) ∧
      ¬ M.IsInnerPoint (R.point (.inl (N₀.old c, w))) := fun c w => by
    refine ⟨fun ⟨y, e, hy⟩ => N₀.not_isInner_old c w (Sum.inl_injective e ▸ hy),
      fun ⟨y, e, hy⟩ => ?_⟩
    cases Sum.inl_injective e
    refine M.not_isInner_old c w ?_
    rw [← hold c]
    exact hy
  -- the free circle that becomes the circle of the second bigon
  obtain ⟨k, hk⟩ : ∃ k, markedCircle (R.point (.inl (N₀.crossingA, N₀.s))) {M.crossingB} =
      markedCircle (M.freeCircle k) {M.crossingB} := by
    obtain ⟨p, hp⟩ := M.exists_identify (R.point (.inl (N₀.crossingA, N₀.s)))
    have e := hp {M.crossingB} (by simp [M.crossingA_ne_crossingB]) (Finset.mem_singleton_self _)
    rcases p with z | k
    · exfalso
      have hz : R.point (.inl (N₀.old z.1, z.2)) = M.identify (.inl z) :=
        congrArg Sum.inl (Prod.ext (hold z.1) rfl)
      rw [← hz, relB] at e
      exact (old_outer z.1 z.2).1 ((N₀.markedCircle_small hNa hNb).1 e.symm)
    · exact ⟨k, e⟩
  obtain ⟨a, ha⟩ : ∃ a : Fin D.numFreeCircles → MarkedPoint M.swapped.toUnorientedDiagram,
      ∀ j, R.point (a j) = M.freeCircle j :=
    ⟨fun j => (HaveCommonSide.point_surjective (R := R) (M.freeCircle j)).choose,
      fun j => (HaveCommonSide.point_surjective (R := R) (M.freeCircle j)).choose_spec⟩
  have haM : ∀ j, ¬ M.IsInnerPoint (R.point (a j)) := fun j ⟨y, e, hy⟩ =>
    hM j y ((ha j).symm.trans e) hy
  have haN : ∀ j, N₀.IsInnerPoint (a j) ↔ j = k := fun j => by
    refine (N₀.markedCircle_small hNa hNb).symm.trans ?_
    rw [← relB, ha, hk]
    exact ⟨fun e => M.freeCircle_injective e, fun e => e ▸ rfl⟩
  obtain ⟨x, hx, hxM, hxN⟩ := side.exists_opposite ((haN k).2 rfl) (haM k)
  let f : Fin D.numFreeCircles → MarkedPoint M.swapped.toUnorientedDiagram := fun j =>
    if j = k then .inl (M.swapped.opposite x) else a j
  have hfk : f k = .inl (M.swapped.opposite x) := if_pos rfl
  have hfj : ∀ j, j ≠ k → f j = a j := fun j hj => if_neg hj
  have hfM : ∀ j, M.IsInnerPoint (R.point (f j)) ↔ j = k := fun j => by
    by_cases hj : j = k
    · subst hj; rw [hfk]; exact iff_of_true hxM rfl
    · rw [hfj j hj]; exact iff_of_false (haM j) hj
  have hfN : ∀ j, ¬ N₀.IsInnerPoint (f j) := fun j => by
    by_cases hj : j = k
    · subst hj; rw [hfk]; exact hxN
    · rw [hfj j hj]; exact fun h => hj ((haN j).1 h)
  -- points outside both bigons share a circle in the one mixed state when they do in the other
  have move : ∀ p q, ¬ N₀.IsInnerPoint p → ¬ M.IsInnerPoint (R.point p) → ¬ N₀.IsInnerPoint q →
      ¬ M.IsInnerPoint (R.point q) → markedCircle p {N₀.crossingB} = markedCircle q {N₀.crossingB} →
      markedCircle (R.point p) {M.crossingB} = markedCircle (R.point q) {M.crossingB} := by
    intro p q hp hp' hq hq' e
    rw [← sN', ← HaveCommonSide.markedCircle_point_iff (R := R) hD' hD'',
      side.image_straight] at e
    rw [← sB]
    exact (side.outer_iff hD' hD'' ∅ hp hp' hq hq').1 e
  -- the circle of the first bigon in its mixed state
  have small : ∀ p q, M.IsInnerPoint (R.point p) →
      markedCircle p {N₀.crossingB} = markedCircle q {N₀.crossingB} →
      M.IsInnerPoint (R.point q) := by
    intro p q hp e
    rw [← sN', ← HaveCommonSide.markedCircle_point_iff (R := R) hD' hD'',
      side.image_straight] at e
    have hA := Finset.mem_insert_self M.crossingA ((∅ : Finset (Fin D.numCrossings)).image M.old)
    have hB : M.crossingB ∉ insert M.crossingA ((∅ : Finset (Fin D.numCrossings)).image M.old) := by
      simp [M.crossingA_ne_crossingB.symm]
    exact (M.markedCircle_small hA hB).1 (e.symm.trans ((M.markedCircle_small hA hB).2 hp))
  have avoid : ∀ j c w, markedCircle (.inl (N₀.old c, w)) {N₀.crossingB} ≠
      markedCircle (f j) {N₀.crossingB} := by
    intro j c w e
    by_cases hj : j = k
    · exact (old_outer c w).2 (small _ _ ((hfM j).2 hj) e.symm)
    · have e' := move _ _ (old_outer c w).1 (old_outer c w).2 (hfN j)
        (fun h => hj ((hfM j).1 h)) e
      rw [show R.point (.inl (N₀.old c, w)) = .inl (M.old c, w) from
        congrArg Sum.inl (Prod.ext (hold c) rfl), hfj j hj, ha] at e'
      exact (M.freeCircle_range _).1 ⟨j, rfl⟩ c w e'
  have inj : Function.Injective fun j => markedCircle (f j) {N₀.crossingB} := by
    intro i j e
    by_cases hi : i = k
    · exact hi.trans ((hfM j).1 (small _ _ ((hfM i).2 hi) e)).symm
    by_cases hj : j = k
    · exact absurd ((hfM i).1 (small _ _ ((hfM j).2 hj) e.symm)) hi
    have e' := move _ _ (hfN i) (fun h => hi ((hfM i).1 h)) (hfN j) (fun h => hj ((hfM j).1 h)) e
    rw [hfj i hi, hfj j hj, ha, ha] at e'
    exact M.freeCircle_injective e'
  let F : Fin D.numFreeCircles →
      {C : M.swapped.Circle {N₀.crossingB} //
        ∀ c w, M.swapped.circleThrough {N₀.crossingB} (N₀.old c, w) ≠ C} :=
    fun j => ⟨markedCircle (f j) {N₀.crossingB}, fun c w => avoid j c w⟩
  have hF : Function.Bijective F := (Nat.bijective_iff_injective_and_card F).2
    ⟨fun i j e => inj (congrArg Subtype.val e), by
      rw [Nat.card_fin]
      exact (IsBigon.card_circle_avoiding N₀.isBigon N₀.s_even N₀.isErasure).symm⟩
  let N : ReidemeisterTwoData D M.swapped :=
    { N₀ with
      freeCircle := f
      freeCircle_injective := inj
      freeCircle_range := fun C => ⟨fun ⟨j, hj⟩ => hj ▸ (F j).2, fun hC => by
        obtain ⟨j, hj⟩ := hF.2 ⟨C, hC⟩
        exact ⟨j, congrArg Subtype.val hj⟩⟩ }
  refine ⟨N, k, ⟨⟨side.crossing_old, side.crossing_a, side.crossing_b, side.slots⟩,
    ⟨.inl (N₀.crossingA, N₀.s), ⟨_, rfl, Or.inl rfl⟩, hk⟩, fun j hj => ?_⟩, hs, ht,
    fun j y e hy => hfN j ⟨y, e, hy⟩, ?_⟩
  · refine ⟨a j, fun h => hj ((haN j).1 h), haM j, congrArg (markedCircle · _) (ha j), ?_⟩
    exact congrArg (markedCircle · _) (hfj j hj).symm
  -- the relations
  have hloc : ∀ z w, D'.componentSetoid (Prod.map R.crossing id z) (Prod.map R.crossing id w) ↔
      M.swapped.componentSetoid z w := by
    intro z w
    have hopp : ∀ y, Prod.map R.crossing id (M.swapped.opposite y) =
        D'.opposite (Prod.map R.crossing id y) := fun _ => rfl
    have hbij : Function.Bijective (Prod.map R.crossing id :
        Fin M.swapped.numCrossings × Fin 4 → Fin D'.numCrossings × Fin 4) :=
      R.crossing.bijective.prodMap Function.bijective_id
    constructor
    · intro h
      obtain ⟨g, hg, hg'⟩ := Function.bijective_iff_has_inverse.1 hbij
      have key : ∀ y y', D'.componentSetoid y y' → M.swapped.componentSetoid (g y) (g y') := by
        intro y y' h
        induction h with
        | rel y y' r =>
          refine .rel _ _ (r.imp (fun e => ?_) fun e => ?_) <;> subst e <;>
            apply hbij.1 <;> rw [hg']
          · rw [R.edge_eq, hg']
          · rw [hopp, hg']
        | refl => exact .refl _
        | symm _ _ _ ih => exact .symm _ _ ih
        | trans _ _ _ _ _ i j => exact .trans _ _ _ i j
      simpa [hg z, hg w] using key _ _ h
    · intro h
      induction h with
      | rel y y' r =>
        refine .rel _ _ (r.imp (fun e => ?_) fun e => ?_) <;> subst e
        · exact (R.edge_eq y).symm
        · exact (hopp y).symm
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ i j => exact .trans _ _ _ i j
  have hone : ∀ j, (∀ l, f j = .inr l ↔ M.freeCircle j = .inr (R.circle l)) ∧
      ∀ z, f j = .inl z → ∃ z', M.freeCircle j = .inl z' ∧
        D'.componentSetoid (Prod.map R.crossing id z) z' := by
    intro j
    by_cases hj : j = k
    · subst hj
      have hMk : M.freeCircle j = .inl (Prod.map R.crossing id x) := by rw [← ha j, hx]; rfl
      refine ⟨fun l => by rw [hfk, hMk]; simp, fun z e => ⟨_, hMk, ?_⟩⟩
      obtain rfl := Sum.inl_injective (hfk.symm.trans e)
      exact .symm _ _ (.rel _ _ (Or.inr rfl))
    · rw [hfj j hj, ← ha j]
      rcases a j with z | i
      · exact ⟨fun l => iff_of_false nofun nofun, fun z' e =>
          ⟨_, rfl, Sum.inl_injective e ▸ .refl _⟩⟩
      · refine ⟨fun l => ⟨fun e => congrArg R.point e, fun e => congrArg Sum.inr
          (R.circle.injective (Sum.inr_injective e))⟩, fun z' e => nomatch e⟩
  simp only [ReidemeisterMove.stepRel, StepRel.comp, relabelRel, StepRel.mk.injEq, and_false,
    false_and, exists_false, false_or, or_false]
  refine ⟨funext fun c => funext fun d => propext ⟨?_, ?_⟩,
    funext fun j => funext fun l => propext ⟨?_, ?_⟩,
    funext fun j => funext fun y => propext ⟨?_, ?_⟩, trivial⟩
  · rintro ⟨_, rfl, rfl⟩; exact side.crossing_old c
  · rintro rfl; exact ⟨_, rfl, (side.crossing_old c).symm⟩
  · rintro ⟨i, hi, e⟩
    rw [e]
    exact ((hone j).1 i).1 hi
  · intro e
    exact ⟨R.circle.symm l, ((hone j).1 _).2 (by rwa [R.circle.apply_symm_apply]),
      (R.circle.apply_symm_apply l).symm⟩
  · rintro ⟨d, ⟨z, hz, hy⟩, hyd⟩
    obtain ⟨z', hz', hc⟩ := (hone j).2 z hz
    refine ⟨z', hz', ?_⟩
    rw [mem_closureUnder_opposite_iff] at hy ⊢
    refine .trans _ _ _ (.symm _ _ hc) ?_
    rw [show y = Prod.map R.crossing id (d, y.2) from Prod.ext hyd rfl]
    exact (hloc _ _).2 hy
  · rintro ⟨z', hz', hy⟩
    rcases hz : f j with z | i
    · obtain ⟨z'', hz'', hc⟩ := (hone j).2 z hz
      obtain rfl := Sum.inl_injective (hz'.symm.trans hz'')
      refine ⟨R.crossing.symm y.1, ⟨z, hz, ?_⟩, (R.crossing.apply_symm_apply y.1).symm⟩
      rw [mem_closureUnder_opposite_iff] at hy ⊢
      refine (hloc _ _).1 (.trans _ _ _ hc ?_)
      rw [show Prod.map R.crossing id (R.crossing.symm y.1, y.2) = y from
        Prod.ext (R.crossing.apply_symm_apply y.1) rfl]
      exact hy
    · exact absurd (hz'.symm.trans (((hone j).1 i).1 hz)) Sum.inl_ne_inr

end Canon.LinkHomology.ReidemeisterTwoData

end
