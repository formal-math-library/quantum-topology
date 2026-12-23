import Canon.Bridge.Proofs.BarNatan.BigonSides
import Canon.Bridge.Proofs.BarNatan.Reading
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.Identification
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.BigonJoins

/-!
# Two readings of a second move that take away one bigon

A free circle is followed through a second move by a point off the bigon.  Two such points on one
component of the link lie on one circle of the resolution in which the strands run past each
other, so two readings with one bigon have, up to the choice of these points, one footprint, and
the choice changes neither the formal maps nor what colourings agree.

## Main results

* `Canon.LinkHomology.ReidemeisterTwoData.stateSetoid_of_componentSetoid`;
* `Canon.LinkHomology.ReidemeisterTwoData.corners_reading`, `exists_hasFootprint_of_reading`.
-/

noncomputable section

namespace Canon.LinkHomology

open UnorientedDiagram BarNatan

namespace ReidemeisterTwoData

variable {D D' : LinkDiagram} (M : ReidemeisterTwoData D D')

/-- Off the bigon, the points of the component of a lost slot are on one circle. -/
theorem stateSetoid_of_componentSetoid {z z' : Fin D'.numCrossings × Fin 4}
    (hl : ∀ c u, ¬ D'.stateSetoid {M.crossingB} z (M.old c, u)) (hz : ¬ M.IsInner z)
    (hz' : ¬ M.IsInner z') (h : D'.componentSetoid z z') :
    D'.stateSetoid {M.crossingB} z z' := by
  classical
  set B : Finset (Fin D'.numCrossings) := {M.crossingB}
  have ha : M.crossingA ∉ B := by simp [B, M.crossingA_ne_crossingB]
  have hb : M.crossingB ∈ B := by simp [B]
  let r : Fin D'.numCrossings × Fin 4 → Fin D'.numCrossings × Fin 4 :=
    fun y => if M.IsInner y then D'.opposite y else y
  have hedge : ∀ y, D'.stateSetoid B y (D'.edge y) := fun y => .rel _ _ (Or.inl rfl)
  have hsm : ∀ y, D'.stateSetoid B y (D'.smoothPartner B y) := fun y => .rel _ _ (Or.inr rfl)
  have pa := (smoothPartner_even B M.crossingA M.s_even).2 ha
  have pb := (smoothPartner_even B M.crossingB M.t_even).1 hb
  have path₁ : D'.stateSetoid B (M.crossingA, M.s + 2) (M.crossingB, M.t + 2) := by
    refine .trans _ _ _ (hsm _) ?_
    rw [pa.2.2.1]
    refine .trans _ _ _ (hedge _) ?_
    rw [M.edge_s_add_three, ← pb.2.1]
    exact hsm _
  have path₂ : D'.stateSetoid B (M.crossingA, M.s + 1) (M.crossingB, M.t + 3) := by
    refine .trans _ _ _ (hsm _) ?_
    rw [pa.2.1]
    refine .trans _ _ _ (hedge _) ?_
    rw [M.edge_s, ← pb.1]
    exact hsm _
  have hopp : ∀ y, M.IsInner y → ¬ M.IsInner (D'.opposite y) := by
    have h₂ : ∀ u w : Fin 4, (u = w ∨ u = w + 3 → ¬ (u + 2 = w ∨ u + 2 = w + 3)) ∧
        (u = w ∨ u = w + 1 → ¬ (u + 2 = w ∨ u + 2 = w + 1)) := by decide
    rintro ⟨c, u⟩ hy ho
    by_cases hA : c = M.crossingA
    · subst hA
      exact (h₂ u M.s).1 ((M.isInner_crossingA_iff u).1 hy) ((M.isInner_crossingA_iff _).1 ho)
    · have hB : c = M.crossingB := by
        rcases hy with e | e | e | e
        all_goals first | exact absurd (congrArg Prod.fst e) hA | exact congrArg Prod.fst e
      subst hB
      exact (h₂ u M.t).2 ((M.isInner_crossingB_iff u).1 hy) ((M.isInner_crossingB_iff _).1 ho)
  have hcase : ∀ c u, (∃ c', M.old c' = c) ∨ M.IsInner (c, u) ∨
      M.IsInner (D'.opposite (c, u)) := by
    intro c u
    by_cases hA : c = M.crossingA
    · subst hA
      refine .inr ?_
      rw [show D'.opposite (M.crossingA, u) = (M.crossingA, u + 2) from rfl,
        M.isInner_crossingA_iff, M.isInner_crossingA_iff]
      generalize M.s = w
      revert u w; decide
    by_cases hB : c = M.crossingB
    · subst hB
      refine .inr ?_
      rw [show D'.opposite (M.crossingB, u) = (M.crossingB, u + 2) from rfl,
        M.isInner_crossingB_iff, M.isInner_crossingB_iff]
      generalize M.t = w
      revert u w; decide
    exact .inl (M.exists_old_of_ne hA hB)
  let Q : Fin D'.numCrossings × Fin 4 → Prop := fun y => D'.stateSetoid B z (r y)
  have hQopp : ∀ y, Q y → Q (D'.opposite y) := by
    rintro ⟨c, u⟩ hy
    have hinv : D'.opposite (D'.opposite (c, u)) = (c, u) := D'.opposite_involutive _
    rcases hcase c u with ⟨c', rfl⟩ | hi | hi
    · simp only [Q, r, M.not_isInner_old, if_false] at hy
      exact absurd hy (hl _ _)
    · simpa [Q, r, hi, hopp _ hi] using hy
    · have hn : ¬ M.IsInner (c, u) := hinv ▸ hopp _ hi
      simpa [Q, r, hi, hn, hinv] using hy
  have hQedge : ∀ y, Q y → Q (D'.edge y) := by
    intro y hy
    by_cases hi : M.IsInner y
    · have hi' := M.exists_isInner_edge hi
      simp only [Q, r, hi, hi', if_true] at hy ⊢
      refine .trans _ _ _ hy ?_
      rcases hi with rfl | rfl | rfl | rfl
      · rw [M.edge_s]; exact path₁
      · rw [M.edge_s_add_three]
        show D'.stateSetoid B (M.crossingA, M.s + 3 + 2) (M.crossingB, M.t + 1 + 2)
        simpa [add_assoc] using path₂
      · rw [M.edge_t]; exact .symm _ _ path₁
      · rw [M.edge_t_add_one]
        show D'.stateSetoid B (M.crossingB, M.t + 1 + 2) (M.crossingA, M.s + 3 + 2)
        simpa [add_assoc] using (Setoid.symm' _ path₂)
    · have hi' : ¬ M.IsInner (D'.edge y) := fun h =>
        hi (D'.edge_edge y ▸ M.exists_isInner_edge h)
      simp only [Q, r, hi, hi', if_false] at hy ⊢
      exact .trans _ _ _ hy (hedge y)
  have key : ∀ y y', D'.componentSetoid y y' → (Q y ↔ Q y') := by
    intro y y' hyy
    induction hyy with
    | rel a b e =>
      rcases e with rfl | rfl
      · exact ⟨hQedge a, fun h => D'.edge_edge a ▸ hQedge _ h⟩
      · exact ⟨hQopp a, fun h => D'.opposite_involutive a ▸ hQopp _ h⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have := (key z z' h).1 (by simp only [Q, r, hz, if_false]; exact .refl _)
  simpa [Q, r, hz'] using this

variable {X Y E E' : LinkDiagram} (N : ReidemeisterTwoData E E')
  {pre : X.Relabelling D} {post : D'.Relabelling Y} {pre' : X.Relabelling E}
  {post' : E'.Relabelling Y}
  (h : DressedStep.stepRel ⟨D, D', pre, .move (.two M), post⟩ =
    DressedStep.stepRel ⟨E, E', pre', .move (.two N), post'⟩)
  (hside : ∀ x, (ReidemeisterMove.two N).IsNewSide x ↔ (ReidemeisterMove.two M).IsNewSide
    (Prod.map (LinkDiagram.Relabelling.betweenSources post post').crossing id x))

include h in
/-- The two readings have one correspondence of the old crossings. -/
theorem old_reading (c : Fin X.numCrossings) :
    post'.crossing (N.old (pre'.crossing c)) = post.crossing (M.old (pre.crossing c)) := by
  have := congrFun (congrFun (congrArg StepRel.crossing h) c)
    (post.crossing (M.old (pre.crossing c)))
  rw [DressedStep.stepRel_crossing_iff, DressedStep.stepRel_crossing_iff] at this
  obtain ⟨d, hd, he⟩ := this.mp ⟨_, rfl, rfl⟩
  rw [← he]
  exact congrArg post'.crossing hd.symm

include hside in
/-- Readings with the same sides have the same corners and slots. -/
theorem corners_reading :
    (LinkDiagram.Relabelling.betweenSources post post').crossing N.crossingA = M.crossingA ∧
      (LinkDiagram.Relabelling.betweenSources post post').crossing N.crossingB = M.crossingB ∧
      N.s = M.s ∧ N.t = M.t := by
  set R := LinkDiagram.Relabelling.betweenSources post post'
  simp only [isNewSide_iff] at hside
  have h₁ : M.IsInner (R.crossing N.crossingA, N.s) := (hside _).1 (.inl rfl)
  have h₂ : M.IsInner (R.crossing N.crossingA, N.s + 3) := (hside _).1 (.inr (.inl rfl))
  have key : ∀ u w v : Fin 4, (u : ℕ) % 2 = 0 → (w : ℕ) % 2 = 0 → (v : ℕ) % 2 = 0 →
      ((u = w ∨ u = w + 3) → u = w) ∧
        ¬ ((u = v ∨ u = v + 1) ∧ (u + 3 = v ∨ u + 3 = v + 1)) := by decide
  have k := key N.s M.s M.t N.s_even M.s_even M.t_even
  have hA : R.crossing N.crossingA = M.crossingA := by
    by_contra hne
    have hB : R.crossing N.crossingA = M.crossingB := by
      rcases h₁ with e | e | e | e
      all_goals first | exact absurd (congrArg Prod.fst e) hne | exact congrArg Prod.fst e
    rw [hB, M.isInner_crossingB_iff] at h₁ h₂
    exact k.2 ⟨h₁, h₂⟩
  rw [hA, M.isInner_crossingA_iff] at h₁
  have hs := k.1 h₁
  have e := R.edge_eq (N.crossingA, N.s)
  rw [N.edge_s, Prod.map_apply, Prod.map_apply, id, id, hA, hs, M.edge_s] at e
  exact ⟨hA, (Prod.ext_iff.1 e).1, hs, (Prod.ext_iff.1 e).2⟩

include h hside in
/-- A reading with the same bigon has, up to the choice of the points on the free circles, one
footprint with the first, and that choice changes no formal map and no agreement of colours. -/
theorem exists_hasFootprint_of_reading (hM : ∀ k x, M.freeCircle k = .inl x → ¬ M.IsInner x)
    (hN : ∀ k x, N.freeCircle k = .inl x → ¬ N.IsInner x) :
    ∃ N' : ReidemeisterTwoData E E',
      (ReidemeisterMove.two N').HasFootprint (.two M)
          (LinkDiagram.Relabelling.between pre pre')
          (LinkDiagram.Relabelling.betweenSources post post') ∧
        N'.s = N.s ∧ N'.t = N.t ∧
        ∀ k (B : Finset (Fin E.numCrossings)), markedCircle (N'.freeCircle k) (N.liftState B) =
          markedCircle (N.freeCircle k) (N.liftState B) ∧
          markedCircle (N'.freeCircle k) {N.crossingB} =
            markedCircle (N.freeCircle k) {N.crossingB} := by
  set R := LinkDiagram.Relabelling.betweenSources post post' with hR
  set P := LinkDiagram.Relabelling.between pre pre' with hP
  obtain ⟨hA, hB, hs, ht⟩ := M.corners_reading N hside
  let f : Fin E.numFreeCircles → MarkedPoint E'.toUnorientedDiagram := fun k =>
    Sum.map (Prod.map R.crossing.symm id) R.circle.symm (M.freeCircle (P.circle k))
  have hf : ∀ k, R.point (f k) = M.freeCircle (P.circle k) := fun k => by
    show Sum.map _ _ (Sum.map _ _ _) = _
    rw [Sum.map_map]
    rcases M.freeCircle (P.circle k) with x | i
    · exact congrArg Sum.inl (Prod.ext (R.crossing.apply_symm_apply _) rfl)
    · exact congrArg Sum.inr (R.circle.apply_symm_apply _)
  have hcirc : ∀ k, markedCircle (f k) {N.crossingB} =
      markedCircle (N.freeCircle k) {N.crossingB} := fun k => by
    obtain ⟨k, rfl⟩ := pre'.circle.surjective k
    have hk : P.circle (pre'.circle k) = pre.circle k :=
      LinkDiagram.Relabelling.circle_between pre pre' k
    rcases hz : N.freeCircle (pre'.circle k) with z | i
    · rcases hw : M.freeCircle (pre.circle k) with w | j
      · have hfk : f (pre'.circle k) = .inl (R.crossing.symm w.1, w.2) := by
          simp only [f, hk, hw, Sum.map_inl]
          rfl
        have hrel := congrFun (congrFun (congrArg StepRel.circleSlot h) k)
          (post.crossing w.1, w.2)
        rw [DressedStep.stepRel_circleSlot_iff, DressedStep.stepRel_circleSlot_iff] at hrel
        obtain ⟨d, ⟨z₀, hz₀, hmem⟩, hd⟩ :=
          hrel.mp ⟨w.1, ⟨w, hw, (mem_closureUnder_opposite_iff _ _).2 (Setoid.refl' _ _)⟩, rfl⟩
        obtain rfl : z = z₀ := Sum.inl_injective (hz.symm.trans hz₀)
        have hd' : R.crossing.symm w.1 = d := R.crossing.injective
          ((R.crossing.apply_symm_apply _).trans (post.crossing.injective
            (hd.symm.trans (LinkDiagram.Relabelling.crossing_betweenSources post post' d).symm)))
        rw [hfk, hd', markedCircle_inl_eq_iff]
        refine Setoid.symm' _ (N.stateSetoid_of_componentSetoid (fun c u hc => ?_) (hN _ _ hz) ?_
          ((mem_closureUnder_opposite_iff _ _).1 hmem))
        · refine (N.freeCircle_range _).1 ⟨pre'.circle k, rfl⟩ c u ?_
          rw [hz]
          exact ((markedCircle_inl_eq_iff _).2 hc).symm
        · intro hi
          have hi' := (hside _).1 ((N.isNewSide_iff _).2 hi)
          rw [M.isNewSide_iff, Prod.map_apply, id, ← hd', Equiv.apply_symm_apply] at hi'
          exact hM _ w hw hi'
      · have hrel := congrFun (congrFun (congrArg StepRel.circle h) k) (post.circle j)
        rw [DressedStep.stepRel_circle_iff, DressedStep.stepRel_circle_iff] at hrel
        obtain ⟨i, hi, -⟩ := hrel.mp ⟨j, hw, rfl⟩
        exact absurd (hz.symm.trans hi) Sum.inl_ne_inr
    · have hrel := congrFun (congrFun (congrArg StepRel.circle h) k) (post'.circle i)
      rw [DressedStep.stepRel_circle_iff, DressedStep.stepRel_circle_iff] at hrel
      obtain ⟨j, hj, he⟩ := hrel.mpr ⟨i, hz, rfl⟩
      change M.freeCircle (pre.circle k) = .inr j at hj
      have hi' : R.circle.symm j = i := R.circle.injective
        ((R.circle.apply_symm_apply _).trans (post.circle.injective
          (he.trans (LinkDiagram.Relabelling.circle_betweenSources post post' i).symm)))
      simp only [f, hk, hj, Sum.map_inr, hi']
  refine ⟨{ N with
      freeCircle := f
      freeCircle_injective := fun k l e =>
        N.freeCircle_injective ((hcirc k).symm.trans (e.trans (hcirc l)))
      freeCircle_range := fun C =>
        (exists_congr fun k => ⟨fun e => (hcirc k).symm.trans e, fun e => (hcirc k).trans e⟩).trans
          (N.freeCircle_range C) }, ?_, rfl, rfl, fun k B => ⟨?_, hcirc k⟩⟩
  · refine ⟨fun c => by simp [ReidemeisterMove.innerOld], fun c => ?_, fun c _ => ?_,
      fun k => .inl (hf k), fun x =>
          by simp [ReidemeisterMove.IsOldSide, ReidemeisterMove.oldSides],
      fun x => hside x⟩
    · simp only [ReidemeisterMove.innerNew, Finset.mem_insert, Finset.mem_singleton, ← hA, ← hB]
      exact or_congr (Equiv.apply_eq_iff_eq _).symm (Equiv.apply_eq_iff_eq _).symm
    · obtain ⟨c, rfl⟩ := pre'.crossing.surjective c
      refine post.crossing.injective ?_
      simp [ReidemeisterMove.outerCrossing, hR, hP]
      exact M.old_reading N h c
  · exact (ClarkMorrisonWalker.markedCircle_freeCircle_eq N (hcirc k) B).symm

variable {E E' : LinkDiagram} {N N' : ReidemeisterTwoData E E'} (hs : N'.s = N.s)
  (hc : ∀ k (B : Finset (Fin E.numCrossings)),
    markedCircle (N'.freeCircle k) (N.liftState B) = markedCircle (N.freeCircle k) (N.liftState B))

include hc in
theorem markedCircle_mapPoint_congr (B : Finset (Fin E.numCrossings))
    (p : MarkedPoint E.toUnorientedDiagram) :
    markedCircle (mapPoint N'.old N'.freeCircle p) (insert N.crossingB (B.image N.old)) =
      markedCircle (mapPoint N.old N.freeCircle p) (insert N.crossingB (B.image N.old)) := by
  rw [show insert N.crossingB (B.image N.old) = N.liftState B by
    rw [liftState, Finset.union_comm]; rfl]
  rcases p with x | k
  · rfl
  · exact hc k B

variable {k : Type*} [CommRing k] {hE : (VirtualTangleDiagram.ofLinkDiagram E).IsPlanar}
  {hE' : (VirtualTangleDiagram.ofLinkDiagram E').IsPlanar}

include hs hc in
/-- Another choice of points on the free circles gives the same inclusion. -/
theorem formalEntry_congr (B : Finset (Fin E.numCrossings)) (B' : Finset (Fin E'.numCrossings)) :
    N'.formalEntry k hE hE' B B' = N.formalEntry k hE hE' B B' := by
  unfold formalEntry
  simp only [show N'.old = N.old from rfl, show N'.crossingA = N.crossingA from rfl,
    show N'.crossingB = N.crossingB from rfl, hs]
  split_ifs with h₁
  · unfold pointSurface
    congr 2
    funext C C'
    refine propext (exists_congr fun p => ?_)
    have e := (closedCircleOf_eq_iff_markedCircle hE' _ _).2
      (h₁ ▸ markedCircle_mapPoint_congr hc B p)
    simp only [show N'.old = N.old from rfl] at e
    simp only [exists_eq_left, e]
  · congr 1
    funext p q
    have e := markedCircle_mapPoint_congr hc B p
    simp only [show N'.old = N.old from rfl] at e
    exact congrArg (· ∧ _) (propext ⟨e.symm.trans, e.trans⟩)
  · rfl

include hs hc in
/-- Another choice of points on the free circles gives the same retraction. -/
theorem retractEntry_congr (B' : Finset (Fin E'.numCrossings)) (B : Finset (Fin E.numCrossings)) :
    N'.retractEntry k hE hE' B' B = N.retractEntry k hE hE' B' B := by
  unfold retractEntry
  simp only [show N'.old = N.old from rfl, show N'.crossingA = N.crossingA from rfl,
    show N'.crossingB = N.crossingB from rfl, hs]
  split_ifs with h₁
  · unfold pointSurface
    congr 2
    funext C C'
    refine propext ?_
    have e := fun p => (closedCircleOf_eq_iff_markedCircle hE' _ _).2
      (h₁ ▸ markedCircle_mapPoint_congr hc B p)
    simp only [show N'.old = N.old from rfl] at e
    constructor
    · rintro ⟨_, p, rfl, h₁, h₂⟩; exact ⟨_, p, rfl, (e p).symm.trans h₁, h₂⟩
    · rintro ⟨_, p, rfl, h₁, h₂⟩; exact ⟨_, p, rfl, (e p).trans h₁, h₂⟩
  · congr 2
    funext q p
    have e := markedCircle_mapPoint_congr hc B p
    simp only [show N'.old = N.old from rfl] at e
    exact congrArg (· ∧ _) (propext ⟨e.symm.trans, e.trans⟩)
  · rfl

include hs in
/-- Another choice of points on the free circles lets the same colourings agree. -/
theorem compat_congr
    (hb : ∀ k, markedCircle (N'.freeCircle k) {N.crossingB} =
      markedCircle (N.freeCircle k) {N.crossingB})
    (c : MarkedPoint E.toUnorientedDiagram → Bool)
        (c' : MarkedPoint E'.toUnorientedDiagram → Bool) :
    (ReidemeisterMove.two N').Compat c c' ↔ (ReidemeisterMove.two N).Compat c c' := by
  simp only [ReidemeisterMove.Compat, show N'.old = N.old from rfl,
    show N'.crossingA = N.crossingA from rfl, ReidemeisterMove.newSides, hs]
  exact and_congr Iff.rfl (forall₂_congr fun k _ => imp_congr_left
    ⟨fun e => e.trans (hb k), fun e => e.trans (hb k).symm⟩)

end ReidemeisterTwoData

end Canon.LinkHomology

end
