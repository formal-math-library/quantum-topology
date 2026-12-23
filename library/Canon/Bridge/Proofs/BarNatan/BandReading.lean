import Canon.Bridge.Proofs.BarNatan.Reading
import Canon.Bridge.Proofs.Knot.Movie.BandPlaces

/-!
# The band of a saddle is fixed by the relations and the edges

Two readings of one saddle between codes have bands with the same ends and sides: a free circle
is at an end when it is related to no circle after the saddle, and an edge when the saddle
changes it or relates it to a free circle.

## Main results

* `Canon.LinkDiagram.SaddleBand.isEndPlace_inl_iff`, `isSidePlace_inl_iff`;
* `Canon.LinkHomology.DressedStep.band_reading`.
-/

noncomputable section

namespace Canon

open LinkHomology

namespace LinkDiagram.SaddleBand

variable {D : LinkDiagram} (b : D.SaddleBand)

/-- An edge is at an end of a band exactly when the saddle changes it or relates it to a free
circle. -/
theorem isEndPlace_inl_iff (y : Fin D.numCrossings × Fin 4) :
    b.IsEndPlace (.inl y) ↔ b.rewire y ≠ y ∨
      (∃ l, (MovieStep.saddle D b).stepRel.slotCircle y l) ∨
        ∃ k, (MovieStep.saddle D b).stepRel.circleSlot k y := by
  cases b with
  | betweenEdges x u hx hu ne inFace =>
    have hxe : D.edge x ≠ u := fun e => by
      have := D.isOutgoing_edge x
      rw [e, hu, hx] at this
      simp at this
    have hue : D.edge u ≠ x := fun e => hxe (by rw [← e, D.edge_edge])
    have he : D.edge x ≠ D.edge u := fun e => ne (D.edge.injective e)
    simp only [IsEndPlace, ends, OnEdge, rewire, MovieStep.stepRel, newEnds, reduceCtorEq,
      false_and, or_self, exists_false, or_false, Sum.inl.injEq, exists_eq_left']
    constructor
    · rintro ((rfl | rfl) | (rfl | rfl))
      · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (D.edge_ne y).symm hue.symm,
          Ne.symm ne]
      · simp [Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne (fun e : D.edge u = x => hue e) (D.edge_ne u), he.symm]
      · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxe.symm (D.edge_ne y).symm, ne]
      · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (fun e : D.edge x = x =>
          D.edge_ne x e) hxe, he]
    · intro h
      by_contra hc
      push Not at hc
      refine h ?_
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hc.1.2 hc.2.2,
        Equiv.swap_apply_of_ne_of_ne hc.1.1 hc.2.1]
  | edgeCircle x i =>
    simp [IsEndPlace, ends, rewire, MovieStep.stepRel, newEnds, OnEdge, saddle]
    exact Iff.rfl
  | onEdge x =>
    simp [IsEndPlace, ends, rewire, MovieStep.stepRel, newEnds, OnEdge]
    exact fun _ => ⟨_, rfl⟩
  | betweenCircles i j ne =>
    simp [IsEndPlace, ends, rewire, MovieStep.stepRel, newEnds, OnEdge]
  | onCircle i =>
    simp [IsEndPlace, ends, rewire, MovieStep.stepRel, newEnds, OnEdge]

/-- An edge is on a side of a band exactly when it is at an end. -/
theorem isSidePlace_inl_iff (y : Fin D.numCrossings × Fin 4) :
    b.IsSidePlace (.inl y) ↔ b.IsEndPlace (.inl y) := by
  cases b with
  | betweenEdges x u hx hu ne inFace =>
    have hxe : D.edge x ≠ u := fun e => by
      have := D.isOutgoing_edge x
      rw [e, hu, hx] at this
      simp at this
    have hue : D.edge u ≠ x := fun e => hxe (by rw [← e, D.edge_edge])
    have e₁ : (D.saddle (betweenEdges x u hx hu ne inFace)).edge x = D.edge u := by
      show Equiv.swap x u (Equiv.swap (D.edge x) (D.edge u) (D.edge x)) = _
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hue (D.edge_ne u)]
    have e₂ : (D.saddle (betweenEdges x u hx hu ne inFace)).edge u = D.edge x := by
      show Equiv.swap x u (Equiv.swap (D.edge x) (D.edge u) (D.edge u)) = _
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (D.edge_ne x) hxe]
    simp only [IsSidePlace, IsEndPlace, newEnds, ends, OnEdge]
    constructor
    · rintro (⟨z, e, h | h⟩ | ⟨z, e, h | h⟩) <;> obtain rfl := Sum.inl_injective e
      · exact .inl ⟨_, rfl, .inl h⟩
      · exact .inr ⟨_, rfl, .inr (h.trans e₁)⟩
      · exact .inr ⟨_, rfl, .inl h⟩
      · exact .inl ⟨_, rfl, .inr (h.trans e₂)⟩
    · rintro (⟨z, e, h | h⟩ | ⟨z, e, h | h⟩) <;> obtain rfl := Sum.inl_injective e
      · exact .inl ⟨_, rfl, .inl h⟩
      · exact .inr ⟨_, rfl, .inr (h.trans e₂.symm)⟩
      · exact .inr ⟨_, rfl, .inl h⟩
      · exact .inl ⟨_, rfl, .inr (h.trans e₁.symm)⟩
  | edgeCircle x i =>
    constructor
    · rintro (⟨z, e, h⟩ | ⟨z, e, h⟩) <;> obtain rfl := Sum.inl_injective e <;>
        exact .inl ⟨_, rfl, h⟩
    · rintro (⟨z, e, h⟩ | ⟨z, e, -⟩)
      · obtain rfl := Sum.inl_injective e
        exact .inl ⟨_, rfl, h⟩
      · exact absurd e Sum.inr_ne_inl
  | onEdge x =>
    constructor
    · rintro (⟨z, e, h⟩ | ⟨z, e, -⟩)
      · obtain rfl := Sum.inl_injective e
        exact .inl ⟨_, rfl, h⟩
      · exact absurd e Sum.inr_ne_inl
    · rintro (⟨z, e, h⟩ | ⟨z, e, h⟩) <;> obtain rfl := Sum.inl_injective e <;>
        exact .inl ⟨_, rfl, h⟩
  | betweenCircles i j ne => simp [IsSidePlace, IsEndPlace, newEnds, ends, OnEdge]
  | onCircle i => simp [IsSidePlace, IsEndPlace, newEnds, ends, OnEdge]

/-- A free circle is at an end exactly when the saddle relates it to no circle. -/
theorem isEndPlace_inr_iff (k : Fin D.numFreeCircles) :
    b.IsEndPlace (.inr k) ↔ ∀ l, ¬ (MovieStep.saddle D b).stepRel.circle k l := by
  refine ⟨fun h l hl => h.elim hl.1 hl.2.1, fun h => by_contra fun hn => ?_⟩
  obtain ⟨l, hl, -⟩ := b.exists_point_of_not_isEndPlace hn
  exact h l ⟨fun e => hn (.inl e), fun e => hn (.inr e), hl⟩

/-- A free circle after the saddle is on a side exactly when none is related to it. -/
theorem isSidePlace_inr_iff (l : Fin b.numFreeCircles) :
    b.IsSidePlace (.inr l) ↔ ∀ k, ¬ (MovieStep.saddle D b).stepRel.circle k l := by
  refine ⟨fun h k hk => ?_, fun h => by_contra fun hn => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hk
    obtain ⟨l', hl', hn⟩ := b.exists_point_of_not_isEndPlace (k := k) (not_or.2 ⟨h₁, h₂⟩)
    obtain rfl := Sum.inr_injective (hl'.symm.trans h₃)
    exact hn h
  · obtain ⟨k, hk, he⟩ := b.exists_of_not_isSidePlace hn
    exact h k ⟨fun e => hk (.inl e), fun e => hk (.inr e), he⟩

/-- A free circle at an end becomes part of a side. -/
theorem isSidePlace_point {k : Fin D.numFreeCircles} (h : b.IsEndPlace (.inr k)) :
    b.IsSidePlace (b.point (.inr k)) := by
  cases b with
  | betweenEdges => simp [IsEndPlace, ends] at h
  | onEdge => simp [IsEndPlace, ends] at h
  | edgeCircle x i =>
    obtain rfl : i = k := h.elim (fun e => absurd e Sum.inl_ne_inr) fun e => Sum.inr_injective e
    simp only [IsSidePlace, point, newEnds, Sum.elim_inr, dif_pos]
    exact .inl ⟨x, rfl, .inl rfl⟩
  | betweenCircles i j ne =>
    simp only [IsEndPlace, ends, Sum.inr.injEq] at h
    rcases h with rfl | rfl
    · refine .inl (congrArg Sum.inr ?_)
      show skipEquiv j ⟨i, ne⟩ = if hk : i = j then skipEquiv j ⟨i, ne⟩ else skipEquiv j ⟨i, hk⟩
      rw [dif_neg ne]
    · simp [IsSidePlace, point, newEnds]
  | onCircle i =>
    simp only [IsEndPlace, ends, Sum.inr.injEq, or_self] at h
    subst h
    exact .inl rfl

end LinkDiagram.SaddleBand

namespace LinkHomology.DressedStep

variable {X Y D E : LinkDiagram} {b : D.SaddleBand} {b' : E.SaddleBand}
  {pre : X.Relabelling D} {post : (D.saddle b).Relabelling Y}
  {pre' : X.Relabelling E} {post' : (E.saddle b').Relabelling Y}

/-- Two readings of one saddle have the same correspondence, ends and sides. -/
theorem band_reading
    (h : DressedStep.stepRel ⟨D, D.saddle b, pre, .saddle D b, post⟩ =
      DressedStep.stepRel ⟨E, E.saddle b', pre', .saddle E b', post'⟩) :
    let R := LinkDiagram.Relabelling.between pre pre'
    let R' := LinkDiagram.Relabelling.betweenSources post post'
    (∀ c : Fin E.numCrossings, (R'.crossing c : Fin D.numCrossings) = R.crossing c) ∧
      (∀ p, b'.IsEndPlace p ↔ b.IsEndPlace (R.point p)) ∧
      (∀ p, b'.IsSidePlace p ↔ b.IsSidePlace (R'.point p)) ∧
      ∀ k, ¬ b'.IsEndPlace (.inr k) → R'.point (b'.point (.inr k)) =
          b.point (.inr (R.circle k)) := by
  intro R R'
  have hc : ∀ c, (R'.crossing c : Fin D.numCrossings) = R.crossing c := fun c => by
    have := congrFun (congrFun (congrArg StepRel.crossing h) (pre'.crossing.symm c))
      (post'.crossing c)
    rw [stepRel_crossing_iff, stepRel_crossing_iff] at this
    obtain ⟨d, hd, he⟩ := this.mpr ⟨c, (pre'.crossing.apply_symm_apply c).symm, rfl⟩
    show post.crossing.symm (post'.crossing c) = pre.crossing (pre'.crossing.symm c)
    rw [← he, Equiv.symm_apply_apply]
    exact hd
  have hcircle : ∀ k l, (MovieStep.saddle E b').stepRel.circle k l ↔
      (MovieStep.saddle D b).stepRel.circle (R.circle k) (R'.circle l) := fun k l => by
    have := congrFun (congrFun (congrArg StepRel.circle h) (pre'.circle.symm k)) (post'.circle l)
    rw [stepRel_circle_iff, stepRel_circle_iff] at this
    constructor
    · intro hr
      obtain ⟨j, hj, he⟩ := this.mpr ⟨l, (pre'.circle.apply_symm_apply k).symm ▸ hr, rfl⟩
      have e : R'.circle l = j := by
        show post.circle.symm (post'.circle l) = j
        rw [← he, Equiv.symm_apply_apply]
      rw [e]
      exact hj
    · intro hr
      obtain ⟨j, hj, he⟩ := this.mp ⟨R'.circle l, hr, post.circle.apply_symm_apply _⟩
      obtain rfl := post'.circle.injective he
      rwa [Equiv.apply_symm_apply] at hj
  have hks : ∀ k y, (MovieStep.saddle E b').stepRel.circleSlot k y ↔
      (MovieStep.saddle D b).stepRel.circleSlot (R.circle k) (Prod.map R.crossing id y) := by
    intro k y
    have := congrFun (congrFun (congrArg StepRel.circleSlot h) (pre'.circle.symm k))
      (Prod.map post'.crossing id y)
    rw [stepRel_circleSlot_iff, stepRel_circleSlot_iff] at this
    constructor
    · intro hr
      obtain ⟨d, hd, he⟩ := this.mpr ⟨y.1, (pre'.circle.apply_symm_apply k).symm ▸ hr, rfl⟩
      have e : R.crossing y.1 = d := by
        rw [← hc]
        show post.crossing.symm (post'.crossing y.1) = d
        rw [show post'.crossing y.1 = post.crossing d from he.symm, Equiv.symm_apply_apply]
      show (MovieStep.saddle D b).stepRel.circleSlot (R.circle k) (R.crossing y.1, y.2)
      rw [e]
      exact hd
    · intro hr
      obtain ⟨d, hd, he⟩ := this.mp ⟨R.crossing y.1, hr, by
        rw [← hc]; exact post.crossing.apply_symm_apply _⟩
      obtain rfl : d = y.1 := post'.crossing.injective he
      rwa [Equiv.apply_symm_apply] at hd
  have hsk : ∀ y l, (MovieStep.saddle E b').stepRel.slotCircle y l ↔
      (MovieStep.saddle D b).stepRel.slotCircle (Prod.map R.crossing id y) (R'.circle l) := by
    intro y l
    have := congrFun (congrFun (congrArg StepRel.slotCircle h)
      (Prod.map pre'.crossing.symm id y)) (post'.circle l)
    constructor
    · intro hr
      obtain ⟨j, hj, he⟩ | ⟨d, -, hf⟩ := this.mpr (.inl ⟨l, .inr
        ⟨y.1, (pre'.crossing.apply_symm_apply y.1).symm, hr⟩, rfl⟩)
      · obtain ⟨_, hf, -⟩ | ⟨d, hd, hr'⟩ := hj
        · exact hf.elim
        · obtain rfl := hd
          have e : R'.circle l = j := by
            show post.circle.symm (post'.circle l) = j
            rw [show post'.circle l = post.circle j from he, Equiv.symm_apply_apply]
          rw [e]
          exact hr'
      · exact hf.elim
    · intro hr
      obtain ⟨j, hj, he⟩ | ⟨d, -, hf⟩ := this.mp (.inl ⟨R'.circle l, .inr
        ⟨R.crossing y.1, rfl, hr⟩, (post.circle.apply_symm_apply _).symm⟩)
      · obtain ⟨_, hf, -⟩ | ⟨d, hd, hr'⟩ := hj
        · exact hf.elim
        · obtain rfl : j = l := (post'.circle.injective he).symm
          obtain rfl : d = y.1 := hd.trans (pre'.crossing.apply_symm_apply y.1)
          exact hr'
      · exact hf.elim
  have hinj : Function.Injective (Prod.map R.crossing id :
      Fin E.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4) :=
    R.crossing.injective.prodMap Function.injective_id
  have hrw : ∀ y, b.rewire (Prod.map R.crossing id y) = Prod.map R.crossing id (b'.rewire y) := by
    intro y
    obtain ⟨z, rfl⟩ : ∃ z, E.edge z = y := ⟨E.edge y, E.edge_edge y⟩
    have e := R'.edge_eq z
    have hmap : ∀ w : Fin E.numCrossings × Fin 4, (Prod.map R'.crossing id w :
        Fin D.numCrossings × Fin 4) = Prod.map R.crossing id w := fun w => Prod.ext (hc w.1) rfl
    exact (congrArg b.rewire (R.edge_eq z)).trans
      ((congrArg (D.saddle b).edge (hmap z)).symm.trans (e.symm.trans (hmap _)))
  have hend : ∀ y, b'.IsEndPlace (.inl y) ↔ b.IsEndPlace (.inl (Prod.map R.crossing id y)) := by
    intro y
    rw [b'.isEndPlace_inl_iff, b.isEndPlace_inl_iff, hrw]
    refine or_congr (not_congr hinj.eq_iff.symm) (or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩)
    · rintro ⟨l, hl⟩; exact ⟨_, (hsk y l).1 hl⟩
    · rintro ⟨l, hl⟩
      obtain ⟨l, rfl⟩ := R'.circle.surjective l
      exact ⟨l, (hsk y l).2 hl⟩
    · rintro ⟨k, hk⟩; exact ⟨_, (hks k y).1 hk⟩
    · rintro ⟨k, hk⟩
      obtain ⟨k, rfl⟩ := R.circle.surjective k
      exact ⟨k, (hks k y).2 hk⟩
  refine ⟨hc, ?_, ?_, fun k hk => ?_⟩
  · rintro (y | k)
    · exact hend y
    · show b'.IsEndPlace (.inr k) ↔ b.IsEndPlace (.inr (R.circle k))
      rw [b'.isEndPlace_inr_iff, b.isEndPlace_inr_iff, ← R'.circle.forall_congr_right]
      exact forall_congr' fun l => not_congr (hcircle k l)
  · rintro (y | l)
    · have e : R'.point (.inl y) = (.inl (Prod.map R.crossing id y) :
          (Fin D.numCrossings × Fin 4) ⊕ Fin b.numFreeCircles) :=
        congrArg Sum.inl (Prod.ext (hc y.1) rfl)
      exact (b'.isSidePlace_inl_iff y).trans ((hend y).trans
        ((b.isSidePlace_inl_iff _).symm.trans (iff_of_eq (congrArg b.IsSidePlace e.symm))))
    · show b'.IsSidePlace (.inr l) ↔ b.IsSidePlace (.inr (R'.circle l))
      exact (b'.isSidePlace_inr_iff l).trans
          (((forall_congr' fun k => not_congr (hcircle k l)).trans
        ⟨fun h k => R.circle.apply_symm_apply k ▸ h (R.circle.symm k), fun h k => h _⟩).trans
          (b.isSidePlace_inr_iff _).symm)
  · obtain ⟨l, hl, -⟩ := b'.exists_point_of_not_isEndPlace hk
    obtain ⟨-, -, he⟩ := (hcircle k l).1 ⟨fun e => hk (.inl e), fun e => hk (.inr e), hl⟩
    rw [hl, he]
    rfl

end LinkHomology.DressedStep

end Canon

end
