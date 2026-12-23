import Canon.Bridge.Proofs.BarNatan.MoveTransfer

/-!
# Two readings of one step between codes

Dressed steps under one step between codes have the same relations.  For a first or a second
Reidemeister move they then have one footprint, as soon as they take away the same monogon or
bigon.

## Main results

* `Canon.LinkHomology.DressedStep.Underlies.stepRel_eq`;
* `Canon.LinkHomology.ReidemeisterOneData.crossing_reading`, `slot_reading`,
  `hasFootprint_of_reading`.
-/

noncomputable section

namespace Canon

open LinkHomology

namespace LinkDiagram.Relabelling

variable {P D E : LinkDiagram}

/-- Two relabellings to one code give one between their sources. -/
def betweenSources (p : D.Relabelling P) (p' : E.Relabelling P) : E.Relabelling D where
  crossing := p'.crossing.trans p.crossing.symm
  circle := p'.circle.trans p.circle.symm
  isPositive_eq c := by
    rw [← p'.isPositive_eq, ← p.isPositive_eq, Equiv.trans_apply, Equiv.apply_symm_apply]
  edge_eq x := by
    have hinj : Function.Injective (Prod.map p.crossing id : _ → Fin P.numCrossings × Fin 4) :=
      p.crossing.injective.prodMap Function.injective_id
    have e : ∀ z : Fin E.numCrossings × Fin 4,
        Prod.map p.crossing id (Prod.map (p'.crossing.trans p.crossing.symm) id z) =
          Prod.map p'.crossing id z := fun z => Prod.ext (p.crossing.apply_symm_apply _) rfl
    apply hinj
    rw [p.edge_eq, e, e, p'.edge_eq]

@[simp] theorem crossing_betweenSources (p : D.Relabelling P) (p' : E.Relabelling P)
    (c : Fin E.numCrossings) :
    p.crossing ((betweenSources p p').crossing c) = p'.crossing c :=
  p.crossing.apply_symm_apply _

@[simp] theorem crossing_between (p : P.Relabelling D) (p' : P.Relabelling E)
    (c : Fin P.numCrossings) : (between p p').crossing (p'.crossing c) = p.crossing c :=
  congrArg p.crossing (p'.crossing.symm_apply_apply c)

@[simp] theorem circle_betweenSources (p : D.Relabelling P) (p' : E.Relabelling P)
    (k : Fin E.numFreeCircles) :
    p.circle ((betweenSources p p').circle k) = p'.circle k :=
  p.circle.apply_symm_apply _

@[simp] theorem circle_between (p : P.Relabelling D) (p' : P.Relabelling E)
    (k : Fin P.numFreeCircles) : (between p p').circle (p'.circle k) = p.circle k :=
  congrArg p.circle (p'.circle.symm_apply_apply k)

end LinkDiagram.Relabelling

namespace LinkHomology

variable {X Y : LinkDiagram}

namespace DressedStep

/-- The crossings related by a dressed step. -/
theorem stepRel_crossing_iff (μ : DressedStep X Y) (c : Fin X.numCrossings)
    (e : Fin Y.numCrossings) : μ.stepRel.crossing c e ↔
      ∃ d, μ.step.stepRel.crossing (μ.pre.crossing c) d ∧ μ.post.crossing d = e := by
  constructor
  · rintro ⟨d, ⟨c', rfl, hd⟩, rfl⟩; exact ⟨d, hd, rfl⟩
  · rintro ⟨d, hd, rfl⟩; exact ⟨d, ⟨_, rfl, hd⟩, rfl⟩

/-- The free circles related by a dressed step. -/
theorem stepRel_circle_iff (μ : DressedStep X Y) (k : Fin X.numFreeCircles)
    (l : Fin Y.numFreeCircles) : μ.stepRel.circle k l ↔
      ∃ j, μ.step.stepRel.circle (μ.pre.circle k) j ∧ μ.post.circle j = l := by
  constructor
  · rintro ⟨j, ⟨k', rfl, hj⟩, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, ⟨_, rfl, hj⟩, rfl⟩

/-- The free circles and slots related by a dressed step. -/
theorem stepRel_circleSlot_iff (μ : DressedStep X Y) (k : Fin X.numFreeCircles)
    (y : Fin Y.numCrossings × Fin 4) : μ.stepRel.circleSlot k y ↔
      ∃ d, μ.step.stepRel.circleSlot (μ.pre.circle k) (d, y.2) ∧ μ.post.crossing d = y.1 := by
  constructor
  · rintro (⟨j, -, h⟩ | ⟨d, h, hy⟩)
    · exact h.elim
    · rcases h with ⟨k', rfl, hd⟩ | ⟨d', h, -⟩
      · exact ⟨d, hd, hy.symm⟩
      · exact h.elim
  · rintro ⟨d, hd, hy⟩
    exact .inr ⟨d, .inl ⟨_, rfl, hd⟩, hy.symm⟩

/-- Dressed steps under one step between codes have the same relations. -/
theorem Underlies.stepRel_eq {P Q : Σ P : Diagram.PD, P.Orientation}
    {μ ν : DressedStep (P.1.toLinkDiagram P.2) (Q.1.toLinkDiagram Q.2)} {s : Knot.MovieStep P Q}
    (hμ : μ.Underlies s) (hν : ν.Underlies s) : μ.stepRel = ν.stepRel := by
  obtain ⟨-, hd, hl, hld, hdl⟩ := hμ
  obtain ⟨-, hd', hl', hld', hdl'⟩ := hν
  have hc : μ.stepRel.crossing = ν.stepRel.crossing := funext fun c => funext fun e => propext
    (by simpa using (hd (c, 0) (e, 0)).symm.trans (hd' (c, 0) (e, 0)))
  have hk : μ.stepRel.circle = ν.stepRel.circle :=
    funext fun k => funext fun l => propext ((hl k l).symm.trans (hl' k l))
  have hks : μ.stepRel.circleSlot = ν.stepRel.circleSlot :=
    funext fun k => funext fun y => propext ((hld k y).symm.trans (hld' k y))
  have hsk : μ.stepRel.slotCircle = ν.stepRel.slotCircle :=
    funext fun x => funext fun l => propext ((hdl x l).symm.trans (hdl' x l))
  revert hc hk hks hsk
  rcases μ.stepRel with ⟨a, b, c, d⟩
  rcases ν.stepRel with ⟨a', b', c', d'⟩
  rintro rfl rfl rfl rfl
  rfl

end DressedStep

namespace ReidemeisterOneData

variable {D D' E E' : LinkDiagram} (M : ReidemeisterOneData D D') (N : ReidemeisterOneData E E')
  {pre : X.Relabelling D} {post : D'.Relabelling Y} {pre' : X.Relabelling E}
  {post' : E'.Relabelling Y}
  (h : DressedStep.stepRel ⟨D, D', pre, .move (.one M), post⟩ =
    DressedStep.stepRel ⟨E, E', pre', .move (.one N), post'⟩)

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

include h in
/-- The two readings add one crossing. -/
theorem crossing_reading : post'.crossing N.crossing = post.crossing M.crossing := by
  by_contra hne
  have hr : ∀ d, d ≠ M.crossing → ∃ c, M.old c = d := by
    intro d hd
    refine ⟨⟨d.val, ?_⟩, Fin.ext rfl⟩
    have h₁ := d.isLt
    have h₂ : d.val ≠ D.numCrossings := fun e => hd (Fin.ext (by simp [crossing, e]))
    have h₃ := M.numCrossings_eq
    omega
  obtain ⟨c, hc⟩ := hr (post.crossing.symm (post'.crossing N.crossing)) fun e =>
    hne ((post.crossing.apply_symm_apply _).symm.trans (congrArg post.crossing e))
  obtain ⟨c, rfl⟩ := pre.crossing.surjective c
  have := M.old_reading N h c
  rw [hc, Equiv.apply_symm_apply] at this
  have e := congrArg Fin.val (post'.crossing.injective this)
  simp [old, crossing] at e
  omega

include h in
/-- The monogons of the two readings are one, or the two lobes of a crossing with two monogons. -/
theorem slot_reading : N.s = M.s ∨ N.s = M.s + 2 := by
  have hM : Y.edge (post.crossing M.crossing, M.s) = (post.crossing M.crossing, M.s + 1) := by
    have e := post.edge_eq (M.crossing, M.s)
    have k : D'.edge (M.crossing, M.s) = (M.crossing, M.s + 1) := M.isKink
    rw [k] at e
    exact e.symm
  have hN : Y.edge (post.crossing M.crossing, N.s) = (post.crossing M.crossing, N.s + 1) := by
    have e := post'.edge_eq (N.crossing, N.s)
    have k : E'.edge (N.crossing, N.s) = (N.crossing, N.s + 1) := N.isKink
    rw [k] at e
    simp only [Prod.map_apply, id, M.crossing_reading N h] at e
    exact e.symm
  have key : ∀ i j : Fin 4, j = i ∨ j = i + 2 ∨ j = i + 1 ∨ j + 1 = i := by decide
  rcases key M.s N.s with e | e | e | e
  · exact .inl e
  · exact .inr e
  · have := congrArg Y.edge hM
    rw [Y.edge_edge, ← e, hN] at this
    exact absurd (Prod.ext_iff.1 this).2 (by
      have : ∀ i j : Fin 4, j = i + 1 → i ≠ j + 1 := by decide
      exact this _ _ e)
  · have := congrArg Y.edge hN
    rw [Y.edge_edge, e, hM] at this
    exact absurd (Prod.ext_iff.1 this).2 (by
      have : ∀ i j : Fin 4, j + 1 = i → j ≠ i + 1 := by decide
      exact this _ _ e)

include h in
/-- Readings that take away the same monogon have one footprint. -/
theorem hasFootprint_of_reading (hs : N.s = M.s) :
    (ReidemeisterMove.one N).HasFootprint (.one M) (LinkDiagram.Relabelling.between pre pre')
      (LinkDiagram.Relabelling.betweenSources post post') := by
  have ha : (LinkDiagram.Relabelling.betweenSources post post').crossing N.crossing =
      M.crossing :=
    post.crossing.injective (by simp [M.crossing_reading N h])
  have hside : ∀ {F : LinkDiagram} (e : Fin F.numCrossings × Fin 4)
      (k : F.edge e = (e.1, e.2 + 1)) (x : Fin F.numCrossings × Fin 4),
      (x = e ∨ F.edge x = e) ↔ x = e ∨ x = (e.1, e.2 + 1) := fun {F} e k x =>
    or_congr Iff.rfl ⟨fun hx => by rw [← F.edge_edge x, hx, k],
      fun hx => by rw [hx, ← k, F.edge_edge]⟩
  refine ⟨fun c =>
      by simp [ReidemeisterMove.innerOld], fun c => ?_, fun c _ => ?_, fun k => .inl ?_,
    fun x => by simp [ReidemeisterMove.IsOldSide, ReidemeisterMove.oldSides], fun x => ?_⟩
  · simp only [ReidemeisterMove.innerNew, Finset.mem_singleton, ← ha]
    exact (Equiv.apply_eq_iff_eq _).symm
  · obtain ⟨c, rfl⟩ := pre'.crossing.surjective c
    refine post.crossing.injective ?_
    simp [ReidemeisterMove.outerCrossing, M.old_reading N h c]
  · obtain ⟨k, rfl⟩ := pre'.circle.surjective k
    simp only [ReidemeisterMove.circlePoint, LinkDiagram.Relabelling.circle_between]
    have hkey : ∀ j, kinkPoint (D' := E'.toUnorientedDiagram) N.crossing N.s (pre'.circle k) =
          .inr j →
        ∃ i, kinkPoint (D' := D'.toUnorientedDiagram) M.crossing M.s (pre.circle k) = .inr i ∧
          post.circle i = post'.circle j := fun j hj => by
      have := congrFun (congrFun (congrArg StepRel.circle h) k) (post'.circle j)
      rw [DressedStep.stepRel_circle_iff, DressedStep.stepRel_circle_iff] at this
      exact this.mpr ⟨j, hj, rfl⟩
    have hkey' : ∀ i, kinkPoint (D' := D'.toUnorientedDiagram) M.crossing M.s (pre.circle k) =
          .inr i →
        ∃ j, kinkPoint (D' := E'.toUnorientedDiagram) N.crossing N.s (pre'.circle k) = .inr j :=
      fun i hi => by
        have := congrFun (congrFun (congrArg StepRel.circle h) k) (post.circle i)
        rw [DressedStep.stepRel_circle_iff, DressedStep.stepRel_circle_iff] at this
        obtain ⟨j, hj, -⟩ := this.mp ⟨i, hi, rfl⟩
        exact ⟨j, hj⟩
    by_cases hk : (pre'.circle k : ℕ) < E'.numFreeCircles
    · have e : kinkPoint (D' := E'.toUnorientedDiagram) N.crossing N.s (pre'.circle k) =
          .inr ⟨_, hk⟩ := dif_pos hk
      obtain ⟨i, hi, he⟩ := hkey _ e
      rw [e, hi]
      refine congrArg Sum.inr (post.circle.injective ?_)
      rw [he]
      exact LinkDiagram.Relabelling.circle_betweenSources _ _ _
    · have e : kinkPoint (D' := E'.toUnorientedDiagram) N.crossing N.s (pre'.circle k) =
          .inl (E'.opposite (N.crossing, N.s)) := dif_neg hk
      by_cases hk' : (pre.circle k : ℕ) < D'.numFreeCircles
      · obtain ⟨j, hj⟩ := hkey' ⟨_, hk'⟩ (dif_pos hk')
        rw [e] at hj
        exact absurd hj Sum.inl_ne_inr
      · rw [e, show kinkPoint (D' := D'.toUnorientedDiagram) M.crossing M.s (pre.circle k) =
          .inl (D'.opposite (M.crossing, M.s)) from dif_neg hk']
        exact congrArg Sum.inl (Prod.ext ha (by simp [UnorientedDiagram.opposite, hs]))
  · simp only [ReidemeisterMove.IsNewSide, ReidemeisterMove.newSides, List.mem_singleton]
    rw [hside (N.crossing, N.s) N.isKink, hside (M.crossing, M.s) M.isKink, hs]
    have hx : ∀ t, x = (N.crossing, t) ↔
        Prod.map (LinkDiagram.Relabelling.betweenSources post post').crossing id x =
          (M.crossing, t) := fun t => by
      refine ⟨fun e => by rw [e]; exact Prod.ext ha rfl, fun e => ?_⟩
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      exact Prod.ext ((Equiv.injective _) (e₁.trans ha.symm)) e₂
    exact or_congr (hx _) (hx _)

end ReidemeisterOneData

end LinkHomology

end Canon

end
