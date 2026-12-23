import Canon.Bridge.Proofs.BarNatan.StepData
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.RenumberedDrawing
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.Elementary

/-!
# One piece, several readings of a Reidemeister move

A Reidemeister move is drawn over a set through its crossings there, the sides of its loop, bigon
or triangle, and the correspondence of what is outside.  Two data with the same such footprint,
read through relabellings of the codes, are drawn over the same set, so a piece of a cobordism
swept out by one of them is swept out by the other.

## Main results

* `Canon.LinkHomology.ReidemeisterMove.isDrawnOver_iff_footprint`;
* `Canon.LinkHomology.ReidemeisterMove.IsDrawnOver.transfer`, `.transfer_reversed`;
* `Canon.LinkDiagram.Relabelling.between`, `Canon.LinkDiagram.Relabelling.inverse`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan

namespace ReidemeisterMove

variable {D D' E E' : LinkDiagram}

/-- The crossings before a move that lie where it is made. -/
def innerOld : ReidemeisterMove D D' → Finset (Fin D.numCrossings)
  | .one _ | .two _ => ∅
  | .three M => {M.crossingA, M.crossingB, M.crossingC}
  | .mirrorThree M =>
    let a : Fin D.numCrossings := M.crossingA
    let b : Fin D.numCrossings := M.crossingB
    let c : Fin D.numCrossings := M.crossingC
    {a, b, c}

/-- The crossings after a move that lie where it is made. -/
def innerNew : ReidemeisterMove D D' → Finset (Fin D'.numCrossings)
  | .one M => {M.crossing}
  | .two M => {M.crossingA, M.crossingB}
  | .three M => {M.samePlace M.crossingA, M.samePlace M.crossingB, M.samePlace M.crossingC}
  | .mirrorThree M =>
    let a : Fin D'.numCrossings := M.samePlace M.crossingA
    let b : Fin D'.numCrossings := M.samePlace M.crossingB
    let c : Fin D'.numCrossings := M.samePlace M.crossingC
    {a, b, c}

/-- A crossing outside the move as a crossing after it. -/
def outerCrossing : ReidemeisterMove D D' → Fin D.numCrossings → Fin D'.numCrossings
  | .one M => M.old
  | .two M => M.old
  | .three M => M.samePlace
  | .mirrorThree M => M.samePlace

/-- A point after the move on what a free circle becomes. -/
def circlePoint : ReidemeisterMove D D' → Fin D.numFreeCircles →
    MarkedPoint D'.toUnorientedDiagram
  | .one M => fun k => kinkPoint M.crossing M.s k
  | .two M => M.freeCircle
  | .three M => fun k => .inr (Fin.cast M.numFreeCircles_eq k)
  | .mirrorThree M => fun k => .inr (Fin.cast M.numFreeCircles_eq k)

/-- The slot is at an end of a side before the move. -/
def IsOldSide (m : ReidemeisterMove D D') (x : Fin D.numCrossings × Fin 4) : Prop :=
  x ∈ m.oldSides ∨ D.edge x ∈ m.oldSides

/-- The slot is at an end of a side after the move. -/
def IsNewSide (m : ReidemeisterMove D D') (x : Fin D'.numCrossings × Fin 4) : Prop :=
  x ∈ m.newSides ∨ D'.edge x ∈ m.newSides

variable {L L' : Link} {V : D.Drawing L} {V' : D'.Drawing L'} {U : Set (ℝ × ℝ)}

/-- A move is drawn over a set when the drawings agree outside it and the edges there are exactly
the sides. -/
theorem isDrawnOver_iff_footprint (m : ReidemeisterMove D D') :
    m.IsDrawnOver V V' U ↔
      V.AgreesOutside V' U m.innerOld m.innerNew m.outerCrossing m.circlePoint ∧
        (∀ x, m.IsOldSide x → V.EdgeInside x U) ∧ (∀ x, m.IsNewSide x → V'.EdgeInside x U) ∧
        (∀ x, V.crossingPoint x.1 ∈ U → V.EdgeInside x (closure U) → m.IsOldSide x) ∧
        ∀ x, V'.crossingPoint x.1 ∈ U → V'.EdgeInside x (closure U) → m.IsNewSide x := by
  refine and_congr (by cases m <;> exact Iff.rfl) (and_congr ?_ (and_congr ?_ Iff.rfl))
  · exact ⟨fun h x hx => hx.elim (h x) fun hx => (V.edgeInside_edge x U).1 (h _ hx),
      fun h x hx => h x (.inl hx)⟩
  · exact ⟨fun h x hx => hx.elim (h x) fun hx => (V'.edgeInside_edge x U).1 (h _ hx),
      fun h x hx => h x (.inl hx)⟩

/-- Two moves have one footprint when the relabellings `M`, `M'` carry the crossings and sides of
the second to those of the first, the correspondences outside commute with them, and the points
for the free circles are on the same edges. -/
structure HasFootprint (n : ReidemeisterMove E E') (m : ReidemeisterMove D D')
    (M : E.Relabelling D) (M' : E'.Relabelling D') : Prop where
  /-- The crossings before. -/
  innerOld : ∀ c, c ∈ n.innerOld ↔ M.crossing c ∈ m.innerOld
  /-- The crossings after. -/
  innerNew : ∀ c, c ∈ n.innerNew ↔ M'.crossing c ∈ m.innerNew
  /-- The correspondence of the other crossings. -/
  outer : ∀ c, c ∉ n.innerOld → M'.crossing (n.outerCrossing c) = m.outerCrossing (M.crossing c)
  /-- The free circles. -/
  circle : ∀ k, M'.point (n.circlePoint k) = m.circlePoint (M.circle k) ∨
    ∃ z, M'.point (n.circlePoint k) = .inl z ∧ m.circlePoint (M.circle k) = .inl (D'.edge z)
  /-- The sides before. -/
  oldSide : ∀ x, n.IsOldSide x ↔ m.IsOldSide (Prod.map M.crossing id x)
  /-- The sides after. -/
  newSide : ∀ x, n.IsNewSide x ↔ m.IsNewSide (Prod.map M'.crossing id x)

/-- A move with the footprint of one drawn over a set is drawn over it. -/
theorem IsDrawnOver.transfer {m : ReidemeisterMove D D'} (h : m.IsDrawnOver V V' U)
    {n : ReidemeisterMove E E'} {M : E.Relabelling D} {M' : E'.Relabelling D'}
    (hn : n.HasFootprint m M M') : n.IsDrawnOver (V.pullback M) (V'.pullback M') U := by
  obtain ⟨⟨hout, hin, hin', hcirc, himg⟩, hold, hnew, hold', hnew'⟩ :=
    (isDrawnOver_iff_footprint m).1 h
  have hpt : ∀ c, (V.pullback M).crossingPoint c = V.crossingPoint (M.crossing c) := fun _ => rfl
  have hpt' : ∀ c, (V'.pullback M').crossingPoint c = V'.crossingPoint (M'.crossing c) :=
    fun _ => rfl
  refine (isDrawnOver_iff_footprint n).2
    ⟨⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, fun k => ?_, himg⟩, fun x hx => ?_,
      fun x hx => ?_, fun x hx hx' => ?_, fun x hx hx' => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hout _ fun e => hc ((hn.innerOld c).2 e)
    refine ⟨fun e => h₁ (hn.outer c hc ▸ (hn.innerNew _).1 e), by rwa [hpt], ?_⟩
    rw [hpt, hpt', hn.outer c hc]
    exact h₃
  · rw [hpt]; exact hin _ ((hn.innerOld c).1 hc)
  · rw [hpt']; exact hin' _ ((hn.innerNew c).1 hc)
  · obtain ⟨p, p', hp, hp', hU, he⟩ := hcirc (M.circle k)
    refine ⟨p, p', (V.liesOn_pullback M _ p).2 hp, (V'.liesOn_pullback M' _ p').2 ?_, hU, he⟩
    rcases hn.circle k with e | ⟨z, e, e'⟩
    · rwa [e]
    · rw [e]
      have := V'.liesOn_edge (e' ▸ hp')
      rwa [D'.edge_edge] at this
  · exact (V.edgeInside_pullback M x U).2 (hold _ ((hn.oldSide x).1 hx))
  · exact (V'.edgeInside_pullback M' x U).2 (hnew _ ((hn.newSide x).1 hx))
  · rw [hpt] at hx
    exact (hn.oldSide x).2 (hold' _ hx ((V.edgeInside_pullback M x _).1 hx'))
  · rw [hpt'] at hx
    exact (hn.newSide x).2 (hnew' _ hx ((V'.edgeInside_pullback M' x _).1 hx'))

/-- The second move, read backwards, has the footprint of the first: for the slide of a triangle,
which creates no crossing and no free circle. -/
structure HasReversedFootprint (n : ReidemeisterMove E E') (m : ReidemeisterMove D D')
    (M : E.Relabelling D') (M' : E'.Relabelling D) : Prop where
  /-- The crossings before. -/
  innerOld : ∀ c, c ∈ n.innerOld ↔ M.crossing c ∈ m.innerNew
  /-- The crossings after. -/
  innerNew : ∀ c, c ∈ n.innerNew ↔ M'.crossing c ∈ m.innerOld
  /-- The correspondence of the other crossings. -/
  outer : ∀ c, c ∉ n.innerOld → M'.crossing (n.outerCrossing c) ∉ m.innerOld ∧
    m.outerCrossing (M'.crossing (n.outerCrossing c)) = M.crossing c
  /-- The free circles. -/
  circle : ∀ k, ∃ j, n.circlePoint k = .inr j ∧
    m.circlePoint (M'.circle j) = .inr (M.circle k)
  /-- The sides before. -/
  oldSide : ∀ x, n.IsOldSide x ↔ m.IsNewSide (Prod.map M.crossing id x)
  /-- The sides after. -/
  newSide : ∀ x, n.IsNewSide x ↔ m.IsOldSide (Prod.map M'.crossing id x)

/-- The points of one link that do not lie over a set are those of the other. -/
theorem shadow_notMem_of_curve_eq {p : Fin L.numComponents × ℝ}
    {p' : Fin L'.numComponents × ℝ} (he : L.curve p.1 p.2 = L'.curve p'.1 p'.2)
    (hU : L.shadow p.1 p.2 ∉ U) : L'.shadow p'.1 p'.2 ∉ U := by
  simpa [Link.shadow, he] using hU

/-- A move with the reversed footprint of one drawn over a set is drawn over it backwards. -/
theorem IsDrawnOver.transfer_reversed {m : ReidemeisterMove D D'} (h : m.IsDrawnOver V V' U)
    {n : ReidemeisterMove E E'} {M : E.Relabelling D'} {M' : E'.Relabelling D}
    (hn : n.HasReversedFootprint m M M') :
    n.IsDrawnOver (V'.pullback M) (V.pullback M') U := by
  obtain ⟨⟨hout, hin, hin', hcirc, himg⟩, hold, hnew, hold', hnew'⟩ :=
    (isDrawnOver_iff_footprint m).1 h
  have hpt : ∀ c, (V'.pullback M).crossingPoint c = V'.crossingPoint (M.crossing c) :=
    fun _ => rfl
  have hpt' : ∀ c, (V.pullback M').crossingPoint c = V.crossingPoint (M'.crossing c) :=
    fun _ => rfl
  refine (isDrawnOver_iff_footprint n).2
    ⟨⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, fun k => ?_, himg.symm⟩, fun x hx => ?_,
      fun x hx => ?_, fun x hx hx' => ?_, fun x hx hx' => ?_⟩
  · obtain ⟨h₀, h₁⟩ := hn.outer c hc
    obtain ⟨-, h₂, h₃⟩ := hout _ h₀
    rw [h₁] at h₃
    exact ⟨fun e => h₀ ((hn.innerNew _).1 e), by rw [hpt, h₃]; exact h₂,
      by rw [hpt, hpt', h₃]⟩
  · rw [hpt]; exact hin' _ ((hn.innerOld c).1 hc)
  · rw [hpt']; exact hin _ ((hn.innerNew c).1 hc)
  · obtain ⟨j, hj, hj'⟩ := hn.circle k
    obtain ⟨p, p', hp, hp', hU, he⟩ := hcirc (M'.circle j)
    rw [hj'] at hp'
    refine ⟨p', p, (V'.liesOn_pullback M _ p').2 hp', ?_, shadow_notMem_of_curve_eq he hU,
      he.symm⟩
    rw [hj]
    exact (V.liesOn_pullback M' _ p).2 hp
  · exact (V'.edgeInside_pullback M x U).2 (hnew _ ((hn.oldSide x).1 hx))
  · exact (V.edgeInside_pullback M' x U).2 (hold _ ((hn.newSide x).1 hx))
  · rw [hpt] at hx
    exact (hn.oldSide x).2 (hnew' _ hx ((V'.edgeInside_pullback M x _).1 hx'))
  · rw [hpt'] at hx
    exact (hn.newSide x).2 (hold' _ hx ((V.edgeInside_pullback M' x _).1 hx'))

end ReidemeisterMove

end Canon.LinkHomology

namespace Canon.LinkDiagram.Relabelling

variable {P D E : LinkDiagram}

/-- Two relabellings of one code give one between their targets. -/
def between (p : P.Relabelling D) (p' : P.Relabelling E) : E.Relabelling D where
  crossing := p'.crossing.symm.trans p.crossing
  circle := p'.circle.symm.trans p.circle
  isPositive_eq c := by
    simp only [Equiv.trans_apply, p.isPositive_eq]
    rw [← p'.isPositive_eq, Equiv.apply_symm_apply]
  edge_eq x := by
    obtain ⟨y, rfl⟩ : ∃ y, Prod.map p'.crossing id y = x :=
      ⟨Prod.map p'.crossing.symm id x, Prod.ext (p'.crossing.apply_symm_apply x.1) rfl⟩
    rw [← p'.edge_eq]
    have e : ∀ z : Fin P.numCrossings × Fin 4,
        Prod.map (p'.crossing.symm.trans p.crossing) id (Prod.map p'.crossing id z) =
          Prod.map p.crossing id z := fun z => Prod.ext
      (congrArg p.crossing (p'.crossing.symm_apply_apply z.1)) rfl
    rw [e, e, p.edge_eq]

/-- The relabelling backwards. -/
def inverse (M : D.Relabelling E) : E.Relabelling D :=
  between (Canon.LinkHomology.identityRelabelling D) M

@[simp] theorem crossing_inverse (M : D.Relabelling E) (c : Fin E.numCrossings) :
    M.inverse.crossing c = M.crossing.symm c := rfl

@[simp] theorem circle_inverse (M : D.Relabelling E) (k : Fin E.numFreeCircles) :
    M.inverse.circle k = M.circle.symm k := rfl

/-- The points go back along the inverse relabelling. -/
theorem point_inverse_point (M : D.Relabelling E)
    (p : Canon.LinkHomology.MarkedPoint D.toUnorientedDiagram) :
    M.inverse.point (M.point p) = p := by
  rcases p with ⟨k, s⟩ | l
  · exact congrArg (fun z => Sum.inl (z, s)) (M.crossing.symm_apply_apply k)
  · exact congrArg Sum.inr (M.circle.symm_apply_apply l)

/-- The points go forth along the relabelling after going back. -/
theorem point_point_inverse (M : D.Relabelling E)
    (p : Canon.LinkHomology.MarkedPoint E.toUnorientedDiagram) :
    M.point (M.inverse.point p) = p := by
  rcases p with ⟨k, s⟩ | l
  · exact congrArg (fun z => Sum.inl (z, s)) (M.crossing.apply_symm_apply k)
  · exact congrArg Sum.inr (M.circle.apply_symm_apply l)

end Canon.LinkDiagram.Relabelling

end
