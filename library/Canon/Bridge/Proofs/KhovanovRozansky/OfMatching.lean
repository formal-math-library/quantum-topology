import Canon.Bridge.Proofs.KhovanovRozansky.MarkedChains
import Canon.KhovanovRozansky.CobordismMap

/-!
# Matchings of translated diagrams as matchings of the diagrams

Every marking of a translated code is the translation of a marking of the code, and a matching of
two translated marked diagrams is a matching of the marked diagrams outside a disc.

## Main definitions

* `Canon.Bridge.KhovanovRozansky.ofLinkMarking`: the marking of the code.
* `Canon.Bridge.KhovanovRozansky.discMatching`: the matching of the marked diagrams.
-/

noncomputable section

namespace Canon.Bridge.KhovanovRozansky

open Canon.LinkHomology.KhovanovRozansky (LinkMarking DiagramEdge)
open _root_.KhovanovRozansky (Marking linkOrientation DiscMatching)

variable {D : Diagram.PD} (o : D.Orientation)

/-- The edge of the translated code through a dart. -/
def edgeAt (d : (TangleB.PD.ofLinkCode D).Dart) :
    DiagramEdge (VirtualTangleDiagram.ofLinkDiagram (D.toLinkDiagram o)) :=
  (edgeDartEquiv o).symm
    (if h : (linkOrientation D o).out d = true then ⟨d, h⟩
    else ⟨(TangleB.PD.ofLinkCode D).edge d, by
      rw [(linkOrientation D o).out_edge]; simpa using h⟩)

theorem edgeAt_edge (d : (TangleB.PD.ofLinkCode D).Dart) :
    edgeAt o ((TangleB.PD.ofLinkCode D).edge d) = edgeAt o d := by
  have h := (linkOrientation D o).out_edge d
  unfold edgeAt
  by_cases hd : (linkOrientation D o).out d = true
  · rw [dif_neg (by rw [h, hd]; decide), dif_pos hd]
    exact congrArg _ (Subtype.ext ((TangleB.PD.ofLinkCode D).edge_edge d))
  · rw [dif_pos (by rw [h]; simpa using hd), dif_neg hd]

theorem edgeAt_sourceDart
    (x : DiagramEdge (VirtualTangleDiagram.ofLinkDiagram (D.toLinkDiagram o))) :
    edgeAt o (sourceDart o x).1 = x := by
  rw [edgeAt, dif_pos (sourceDart o x).2]
  exact (edgeDartEquiv o).symm_apply_apply x

/-- The marking of the code: the same numbers of marks. -/
def ofLinkMarking (μ : LinkMarking (D.toLinkDiagram o)) :
    Marking (TangleB.PD.ofLinkCode D) where
  marks d := μ.edgeMarks (edgeAt o d)
  marks_edge d := congrArg μ.edgeMarks (edgeAt_edge o d)
  loopMarks := μ.circleMarks
  marks_pos x y _ := by
    obtain ⟨⟨z | i, hz⟩, he⟩ : ∃ e, edgeAt o (Sum.inl x) = e := ⟨_, rfl⟩
    · rw [he]
      cases hw : (VirtualTangleDiagram.ofLinkDiagram (D.toLinkDiagram o)).edge (.inl z) with
      | inl w => exact μ.edgeMarks_pos _ z w rfl hw
      | inr i => exact i.elim0
    · exact i.elim0

/-- Every marking of the translated code is a translation. -/
theorem toLinkMarking_ofLinkMarking (μ : LinkMarking (D.toLinkDiagram o)) :
    toLinkMarking o (ofLinkMarking o μ) = μ := by
  obtain ⟨e, c, h⟩ := μ
  unfold toLinkMarking ofLinkMarking
  congr 1
  exact funext fun x => congrArg e (edgeAt_sourceDart o x)

variable {X Y : Σ P : Diagram.PD, P.Orientation}

/-- The partial bijection of tensor factors of matched crossings and of matched arcs. -/
def positionMatching (m : _root_.KhovanovRozansky.LinkMarking X)
    (m' : _root_.KhovanovRozansky.LinkMarking Y)
    (σ : Fin X.1.numCrossings ≃. Fin Y.1.numCrossings)
    (α : Fin (toLinkMarking X.2 m).arcs.length ≃. Fin (toLinkMarking Y.2 m').arcs.length) :
    m.Position ≃. m'.Position where
  toFun
    | .inl c => (σ c).map .inl
    | .inr (.inl a) => (α (arcEquiv m a)).map fun b => .inr (.inl ((arcEquiv m').symm b))
    | .inr (.inr _) => none
  invFun
    | .inl c => (σ.symm c).map .inl
    | .inr (.inl a) =>
      (α.symm (arcEquiv m' a)).map fun b => .inr (.inl ((arcEquiv m).symm b))
    | .inr (.inr _) => none
  inv
    | .inl c, .inl c' => by
      simp only [Option.map_eq_some_iff, Sum.inl.injEq, exists_eq_right]
      exact σ.eq_some_iff
    | .inl c, .inr (.inl a') => by simp
    | .inl c, .inr (.inr k') => by simp
    | .inr (.inl a), .inl c' => by simp
    | .inr (.inl a), .inr (.inl a') => by
      simp only [Option.map_eq_some_iff, Sum.inr.injEq, Sum.inl.injEq, Equiv.symm_apply_eq,
        exists_eq_right]
      exact α.eq_some_iff
    | .inr (.inl a), .inr (.inr k') => by simp
    | .inr (.inr k), .inl c' => by simp
    | .inr (.inr k), .inr (.inl a') => by simp
    | .inr (.inr k), .inr (.inr k') => by simp

/-- The matching of marks of the code. -/
def markMatching (m : _root_.KhovanovRozansky.LinkMarking X)
    (m' : _root_.KhovanovRozansky.LinkMarking Y)
    (τ : (toLinkMarking X.2 m).InternalMark ≃. (toLinkMarking Y.2 m').InternalMark) :
    m.MarkVar ≃. m'.MarkVar :=
  ((internalMarkEquiv X.2 m).symm.toPEquiv.trans τ).trans (internalMarkEquiv Y.2 m').toPEquiv

/-- The matching of the marked diagrams that a matching of the translated ones gives. -/
def discMatching (m : _root_.KhovanovRozansky.LinkMarking X)
    (m' : _root_.KhovanovRozansky.LinkMarking Y)
    (σ : Fin X.1.numCrossings ≃. Fin Y.1.numCrossings)
    (τ : (toLinkMarking X.2 m).InternalMark ≃. (toLinkMarking Y.2 m').InternalMark)
    (α : Fin (toLinkMarking X.2 m).arcs.length ≃. Fin (toLinkMarking Y.2 m').arcs.length) :
    DiscMatching X Y :=
  ⟨m, m', positionMatching m m' σ α, markMatching m m' τ⟩

variable {m : _root_.KhovanovRozansky.LinkMarking X} {m' : _root_.KhovanovRozansky.LinkMarking Y}
  {σ : Fin X.1.numCrossings ≃. Fin Y.1.numCrossings}
  {α : Fin (toLinkMarking X.2 m).arcs.length ≃. Fin (toLinkMarking Y.2 m').arcs.length}

theorem mem_positionMatching_crossing {c : X.1.Crossing} {r' : m'.Position} :
    r' ∈ positionMatching m m' σ α (.inl c) ↔ ∃ c', c' ∈ σ c ∧ Sum.inl c' = r' :=
  Option.mem_map

theorem positionMatching_crossing_eq_none {c : X.1.Crossing} :
    positionMatching m m' σ α (.inl c) = none ↔ σ c = none :=
  Option.map_eq_none_iff

theorem mem_positionMatching_arc {a : Fin m.linkArcs.length} {r' : m'.Position} :
    r' ∈ positionMatching m m' σ α (.inr (.inl a)) ↔
      ∃ b, b ∈ α (arcEquiv m a) ∧ Sum.inr (Sum.inl ((arcEquiv m').symm b)) = r' :=
  Option.mem_map

theorem positionMatching_arc_eq_none {a : Fin m.linkArcs.length} :
    positionMatching m m' σ α (.inr (.inl a)) = none ↔ α (arcEquiv m a) = none :=
  Option.map_eq_none_iff

theorem symm_positionMatching_crossing_eq_none {c : Y.1.Crossing} :
    (positionMatching m m' σ α).symm (.inl c) = none ↔ σ.symm c = none :=
  Option.map_eq_none_iff

theorem symm_positionMatching_arc_eq_none {a : Fin m'.linkArcs.length} :
    (positionMatching m m' σ α).symm (.inr (.inl a)) = none ↔
      α.symm (arcEquiv m' a) = none :=
  Option.map_eq_none_iff

theorem mem_markMatching
    {τ : (toLinkMarking X.2 m).InternalMark ≃. (toLinkMarking Y.2 m').InternalMark}
    {x : m.MarkVar} {x' : m'.MarkVar} :
    x' ∈ markMatching m m' τ x ↔
      (internalMarkEquiv Y.2 m').symm x' ∈ τ ((internalMarkEquiv X.2 m).symm x) := by
  constructor
  · intro h
    obtain ⟨u, hu, hu'⟩ := (PEquiv.mem_trans _ _ _ _).1 h
    obtain ⟨w, hw, hwu⟩ := (PEquiv.mem_trans _ _ _ _).1 hu
    obtain rfl : (internalMarkEquiv X.2 m).symm x = w := Option.some.inj hw
    obtain rfl : internalMarkEquiv Y.2 m' u = x' := Option.some.inj hu'
    rwa [Equiv.symm_apply_apply]
  · exact fun h => (PEquiv.mem_trans _ _ _ _).2
      ⟨_, (PEquiv.mem_trans _ _ _ _).2 ⟨_, rfl, h⟩,
        congrArg some ((internalMarkEquiv Y.2 m').apply_symm_apply x')⟩

/-- The matched marks read from the other side. -/
theorem symm_markMatching
    {τ : (toLinkMarking X.2 m).InternalMark ≃. (toLinkMarking Y.2 m').InternalMark} :
    (markMatching m m' τ).symm = markMatching m' m τ.symm :=
  PEquiv.ext fun x' => Option.ext fun x => by
    rw [← Option.mem_def, ← Option.mem_def, PEquiv.mem_iff_mem, mem_markMatching,
      mem_markMatching, PEquiv.mem_iff_mem]

theorem markMatching_eq_none
    {τ : (toLinkMarking X.2 m).InternalMark ≃. (toLinkMarking Y.2 m').InternalMark}
    {x : m.MarkVar} :
    markMatching m m' τ x = none ↔ τ ((internalMarkEquiv X.2 m).symm x) = none := by
  simp only [Option.eq_none_iff_forall_not_mem, mem_markMatching]
  exact ⟨fun h u hu => h (internalMarkEquiv Y.2 m' u) (by rwa [Equiv.symm_apply_apply]),
    fun h x' => h _⟩

end Canon.Bridge.KhovanovRozansky

end
