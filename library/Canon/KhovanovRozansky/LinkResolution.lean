import Canon.KhovanovRozansky.ClosedGraph
import Canon.Diagram.Circle
import Canon.Lemmas.KhovanovRozansky.ResolutionPlanar

/-!
# The resolutions of an oriented link diagram

Khovanov and Rozansky replace every crossing of an oriented link diagram by one of two planar
pieces: the oriented resolution `Γ⁰`, two arcs, or the resolution `Γ¹`, a wide edge.  Each such
choice at all the crossings gives a closed marked graph, with one mark on every arc of the
diagram.

## Main definitions

* `KhovanovRozansky.resolution`: the resolution of an oriented link diagram chosen by a function
  on its crossings, as a closed marked graph.

The graph is planar because the diagram is: this is `KhovanovRozansky.isPlanar_of_code`.
-/

namespace KhovanovRozansky

section resolution

variable (D : Diagram.PD) (o : D.Orientation)

/-- The first, in the counterclockwise order, of the two ends at which the strands leave the
crossing `c` of an oriented link diagram. -/
def linkOutIndex (c : D.Crossing) : ZMod 4 :=
  if o.out (c, 0) then (if o.out (c, 1) then 0 else 3) else (if o.out (c, 1) then 1 else 2)

/-- The strands leave a crossing at the end `linkOutIndex` and at the next one. -/
theorem out_iff_linkOutIndex (c : D.Crossing) (i : ZMod 4) :
    o.out (c, i) = true ↔ i = linkOutIndex D o c + 1 ∨ i = linkOutIndex D o c := by
  have h2 : o.out (c, 2) = !o.out (c, 0) := o.out_opp (c, 0)
  have h3 : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  unfold linkOutIndex
  rcases hi with rfl | rfl | rfl | rfl <;> cases h0 : o.out (c, 0) <;> cases h1 : o.out (c, 1) <;>
    simp [h0, h1, h2, h3] <;> decide

/-- The strands arrive at a crossing at the two ends opposite to those where they leave. -/
theorem out_eq_false_iff_linkOutIndex (c : D.Crossing) (i : ZMod 4) :
    o.out (c, i) = false ↔ i = linkOutIndex D o c + 2 ∨ i = linkOutIndex D o c + 3 := by
  have h : o.out (c, i + 2) = !o.out (c, i) := o.out_opp (c, i)
  have h' : o.out (c, i) = false ↔ o.out (c, i + 2) = true := by
    rw [h]
    cases o.out (c, i) <;> simp
  rw [h', out_iff_linkOutIndex D o c (i + 2)]
  generalize linkOutIndex D o c = r
  clear h h'
  revert i r
  decide

/-- The arcs of a link diagram at the ends where the orientation takes the value `b`, two at each
crossing, are pairwise different. -/
theorem nodup_linkArcs_of_out (b : Bool) (i₁ i₂ : D.Crossing → ZMod 4)
    (h : ∀ c i, o.out (c, i) = b ↔ i = i₁ c ∨ i = i₂ c) (hne : ∀ c, i₁ c ≠ i₂ c) :
    ((List.finRange D.numCrossings).flatMap fun c =>
      [Quotient.mk D.edgeSetoid (c, i₁ c), Quotient.mk D.edgeSetoid (c, i₂ c)]).Nodup := by
  have e : ((List.finRange D.numCrossings).flatMap fun c =>
      [Quotient.mk D.edgeSetoid (c, i₁ c), Quotient.mk D.edgeSetoid (c, i₂ c)])
      = ((List.finRange D.numCrossings).flatMap fun c => [(c, i₁ c), (c, i₂ c)]).map
          (Quotient.mk D.edgeSetoid) := by
    rw [List.map_flatMap]
    rfl
  rw [e]
  have hout : ∀ x ∈ (List.finRange D.numCrossings).flatMap fun c => [(c, i₁ c), (c, i₂ c)],
      o.out x = b := by
    intro x hx
    obtain ⟨c, -, hc⟩ := List.mem_flatMap.1 hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact (h c _).2 (Or.inl rfl)
    · exact (h c _).2 (Or.inr rfl)
  refine List.Nodup.map_on ?_ ?_
  · intro x hx y hy hxy
    rcases Quotient.exact hxy with rfl | rfl
    · rfl
    · have := o.out_edge x
      rw [hout _ hx, hout _ hy] at this
      cases b <;> simp at this
  · rw [List.nodup_flatMap]
    refine ⟨fun c _ => ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
        List.nodup_nil, and_true]
      exact fun e => hne c (congrArg Prod.snd e)
    · refine (List.nodup_finRange _).pairwise_of_forall_ne fun a _ c _ hac => ?_
      intro x hxa hxc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxa hxc
      rcases hxa with rfl | rfl <;> rcases hxc with e | e <;> exact hac (congrArg Prod.fst e)

/-- The arcs of a link diagram at the ends where the orientation takes the value `b`, two at each
crossing, are all the arcs. -/
theorem mem_linkArcs_of_out (b : Bool) (i₁ i₂ : D.Crossing → ZMod 4)
    (h : ∀ c i, o.out (c, i) = b ↔ i = i₁ c ∨ i = i₂ c) (m : Quotient D.edgeSetoid) :
    m ∈ (List.finRange D.numCrossings).flatMap fun c =>
      [Quotient.mk D.edgeSetoid (c, i₁ c), Quotient.mk D.edgeSetoid (c, i₂ c)] := by
  induction m using Quotient.inductionOn with
  | _ d =>
    have key : ∀ d : D.Dart, o.out d = b → Quotient.mk D.edgeSetoid d ∈
        (List.finRange D.numCrossings).flatMap fun c =>
          [Quotient.mk D.edgeSetoid (c, i₁ c), Quotient.mk D.edgeSetoid (c, i₂ c)] := by
      rintro ⟨c, i⟩ hd
      refine List.mem_flatMap.2 ⟨c, List.mem_finRange c, ?_⟩
      rcases (h c i).1 hd with rfl | rfl <;> simp
    by_cases hd : o.out d = b
    · exact key d hd
    · have e : Quotient.mk D.edgeSetoid d = Quotient.mk D.edgeSetoid (D.edge d) :=
        Quotient.sound (Or.inr rfl)
      rw [e]
      refine key _ ?_
      rw [o.out_edge]
      revert hd
      cases o.out d <;> cases b <;> simp

/-- The arc of a link diagram that is its `l`-th component without crossings. -/
def loopArc (l : Fin D.loops) : D.Edge :=
  Sum.inr l

/-- The arcs of a link diagram, listed through two ends at each crossing and followed by the
components without crossings. -/
def linkArcList (i₁ i₂ : D.Crossing → ZMod 4) : List D.Edge :=
  ((List.finRange D.numCrossings).flatMap fun c => [D.edgeOf (c, i₁ c), D.edgeOf (c, i₂ c)]) ++
    (List.finRange D.loops).map (loopArc D)

/-- The arcs of a link diagram at the ends where the orientation takes the value `b`, two at each
crossing, with the components without crossings, are pairwise different. -/
theorem nodup_linkArcList (b : Bool) (i₁ i₂ : D.Crossing → ZMod 4)
    (h : ∀ c i, o.out (c, i) = b ↔ i = i₁ c ∨ i = i₂ c) (hne : ∀ c, i₁ c ≠ i₂ c) :
    (linkArcList D i₁ i₂).Nodup := by
  have e : ((List.finRange D.numCrossings).flatMap fun c =>
      [D.edgeOf (c, i₁ c), D.edgeOf (c, i₂ c)])
      = ((List.finRange D.numCrossings).flatMap fun c =>
          [Quotient.mk D.edgeSetoid (c, i₁ c), Quotient.mk D.edgeSetoid (c, i₂ c)]).map
            fun q => (Sum.inl q : D.Edge) := by
    rw [List.map_flatMap]
    rfl
  refine List.Nodup.append ?_ ((List.nodup_finRange _).map fun _ _ h => Sum.inr.inj h) ?_
  · rw [e]
    exact (nodup_linkArcs_of_out D o b i₁ i₂ h hne).map fun _ _ h => Sum.inl.inj h
  · intro x hx hx'
    rw [e] at hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨r, -, hr⟩ := List.mem_map.1 hx'
    exact Sum.inr_ne_inl hr

/-- The arcs of a link diagram at the ends where the orientation takes the value `b`, two at each
crossing, with the components without crossings, are all the arcs. -/
theorem mem_linkArcList (b : Bool) (i₁ i₂ : D.Crossing → ZMod 4)
    (h : ∀ c i, o.out (c, i) = b ↔ i = i₁ c ∨ i = i₂ c) (m : D.Edge) :
    m ∈ linkArcList D i₁ i₂ := by
  have e : ((List.finRange D.numCrossings).flatMap fun c =>
      [D.edgeOf (c, i₁ c), D.edgeOf (c, i₂ c)])
      = ((List.finRange D.numCrossings).flatMap fun c =>
          [Quotient.mk D.edgeSetoid (c, i₁ c), Quotient.mk D.edgeSetoid (c, i₂ c)]).map
            fun q => (Sum.inl q : D.Edge) := by
    rw [List.map_flatMap]
    rfl
  rcases m with q | r
  · refine List.mem_append_left _ ?_
    rw [e]
    exact List.mem_map.2 ⟨q, mem_linkArcs_of_out D o b i₁ i₂ h q, rfl⟩
  · exact List.mem_append_right _ (List.mem_map.2 ⟨r, List.mem_finRange r, rfl⟩)

/-- The marks `x₁`, `x₂`, `x₃`, `x₄` around a crossing of an oriented link diagram with one mark
on every arc: `x₁` and `x₂` are the marks on the arcs along which the strands leave the crossing,
`x₃` and `x₄` those on the arcs along which they arrive, with `x₁` and `x₄` on the left and `x₂`
and `x₃` on the right for an observer who looks along the strands. -/
def resolutionMarks (c : D.Crossing) : Fin 4 → D.Edge :=
  ![D.edgeOf (c, linkOutIndex D o c + 1), D.edgeOf (c, linkOutIndex D o c),
    D.edgeOf (c, linkOutIndex D o c + 3), D.edgeOf (c, linkOutIndex D o c + 2)]

/-- The wide edges of a resolution: one at each crossing where `s` is true. -/
def resolutionWide (s : Fin D.numCrossings → Bool) : List (Fin 4 → D.Edge) :=
  ((List.finRange D.numCrossings).filter s).map (resolutionMarks D o)

/-- The arcs of a resolution: an arc from `x₄` to `x₁` and an arc from `x₃` to `x₂` at each
crossing where `s` is false, and an arc from its mark to itself for each component without
crossings. -/
def resolutionArcs (s : Fin D.numCrossings → Bool) : List (D.Edge × D.Edge) :=
  (((List.finRange D.numCrossings).filter fun c => !s c).flatMap fun c =>
    [(resolutionMarks D o c 0, resolutionMarks D o c 3),
      (resolutionMarks D o c 1, resolutionMarks D o c 2)]) ++
  (List.finRange D.loops).map fun l => (loopArc D l, loopArc D l)

/-- The pieces of a resolution end at the marks on the arcs along which strands leave crossings,
and at the marks of the components without crossings. -/
theorem perm_headMarks_resolution (s : Fin D.numCrossings → Bool) :
    (headMarks (resolutionWide D o s) (resolutionArcs D o s)).Perm
      (linkArcList D (fun c => linkOutIndex D o c + 1) (linkOutIndex D o)) := by
  have e : headMarks (resolutionWide D o s) (resolutionArcs D o s)
      = ((((List.finRange D.numCrossings).filter s) ++
          ((List.finRange D.numCrossings).filter fun c => !s c)).flatMap fun c =>
            [D.edgeOf (c, linkOutIndex D o c + 1), D.edgeOf (c, linkOutIndex D o c)]) ++
          (List.finRange D.loops).map (loopArc D) := by
    rw [headMarks, resolutionWide, resolutionArcs, List.flatMap_map, List.map_append,
      List.map_flatMap, List.map_map, ← List.append_assoc, List.flatMap_append]
    rfl
  rw [e]
  exact ((List.filter_append_perm s _).flatMap_right _).append_right _

/-- The pieces of a resolution start at the marks on the arcs along which strands arrive at
crossings, and at the marks of the components without crossings. -/
theorem perm_tailMarks_resolution (s : Fin D.numCrossings → Bool) :
    (tailMarks (resolutionWide D o s) (resolutionArcs D o s)).Perm
      (linkArcList D (fun c => linkOutIndex D o c + 2) (fun c => linkOutIndex D o c + 3)) := by
  have e : tailMarks (resolutionWide D o s) (resolutionArcs D o s)
      = ((((List.finRange D.numCrossings).filter s) ++
          ((List.finRange D.numCrossings).filter fun c => !s c)).flatMap fun c =>
            [D.edgeOf (c, linkOutIndex D o c + 2), D.edgeOf (c, linkOutIndex D o c + 3)]) ++
          (List.finRange D.loops).map (loopArc D) := by
    rw [tailMarks, resolutionWide, resolutionArcs, List.flatMap_map, List.map_append,
      List.map_flatMap, List.map_map, ← List.append_assoc, List.flatMap_append]
    rfl
  rw [e]
  exact ((List.filter_append_perm s _).flatMap_right _).append_right _

/-- The wide edges and arcs of a resolution of an oriented link diagram are those of a planar
graph, the diagram being planar. -/
theorem isPlanar_resolution (s : Fin D.numCrossings → Bool) :
    IsPlanar (resolutionWide D o s) (resolutionArcs D o s) := by
  refine isPlanar_of_code (r := linkOutIndex D o) (s := s) o (out_iff_linkOutIndex D o)
    (fun t => ?_) (fun c hc => ?_) (fun p hp => ?_) ?_
  · rw [resolutionWide, List.mem_map]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨c, (List.mem_filter.1 hc).2, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨c, List.mem_filter.2 ⟨List.mem_finRange c, hc⟩, rfl⟩
  · have hmem : ∀ p ∈ [(resolutionMarks D o c 0, resolutionMarks D o c 3),
        (resolutionMarks D o c 1, resolutionMarks D o c 2)], p ∈ resolutionArcs D o s :=
      fun p hp => List.mem_append_left _ (List.mem_flatMap.2
        ⟨c, List.mem_filter.2 ⟨List.mem_finRange c, by simp [hc]⟩, hp⟩)
    exact ⟨hmem _ (List.mem_cons_self ..), hmem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩
  · rcases List.mem_append.1 hp with h | h
    · obtain ⟨c, hc, hpc⟩ := List.mem_flatMap.1 h
      refine Or.inl ⟨c, by simpa using (List.mem_filter.1 hc).2, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
      exact hpc
    · obtain ⟨l, -, rfl⟩ := List.mem_map.1 h
      exact Or.inr ⟨l, rfl⟩
  · rw [resolutionWide, List.length_map, ← List.toFinset_card_of_nodup
      ((List.nodup_finRange _).filter _), List.toFinset_filter, List.toFinset_finRange]

/-- The resolution of an oriented link diagram `D` chosen by `s`, as a closed marked graph: there
is one mark on every arc of `D`, the components without crossings included; a crossing `c` with
`s c` false is replaced by its oriented resolution `Γ⁰`, two arcs that join the strands arriving
at the crossing to the strands leaving it on the same side, and a crossing `c` with `s c` true by
the resolution `Γ¹`, a wide edge.

See more: khovanov-rozansky-matrix-factorizations-i p.10
See more: khovanov-rozansky-matrix-factorizations-i p.9
Convention: the marks are the arcs of the diagram, one mark on each, so that a component without crossings is a circle with one mark. -/
def resolution (s : Fin D.numCrossings → Bool) : ClosedGraph D.Edge :=
  ClosedGraph.mk (resolutionWide D o s) (resolutionArcs D o s) 0
    ((perm_headMarks_resolution D o s).nodup_iff.2
      (nodup_linkArcList D o true _ _ (out_iff_linkOutIndex D o) fun c => by
        generalize linkOutIndex D o c = r
        revert r
        decide))
    (fun m => (perm_headMarks_resolution D o s).mem_iff.2
      (mem_linkArcList D o true _ _ (out_iff_linkOutIndex D o) m))
    ((perm_tailMarks_resolution D o s).nodup_iff.2
      (nodup_linkArcList D o false _ _ (out_eq_false_iff_linkOutIndex D o) fun c => by
        generalize linkOutIndex D o c = r
        revert r
        decide))
    (fun m => (perm_tailMarks_resolution D o s).mem_iff.2
      (mem_linkArcList D o false _ _ (out_eq_false_iff_linkOutIndex D o) m))
    (isPlanar_resolution D o s)

end resolution

end KhovanovRozansky
