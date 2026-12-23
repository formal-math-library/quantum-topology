/-
Putting one Jacobi diagram on strands on top of another.
-/
import Canon.Jacobi.Stack
import Canon.Lemmas.Checks.JacobiDiagrams.SkeletonGraphIso
import Canon.Lemmas.Jacobi.StackLaws
import Canon.Lemmas.Jacobi.Turn

/-!
# Stacking graphs on strands

For a skeleton of intervals with one top and one bottom point each, Chmutov, Duzhin and Mostovoy
multiply tangle Jacobi diagrams by putting one diagram on top of the other: each bottom point of the
first is joined to the top point of the second on the same strand. Here this is done with graphs,
and `Jacobi.TangleSpace.stack` is shown to be the bilinear map that it gives.

## Main definitions

* `Checks.SkeletonGraph.Graph.OnTop G K H`: the graph `H` is `G` put on top of `K`.

## Main statements

* `Checks.SkeletonGraph.Graph.nonempty_onTop_ofTangle`: any two diagrams can be stacked.
* `Checks.SkeletonGraph.Graph.OnTop.nonempty_iso`: the result is unique up to isomorphism.
* `Checks.SkeletonGraph.Graph.stack_of_of_eq_of_onTop`: its class is the product of the classes.

## See more

* S. Chmutov, S. Duzhin, J. Mostovoy, *Introduction to Vassiliev knot invariants*, §5.10.2
-/

namespace Checks.SkeletonGraph.Graph

open Jacobi Jacobi.Diagram CyclicList
open Jacobi.StrandResolution (mem_legs_siteOf siteOf siteOf_eq)

variable {S : Type}

/-- The half-edge `h` is the one at the top point of the strand `s`, for `top = true`, or the one at
its bottom point; strands are oriented downwards. -/
def IsEnd {circle : S → Bool} (G : Graph circle) (s : S) (top : Bool) (h : G.Half) : Prop :=
  G.side h = some (s, top) ∧ {x | G.vertex x = G.vertex h}.ncard = 1

/-- The graph `H` on strands is obtained by putting `G` on top of `K`. At each strand the edge of
`G` that ends at the bottom point and the edge of `K` that starts at the top point are joined to one
edge of `H`, and the two points are gone. -/
structure OnTop (G K H : Graph fun _ : S => false) where
  /-- The half-edges of `H` are those of `G` and of `K`, but for those at the joined points. -/
  onHalf : {h : G.Half // ∀ s, ¬ G.IsEnd s false h} ⊕
    {h : K.Half // ∀ s, ¬ K.IsEnd s true h} ≃ H.Half
  vertex_eq_iff : ∀ x y, H.vertex (onHalf x) = H.vertex (onHalf y) ↔
    Sum.map (fun h => G.vertex h.1) (fun h => K.vertex h.1) x =
      Sum.map (fun h => G.vertex h.1) (fun h => K.vertex h.1) y
  side_onHalf : ∀ x, H.side (onHalf x) = Sum.elim (fun h => G.side h.1) (fun h => K.side h.1) x
  next_upper : ∀ h h', G.next h.1 = h'.1 → H.next (onHalf (Sum.inl h)) = onHalf (Sum.inl h')
  next_lower : ∀ h h', K.next h.1 = h'.1 → H.next (onHalf (Sum.inr h)) = onHalf (Sum.inr h')
  mate_upper : ∀ h h', G.mate h.1 = h'.1 → H.mate (onHalf (Sum.inl h)) = onHalf (Sum.inl h')
  mate_lower : ∀ h h', K.mate h.1 = h'.1 → H.mate (onHalf (Sum.inr h)) = onHalf (Sum.inr h')
  mate_joined : ∀ s h h', G.IsEnd s false (G.mate h.1) → K.IsEnd s true (K.mate h'.1) →
    H.mate (onHalf (Sum.inl h)) = onHalf (Sum.inr h')

/-- The half-edges at the top and bottom points of the graph of a diagram are those of the ends of
its intervals. -/
theorem isEnd_ofTangle [Finite S] {circle : S → Bool} {D : TangleDiagram S} {s : S} {b : Bool}
    {h : TangleHalf circle D} :
    (ofTangle circle D).IsEnd s b h ↔ ∃ hs, h = Sum.inr (Sum.inr ⟨s, hs⟩, b) := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨t, c, rfl⟩ := ncard_eq_one_iff.1 h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
    exact ⟨t.2, rfl⟩
  · rintro ⟨hs, rfl⟩
    exact ⟨rfl, ncard_tangleVertex_inr D _⟩

section Stack

variable (D E : TangleDiagram S)

/-- The strands of a diagram on top, as part of those of the stack. -/
def upPoint : Point (fun _ => false) D → Point (fun _ => false) (D.stack E) :=
  Sum.map Sum.inl id

/-- The strands of the diagram below, as part of those of the stack. -/
def downPoint : Point (fun _ => false) E → Point (fun _ => false) (D.stack E) :=
  Sum.map Sum.inr id

/-- The points of the diagram on top are different points of the stack. -/
theorem upPoint_injective : Function.Injective (upPoint D E) :=
  Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩

/-- The points of the diagram below are different points of the stack. -/
theorem downPoint_injective : Function.Injective (downPoint D E) :=
  Sum.map_injective.2 ⟨Sum.inr_injective, Function.injective_id⟩

/-- The points of the diagram on top stay on their strands. -/
theorem pointSite_upPoint (p : Point (fun _ => false) D) :
    pointSite _ (D.stack E) (upPoint D E p) = pointSite _ D p := by
  rcases p with l | t
  · exact siteOf_eq (List.mem_append_left _ (List.mem_map_of_mem (mem_legs_siteOf D l)))
  · rfl

/-- The points of the diagram below stay on their strands. -/
theorem pointSite_downPoint (p : Point (fun _ => false) E) :
    pointSite _ (D.stack E) (downPoint D E p) = pointSite _ E p := by
  rcases p with l | t
  · exact siteOf_eq (List.mem_append_right _ (List.mem_map_of_mem (mem_legs_siteOf E l)))
  · rfl

/-- The list of a strand consists of its joined ends and the legs on it. -/
theorem ring_eq_cons (s : S) :
    ring (fun _ => false) D s = Sum.inr ⟨s, rfl⟩ :: (D.legs s).map Sum.inl :=
  dif_pos rfl

/-- The list of a strand of the stack consists of its joined ends, the legs of the diagram on top
and the legs of the diagram below. -/
theorem ring_stack (s : S) : ring (fun _ => false) (D.stack E) s =
    (Sum.inr ⟨s, rfl⟩ :: (D.legs s).map Sum.inl).map (upPoint D E) ++
      ((E.legs s).map Sum.inl).map (downPoint D E) := by
  rw [ring_eq_cons, List.map_cons, List.map_map, List.map_map]
  change Sum.inr _ :: ((D.legs s).map Sum.inl ++ (E.legs s).map Sum.inr).map Sum.inl = _
  rw [List.map_append, List.map_map, List.map_map]
  rfl

open Classical in
/-- On a stack the point after one of the diagram on top is the next one of that diagram, or, after
the last one, the first one of the diagram below. -/
theorem succ_upPoint {s : S} {p : Point (fun _ => false) D} (hp : pointSite _ D p = s) :
    succ _ (D.stack E) (upPoint D E p) = if succ _ D p = Sum.inr ⟨s, rfl⟩ then
      downPoint D E (succ _ E (Sum.inr ⟨s, rfl⟩)) else upPoint D E (succ _ D p) := by
  have hD := ring_eq_cons D s
  have hE := ring_eq_cons E s
  have hp' := (mem_ring _).2 hp
  have hnD := ring_nodup (fun _ => false) D s
  have hnE := ring_nodup (fun _ => false) E s
  have hn := ring_nodup (fun _ => false) (D.stack E) s
  rw [hD] at hp' hnD
  rw [hE] at hnE
  rw [ring_stack] at hn
  have h := formPerm_append_left hn (List.mem_map_of_mem hp')
  rw [succ_apply ((pointSite_upPoint D E p).trans hp), succ_apply hp, succ_apply (s := s) rfl,
    ring_stack, hD, hE]
  refine h.trans ?_
  have h1 := formPerm_map_apply (upPoint_injective D E) hnD hp'
  have h2 := formPerm_map_apply (downPoint_injective D E) hnE List.mem_cons_self
  rw [List.map_cons] at h1 h2
  rw [h1]
  exact if_congr (upPoint_injective D E).eq_iff h2 rfl

open Classical in
/-- On a stack the point after a leg of the diagram below is the next one of that diagram. -/
theorem succ_downPoint (m : E.L) :
    succ _ (D.stack E) (downPoint D E (Sum.inl m)) = downPoint D E (succ _ E (Sum.inl m)) := by
  set s := siteOf E m
  have hE := ring_eq_cons E s
  have hm : (Sum.inl m : Point (fun _ => false) E) ∈ (E.legs s).map Sum.inl :=
    List.mem_map_of_mem (mem_legs_siteOf E m)
  have hnE := ring_nodup (fun _ => false) E s
  have hn := ring_nodup (fun _ => false) (D.stack E) s
  rw [hE] at hnE
  rw [ring_stack] at hn
  have h := formPerm_append_right hn (List.mem_map_of_mem hm)
  rw [succ_apply (s := s) (pointSite_downPoint D E (Sum.inl m)), succ_apply (s := s) rfl,
    ring_stack, hE]
  exact h.trans (formPerm_map_apply (downPoint_injective D E) hnE (List.mem_cons_of_mem _ hm))

/-- The half-edges of a diagram on top, as half-edges of the stack. -/
def upHalf : TangleHalf (fun _ => false) D → TangleHalf (fun _ => false) (D.stack E)
  | Sum.inl x => Sum.inl (sumEquiv D.V E.V D.L E.L (Sum.inl x))
  | Sum.inr (p, b) => Sum.inr (upPoint D E p, b)

/-- The half-edges of the diagram below, as half-edges of the stack. -/
def downHalf : TangleHalf (fun _ => false) E → TangleHalf (fun _ => false) (D.stack E)
  | Sum.inl x => Sum.inl (sumEquiv D.V E.V D.L E.L (Sum.inr x))
  | Sum.inr (p, b) => Sum.inr (downPoint D E p, b)

/-- The half-edges of the diagram on top are different half-edges of the stack. -/
theorem upHalf_injective : Function.Injective (upHalf D E) := by
  rintro (x | ⟨p, b⟩) (y | ⟨q, c⟩) h
  · exact congrArg Sum.inl (Sum.inl_injective ((sumEquiv _ _ _ _).injective (Sum.inl_injective h)))
  · cases h
  · cases h
  · obtain ⟨h1, rfl⟩ := Prod.mk.inj (Sum.inr_injective h)
    rw [upPoint_injective D E h1]

/-- The half-edges of the diagram below are different half-edges of the stack. -/
theorem downHalf_injective : Function.Injective (downHalf D E) := by
  rintro (x | ⟨p, b⟩) (y | ⟨q, c⟩) h
  · exact congrArg Sum.inl (Sum.inr_injective ((sumEquiv _ _ _ _).injective (Sum.inl_injective h)))
  · cases h
  · cases h
  · obtain ⟨h1, rfl⟩ := Prod.mk.inj (Sum.inr_injective h)
    rw [downPoint_injective D E h1]

/-- Only the points at the ends of the strands occur twice. -/
theorem exists_of_upHalf_eq_downHalf {h : TangleHalf (fun _ => false) D}
    {h' : TangleHalf (fun _ => false) E} (hh : upHalf D E h = downHalf D E h') :
    ∃ s b, h = Sum.inr (Sum.inr s, b) ∧ h' = Sum.inr (Sum.inr s, b) := by
  rcases h with x | ⟨l | s, b⟩ <;> rcases h' with y | ⟨m | t, c⟩
  · cases (sumEquiv _ _ _ _).injective (Sum.inl_injective hh)
  all_goals cases hh
  exact ⟨_, _, rfl, rfl⟩

/-- The half-edges of the diagram on top end at its vertices also in the stack. -/
theorem tangleVertex_upHalf (h : TangleHalf (fun _ => false) D) :
    tangleVertex _ (D.stack E) (upHalf D E h) =
      Sum.map (Sum.map Sum.inl Sum.inl) id (tangleVertex _ D h) := by
  rcases h with x | ⟨l | s, b⟩
  · exact congrArg Sum.inl (vertexOf_sumEquiv_inl x)
  · rfl
  · rfl

/-- The half-edges of the diagram below end at its vertices also in the stack. -/
theorem tangleVertex_downHalf (h : TangleHalf (fun _ => false) E) :
    tangleVertex _ (D.stack E) (downHalf D E h) =
      Sum.map (Sum.map Sum.inr Sum.inr) id (tangleVertex _ E h) := by
  rcases h with x | ⟨l | s, b⟩
  · exact congrArg Sum.inl (vertexOf_sumEquiv_inr x)
  · rfl
  · rfl

/-- Two half-edges of the diagram on top end at one vertex of the stack exactly when they end at one
vertex of this diagram. -/
theorem tangleVertex_upHalf_eq_iff {h k : TangleHalf (fun _ => false) D} :
    tangleVertex _ (D.stack E) (upHalf D E h) = tangleVertex _ (D.stack E) (upHalf D E k) ↔
      tangleVertex _ D h = tangleVertex _ D k := by
  rw [tangleVertex_upHalf, tangleVertex_upHalf]
  exact (Sum.map_injective.2 ⟨Sum.map_injective.2 ⟨Sum.inl_injective, Sum.inl_injective⟩,
    Function.injective_id⟩).eq_iff

/-- Two half-edges of the diagram below end at one vertex of the stack exactly when they end at one
vertex of this diagram. -/
theorem tangleVertex_downHalf_eq_iff {h k : TangleHalf (fun _ => false) E} :
    tangleVertex _ (D.stack E) (downHalf D E h) = tangleVertex _ (D.stack E) (downHalf D E k) ↔
      tangleVertex _ E h = tangleVertex _ E k := by
  rw [tangleVertex_downHalf, tangleVertex_downHalf]
  exact (Sum.map_injective.2 ⟨Sum.map_injective.2 ⟨Sum.inr_injective, Sum.inr_injective⟩,
    Function.injective_id⟩).eq_iff

/-- A vertex of both diagrams is an end of a strand. -/
theorem exists_of_tangleVertex_eq {h : TangleHalf (fun _ => false) D}
    {k : TangleHalf (fun _ => false) E} (e : tangleVertex _ (D.stack E) (upHalf D E h) =
      tangleVertex _ (D.stack E) (downHalf D E k)) :
    ∃ s b, h = Sum.inr (Sum.inr s, b) ∧ k = Sum.inr (Sum.inr s, b) := by
  rw [tangleVertex_upHalf, tangleVertex_downHalf] at e
  rcases h with ((v | l) | ⟨l | s, b⟩) <;> rcases k with ((w | m) | ⟨m | t, c⟩) <;> cases e
  exact ⟨_, _, rfl, rfl⟩

end Stack

/-- The graph of a stack of two diagrams is the graph of the first on top of that of the second. -/
theorem nonempty_onTop_ofTangle [Finite S] (D E : TangleDiagram S) :
    Nonempty (OnTop (ofTangle (fun _ => false) D) (ofTangle (fun _ => false) E)
      (ofTangle (fun _ => false) (D.stack E))) := by
  have hbij : Function.Bijective (Sum.elim (fun h => upHalf D E h.1) (fun h => downHalf D E h.1) :
      {h : (ofTangle (fun _ => false) D).Half // ∀ s, ¬ IsEnd _ s false h} ⊕
        {h : (ofTangle (fun _ => false) E).Half // ∀ s, ¬ IsEnd _ s true h} →
          TangleHalf (fun _ => false) (D.stack E)) := by
    constructor
    · rintro (⟨h, hh⟩ | ⟨h, hh⟩) (⟨k, hk⟩ | ⟨k, hk⟩) he
      · exact congrArg Sum.inl (Subtype.ext (upHalf_injective D E he))
      · obtain ⟨s, b, rfl, rfl⟩ := exists_of_upHalf_eq_downHalf D E he
        cases b
        · exact absurd (isEnd_ofTangle.2 ⟨rfl, rfl⟩) (hh s)
        · exact absurd (isEnd_ofTangle.2 ⟨rfl, rfl⟩) (hk s)
      · obtain ⟨s, b, rfl, rfl⟩ := exists_of_upHalf_eq_downHalf D E he.symm
        cases b
        · exact absurd (isEnd_ofTangle.2 ⟨rfl, rfl⟩) (hk s)
        · exact absurd (isEnd_ofTangle.2 ⟨rfl, rfl⟩) (hh s)
      · exact congrArg Sum.inr (Subtype.ext (downHalf_injective D E he))
    · have hno : ∀ {F : TangleDiagram S} {b : Bool} {h : TangleHalf (fun _ => false) F},
          (∀ s, h ≠ Sum.inr (Sum.inr s, b)) → ∀ s, ¬ (ofTangle (fun _ => false) F).IsEnd s b h :=
        fun hh s hs => by
          obtain ⟨h1, h2⟩ := isEnd_ofTangle.1 hs
          exact hh _ h2
      rintro (x | ⟨(l | m) | s, b⟩)
      · obtain ⟨x | x, rfl⟩ := (sumEquiv D.V E.V D.L E.L).surjective x
        · exact ⟨Sum.inl ⟨Sum.inl x, hno fun _ h => by cases h⟩, rfl⟩
        · exact ⟨Sum.inr ⟨Sum.inl x, hno fun _ h => by cases h⟩, rfl⟩
      · exact ⟨Sum.inl ⟨Sum.inr (Sum.inl l, b), hno fun _ h => by cases h⟩, rfl⟩
      · exact ⟨Sum.inr ⟨Sum.inr (Sum.inl m, b), hno fun _ h => by cases h⟩, rfl⟩
      · cases b
        · exact ⟨Sum.inr ⟨Sum.inr (Sum.inr s, false), hno fun _ h => by cases h⟩, rfl⟩
        · exact ⟨Sum.inl ⟨Sum.inr (Sum.inr s, true), hno fun _ h => by cases h⟩, rfl⟩
  refine ⟨⟨Equiv.ofBijective _ hbij, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have hne : ∀ (h : {h : (ofTangle (fun _ => false) D).Half // ∀ s, ¬ IsEnd _ s false h})
        (k : {h : (ofTangle (fun _ => false) E).Half // ∀ s, ¬ IsEnd _ s true h}),
        tangleVertex _ (D.stack E) (upHalf D E h.1) ≠
          tangleVertex _ (D.stack E) (downHalf D E k.1) := by
      rintro ⟨h, hh⟩ ⟨k, hk⟩ e
      obtain ⟨s, b, rfl, rfl⟩ := exists_of_tangleVertex_eq D E e
      cases b
      · exact hh s (isEnd_ofTangle.2 ⟨rfl, rfl⟩)
      · exact hk s (isEnd_ofTangle.2 ⟨rfl, rfl⟩)
    rintro (h | h) (k | k)
    · exact (tangleVertex_upHalf_eq_iff D E).trans Sum.inl_injective.eq_iff.symm
    · exact iff_of_false (hne h k) Sum.inl_ne_inr
    · exact iff_of_false (fun e => hne k h e.symm) Sum.inr_ne_inl
    · exact (tangleVertex_downHalf_eq_iff D E).trans Sum.inr_injective.eq_iff.symm
  · rintro (⟨x | ⟨p, b⟩, hh⟩ | ⟨x | ⟨p, b⟩, hh⟩)
    · rfl
    · exact congrArg (fun s => some (s, b)) (pointSite_upPoint D E p)
    · rfl
    · exact congrArg (fun s => some (s, b)) (pointSite_downPoint D E p)
  · rintro ⟨(⟨v, i⟩ | l) | x, hh⟩ ⟨_, _⟩ rfl <;> rfl
  · rintro ⟨(⟨v, i⟩ | l) | x, hh⟩ ⟨_, _⟩ rfl <;> rfl
  · rintro ⟨x | ⟨p, _ | _⟩, hh⟩ ⟨_, hk⟩ rfl
    · exact congrArg Sum.inl (sum_pair_inl D.graph E.graph x)
    · refine congrArg (fun q => Sum.inr (q, true)) ((Equiv.symm_apply_eq _).2 ?_)
      rw [succ_upPoint D E rfl, Equiv.apply_symm_apply, if_neg]
      exact fun h => hh _ (isEnd_ofTangle.2 ⟨rfl, congrArg (fun q => Sum.inr (q, false)) h⟩)
    · refine congrArg (fun q => Sum.inr (q, false)) ((succ_upPoint D E rfl).trans (if_neg ?_))
      exact fun h => hk _ (isEnd_ofTangle.2 ⟨rfl, congrArg (fun q => Sum.inr (q, false)) h⟩)
  · rintro ⟨x | ⟨p, _ | _⟩, hh⟩ ⟨_, hk⟩ rfl
    · exact congrArg Sum.inl (sum_pair_inr D.graph E.graph x)
    · refine congrArg (fun q => Sum.inr (q, true)) ((Equiv.symm_apply_eq _).2 ?_)
      rcases hp : (succ _ E).symm p with m | s
      · rw [succ_downPoint, ← hp, Equiv.apply_symm_apply]
      · exact absurd (isEnd_ofTangle.2 ⟨rfl, congrArg (fun q => Sum.inr (q, true)) hp⟩) (hk _)
    · rcases p with m | s
      · exact congrArg (fun q => Sum.inr (q, false)) (succ_downPoint D E m)
      · exact absurd (isEnd_ofTangle.2 ⟨rfl, rfl⟩) (hh _)
  · rintro s ⟨h, hh⟩ ⟨k, hk⟩ h1 h2
    obtain ⟨_, h1⟩ := isEnd_ofTangle.1 h1
    obtain ⟨_, h2⟩ := isEnd_ofTangle.1 h2
    obtain rfl : h = (ofTangle _ D).mate _ :=
      ((ofTangle _ D).mate_mate h).symm.trans (congrArg _ h1)
    obtain rfl : k = (ofTangle _ E).mate _ :=
      ((ofTangle _ E).mate_mate k).symm.trans (congrArg _ h2)
    refine congrArg (fun q => Sum.inr (q, false)) ((succ_upPoint D E (s := s) ?_).trans (if_pos ?_))
    · rw [← pointSite_succ, Equiv.apply_symm_apply]
      rfl
    · exact Equiv.apply_symm_apply _ _

namespace OnTop

variable {G K : Graph fun _ : S => false}

/-- The next half-edge at a vertex is at the end of a strand only if the half-edge itself is. -/
theorem not_isEnd_next {circle : S → Bool} {G : Graph circle} {b : Bool} {h : G.Half}
    (hh : ∀ s, ¬ G.IsEnd s b h) (s : S) : ¬ G.IsEnd s b (G.next h) := by
  intro hs
  have h0 : G.side (G.next h) ≠ none := hs.1 ▸ Option.some_ne_none _
  exact hh s (G.next.injective (G.next_eq _ _ rfl h0) ▸ hs)

/-- The other half of the edge at an end of a strand is not at such an end. -/
theorem not_isEnd_mate {circle : S → Bool} {G : Graph circle} {s : S} {b : Bool} {h : G.Half}
    (hh : G.IsEnd s b h) (t : S) : ¬ G.IsEnd t b (G.mate h) := by
  intro ht
  have := (G.side_mate h).symm.trans ht.1
  rw [hh.1] at this
  cases b <;> simp at this

/-- The two graphs determine the cyclic orders at the vertices of every graph obtained by stacking
them. -/
theorem exists_next (z) : ∃ w, ∀ (H : Graph fun _ : S => false) (o : OnTop G K H),
    H.next (o.onHalf z) = o.onHalf w := by
  rcases z with h | h
  · exact ⟨Sum.inl ⟨_, not_isEnd_next h.2⟩, fun H o => o.next_upper _ _ rfl⟩
  · exact ⟨Sum.inr ⟨_, not_isEnd_next h.2⟩, fun H o => o.next_lower _ _ rfl⟩

/-- The two graphs determine which half-edges form an edge in every graph obtained by stacking
them. -/
theorem exists_mate (z) : ∃ w, ∀ (H : Graph fun _ : S => false) (o : OnTop G K H),
    H.mate (o.onHalf z) = o.onHalf w := by
  rcases z with h | h
  · by_cases hs : ∃ s, G.IsEnd s false (G.mate h.1)
    · obtain ⟨s, hs⟩ := hs
      obtain ⟨t, ht, -⟩ := K.existsUnique_end s rfl true
      exact ⟨Sum.inr ⟨K.mate t, not_isEnd_mate ht⟩, fun H o =>
        o.mate_joined s _ _ hs ((K.mate_mate t).symm ▸ ht)⟩
    · exact ⟨Sum.inl ⟨_, not_exists.1 hs⟩, fun H o => o.mate_upper _ _ rfl⟩
  · by_cases hs : ∃ s, K.IsEnd s true (K.mate h.1)
    · obtain ⟨s, hs⟩ := hs
      obtain ⟨t, ht, -⟩ := G.existsUnique_end s rfl false
      refine ⟨Sum.inl ⟨G.mate t, not_isEnd_mate ht⟩, fun H o => ?_⟩
      rw [← o.mate_joined s ⟨G.mate t, not_isEnd_mate ht⟩ h ((G.mate_mate t).symm ▸ ht) hs,
        H.mate_mate]
    · exact ⟨Sum.inr ⟨_, not_exists.1 hs⟩, fun H o => o.mate_lower _ _ rfl⟩

/-- What is obtained by putting one graph on top of another is unique up to isomorphism. -/
theorem nonempty_iso {H H' : Graph fun _ : S => false} (o : OnTop G K H) (o' : OnTop G K H') :
    Nonempty (H.Iso H') := by
  have hex : ∀ (H : Graph fun _ : S => false) (n : H.Vertex), ∃ h, H.vertex h = n := by
    intro H n
    have hpos : 0 < {h | H.vertex h = n}.ncard := by rcases H.valence n with h | h <;> omega
    exact Set.nonempty_of_ncard_ne_zero hpos.ne'
  choose f hf using hex H
  have hη : ∀ h, ∃ z, h = o.onHalf z ∧ o.onHalf.symm.trans o'.onHalf h = o'.onHalf z := fun h =>
    ⟨o.onHalf.symm h, (o.onHalf.apply_symm_apply h).symm, rfl⟩
  set η := o.onHalf.symm.trans o'.onHalf
  have hν : ∀ h k, H'.vertex (η h) = H'.vertex (η k) ↔ H.vertex h = H.vertex k := by
    intro h k
    obtain ⟨z, rfl, hz⟩ := hη h
    obtain ⟨w, rfl, hw⟩ := hη k
    rw [hz, hw, o'.vertex_eq_iff, o.vertex_eq_iff]
  have hbij : Function.Bijective fun n => H'.vertex (η (f n)) := by
    refine ⟨fun n m h => ?_, fun n => ?_⟩
    · rw [← hf n, ← hf m]
      exact (hν _ _).1 h
    · obtain ⟨h, rfl⟩ := hex H' n
      obtain ⟨h, rfl⟩ := η.surjective h
      exact ⟨H.vertex h, (hν _ _).2 (hf _)⟩
  refine ⟨⟨Equiv.ofBijective _ hbij, η, fun h => (hν _ _).2 (hf _).symm, fun h => ?_, fun h => ?_,
    fun h => ?_⟩⟩
  · obtain ⟨z, rfl, hz⟩ := hη h
    obtain ⟨w, hw⟩ := exists_mate (G := G) (K := K) z
    rw [hz, hw, hw]
    exact congrArg o'.onHalf (o.onHalf.symm_apply_apply w).symm
  · obtain ⟨z, rfl, hz⟩ := hη h
    rw [hz, o'.side_onHalf, o.side_onHalf]
  · obtain ⟨z, rfl, hz⟩ := hη h
    obtain ⟨w, hw⟩ := exists_next (G := G) (K := K) z
    rw [hz, hw, hw]
    exact congrArg o'.onHalf (o.onHalf.symm_apply_apply w).symm

end OnTop

/-- The product of the algebra of diagrams on strands takes the classes of two diagrams to the class
of any diagram whose graph is that of the first put on top of that of the second. -/
theorem stack_of_of_eq_of_onTop [Finite S] (k : Type*) [CommRing k] {D E F : TangleDiagram S}
    (h : OnTop (ofTangle (fun _ => false) D) (ofTangle (fun _ => false) E)
      (ofTangle (fun _ => false) F)) :
    TangleSpace.stack k (fun _ => SiteKind.interval) (fun _ => Or.inl rfl) (TangleSpace.of k _ D)
      (TangleSpace.of k _ E) = TangleSpace.of k _ F := by
  obtain ⟨o⟩ := nonempty_onTop_ofTangle D E
  obtain ⟨f, g, r, hpair, hlegs⟩ := (nonempty_iso_ofTangle_iff _ _).1 (h.nonempty_iso o)
  exact (TangleSpace.stack_of_of k _ _ D E).trans
    (TangleSpace.of_eq_of_turnMap f g r hpair hlegs)

end Checks.SkeletonGraph.Graph
