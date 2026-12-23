/-
The binary trees in the incidences of a lollipop tree.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.TreeColours
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Binary trees from incidences

Let the edges that are not loops connect the trivalent vertices of a lollipop graph, one fewer
than the vertices, and let the ends at each vertex be in three slots.  Seen from an edge the graph
is two binary trees, the children of a vertex in the cyclic order of the slots from the parent: the
left child two slots on and the right child one slot on.  Their leaves are the loops, each once,
and their edges are the edges that are not loops, each once but the edge of the roots.

## Main definitions

* `Canon.EdgeTree`: a bracketing with an end of an edge at every vertex and a loop at every leaf;
* `Canon.EdgeTree.Hangs`: it is what hangs from its root edge;
* `Canon.LollipopIncidence`: the hypotheses on the incidences.

## Main results

* `Canon.LollipopIncidence.exists_hangs`, `Canon.LollipopIncidence.exists_rootEdge`;
* `Canon.LollipopIncidence.leaves_nodup`, `Canon.LollipopIncidence.mem_edges_or`.
-/

noncomputable section

open Finset Relation

namespace Canon

/-- A bracketing whose vertices carry an edge with its end away from the root, and whose leaves
carry loops. -/
inductive EdgeTree (nE g : ℕ) where
  | leaf (h : Fin nE × Bool) (i : Fin g)
  | node (h : Fin nE × Bool) (l r : EdgeTree nE g)

variable {nV nE g : ℕ}

namespace EdgeTree

/-- The edge towards the root, with its end away from it. -/
def label : EdgeTree nE g → Fin nE × Bool
  | .leaf h _ => h
  | .node h _ _ => h

/-- The bracketing of the leaves. -/
def shape : EdgeTree nE g → Bracketing
  | .leaf _ _ => .leaf
  | .node _ l r => .node l.shape r.shape

/-- The loops at the leaves, from the left. -/
def leaves : EdgeTree nE g → List (Fin g)
  | .leaf _ i => [i]
  | .node _ l r => l.leaves ++ r.leaves

/-- The edges, that of the root first. -/
def edges : EdgeTree nE g → List (Fin nE)
  | .leaf h _ => [h.1]
  | .node h l r => h.1 :: (l.edges ++ r.edges)

/-- The colours of the edges on the bracketing. -/
def colour (σ : Fin nE → ℕ) : EdgeTree nE g → ColourTree
  | .leaf h _ => .leaf (σ h.1)
  | .node h l r => .node (σ h.1) (l.colour σ) (r.colour σ)

/-- The colours sit on the bracketing of the leaves. -/
theorem shape_colour (σ : Fin nE → ℕ) :
    ∀ T : EdgeTree nE g, (T.colour σ).shape = T.shape
  | .leaf _ _ => rfl
  | .node _ l r => by simp only [colour, ColourTree.shape, shape, shape_colour σ]

/-- The colour at the root is that of the edge towards it. -/
theorem root_colour (σ : Fin nE → ℕ) :
    ∀ T : EdgeTree nE g, (T.colour σ).root = σ T.label.1
  | .leaf _ _ => rfl
  | .node _ _ _ => rfl

/-- The bracketing has a leaf for every loop listed. -/
theorem size_shape : ∀ T : EdgeTree nE g, T.shape.size = T.leaves.length
  | .leaf _ _ => rfl
  | .node _ l r => by simp only [shape, Bracketing.size, leaves, List.length_append, size_shape]

/-- The edge at the root is one of the edges. -/
theorem label_mem_edges : ∀ T : EdgeTree nE g, T.label.1 ∈ T.edges
  | .leaf _ _ => List.mem_singleton_self _
  | .node _ _ _ => List.mem_cons_self


variable (ends : Fin nE → Bool → Fin nV) (loop : Fin g → Fin nE) (slot : Fin nE → Bool → Fin 3)

/-- The tree hangs from its root edge: a leaf is at the vertex of its loop, and the children of a
vertex leave it two slots and one slot on from its edge towards the root. -/
def Hangs : EdgeTree nE g → Prop
  | .leaf h i => h.1 ∉ Set.range loop ∧ ends h.1 h.2 = ends (loop i) false
  | .node h l r => h.1 ∉ Set.range loop ∧ l.Hangs ∧ r.Hangs ∧
      ends l.label.1 (!l.label.2) = ends h.1 h.2 ∧ ends r.label.1 (!r.label.2) = ends h.1 h.2 ∧
      slot l.label.1 (!l.label.2) = slot h.1 h.2 + 2 ∧
      slot r.label.1 (!r.label.2) = slot h.1 h.2 + 1

variable {ends loop slot}

/-- The edge at the root is not a loop. -/
theorem Hangs.label_notMem : ∀ {T : EdgeTree nE g}, T.Hangs ends loop slot →
    T.label.1 ∉ Set.range loop
  | .leaf _ _, h => h.1
  | .node _ _ _, h => h.1

end EdgeTree

variable (ends : Fin nE → Bool → Fin nV) (loop : Fin g → Fin nE)

/-- The edges with the property `P` join the two vertices. -/
def EdgeTree.Joined (P : Fin nE → Prop) (x y : Fin nV) : Prop :=
  ∃ e, P e ∧ ∃ b, ends e b = x ∧ ends e (!b) = y

/-- The vertices that `h` reaches by edges other than loops and its own. -/
def EdgeTree.Side (h : Fin nE × Bool) (x : Fin nV) : Prop :=
  ReflTransGen (EdgeTree.Joined ends fun e => e ∉ Set.range loop ∧ e ≠ h.1) (ends h.1 h.2) x

/-- The incidences of a lollipop tree of genus at least two, with slots of the ends at the
vertices. -/
structure LollipopIncidence (slot : Fin nE → Bool → Fin 3) : Prop where
  /-- The loops are different edges. -/
  loop_injective : Function.Injective loop
  /-- The loops are the edges with both ends at one vertex. -/
  ends_eq_iff : ∀ e, ends e false = ends e true ↔ e ∈ Set.range loop
  /-- The vertices are trivalent. -/
  card_ends : ∀ v, (univ.filter fun h : Fin nE × Bool => ends h.1 h.2 = v).card = 3
  /-- The ends at one vertex are in different slots. -/
  slot_injective : ∀ h h' : Fin nE × Bool, ends h.1 h.2 = ends h'.1 h'.2 →
    slot h.1 h.2 = slot h'.1 h'.2 → h = h'
  /-- The edges that are not loops connect the vertices. -/
  connected : ∀ v w, ReflTransGen (EdgeTree.Joined ends fun e => e ∉ Set.range loop) v w
  /-- They are one fewer than the vertices. -/
  card_edges : Nat.card {e // e ∉ Set.range loop} + 1 = nV

namespace LollipopIncidence

open EdgeTree (Joined Side)

variable {ends loop} {slot : Fin nE → Bool → Fin 3} (hI : LollipopIncidence ends loop slot)

/-- Being joined is symmetric. -/
theorem joined_symm {P : Fin nE → Prop} {x y : Fin nV} :
    Joined ends P x y → Joined ends P y x :=
  fun ⟨e, hP, b, h1, h2⟩ => ⟨e, hP, !b, h2, by rwa [Bool.not_not]⟩

/-- Being reached is symmetric. -/
theorem reach_symm {P : Fin nE → Prop} {x y : Fin nV}
    (h : ReflTransGen (Joined ends P) x y) : ReflTransGen (Joined ends P) y x := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.head (joined_symm hs)

/-- An end of an edge is one given end or the other. -/
theorem bool_cases (b b' : Bool) : b' = b ∨ b' = !b := by
  cases b <;> cases b' <;> simp

include hI

/-- An edge that is not a loop has two different ends. -/
theorem ends_ne {e : Fin nE} (he : e ∉ Set.range loop) (b : Bool) : ends e b ≠ ends e (!b) := by
  intro h
  refine he ((hI.ends_eq_iff e).1 ?_)
  cases b
  · exact h
  · exact h.symm

/-- Both ends of a loop are at its vertex. -/
theorem ends_loop (i : Fin g) (b : Bool) : ends (loop i) b = ends (loop i) false := by
  cases b
  · rfl
  · exact ((hI.ends_eq_iff _).2 ⟨i, rfl⟩).symm

/-- Removing an edge disconnects its ends. -/
theorem not_reach {e : Fin nE} (he : e ∉ Set.range loop) (b : Bool) :
    ¬ ReflTransGen (Joined ends fun e' => e' ∉ Set.range loop ∧ e' ≠ e)
      (ends e b) (ends e (!b)) := by
  classical
  intro hr
  set P := fun e' => e' ∉ Set.range loop ∧ e' ≠ e with hP
  have hall : ∀ v w, ReflTransGen (Joined ends P) v w := fun v w => by
    induction hI.connected v w with
    | refl => exact .refl
    | tail _ hs ih =>
      obtain ⟨e', he', b', h1, h2⟩ := hs
      by_cases hee : e' = e
      · subst hee
        rcases bool_cases b b' with rfl | rfl
        · exact ih.trans (h1 ▸ h2 ▸ hr)
        · rw [Bool.not_not] at h2
          exact ih.trans (h1 ▸ h2 ▸ reach_symm hr)
      · exact ih.tail ⟨e', ⟨he', hee⟩, b', h1, h2⟩
  let Γ := SimpleGraph.fromRel (Joined ends P)
  have hne : Nonempty (Fin nV) := ⟨ends e b⟩
  have hcon : Γ.Connected := ⟨fun v w => by
    induction hall v w with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail x y _ hs ih =>
      rcases eq_or_ne x y with rfl | hxy
      · exact ih
      · exact ih.trans (SimpleGraph.Adj.reachable ⟨hxy, Or.inl hs⟩)⟩
  have hsub : Γ.edgeSet ⊆ (fun e' => s(ends e' false, ends e' true)) '' {e' | P e'} := by
    intro z hz
    induction z with
    | _ x y =>
      obtain ⟨-, hs⟩ := hz
      obtain ⟨e', he', b', h1, h2⟩ : Joined ends P x y := hs.elim id joined_symm
      refine ⟨e', he', ?_⟩
      cases b'
      · simp only [Bool.not_false] at h2
        simp [h1, h2]
      · simp only [Bool.not_true] at h2
        simp [h1, h2, Sym2.eq_swap]
  have h1 : Nat.card Γ.edgeSet ≤ {e' | P e'}.ncard := by
    rw [Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard hsub).trans (Set.ncard_image_le)
  have h2 : {e' | P e'}.ncard < {e' | e' ∉ Set.range loop}.ncard :=
    Set.ncard_lt_ncard ⟨fun _ h => h.1, fun h => (h he).2 rfl⟩
  have h3 := hcon.card_vert_le_card_edgeSet_add_one
  have h4 := hI.card_edges
  rw [show Nat.card {e // e ∉ Set.range loop} = {e' | e' ∉ Set.range loop}.ncard from
    Nat.card_coe_set_eq _] at h4
  rw [Nat.card_fin] at h3
  omega

/-- Two edges at a vertex: what the far end of one reaches, it reaches without the other. -/
theorem reach_avoid {h h' : Fin nE × Bool} (hh : h.1 ∉ Set.range loop)
    (hh' : h'.1 ∉ Set.range loop) (hne : h.1 ≠ h'.1) (hv : ends h.1 h.2 = ends h'.1 h'.2)
    {x : Fin nV} (hx : Side ends loop (h'.1, !h'.2) x) :
    ReflTransGen (Joined ends fun e => e ∉ Set.range loop ∧ e ≠ h'.1 ∧ e ≠ h.1)
      (ends h'.1 (!h'.2)) x := by
  induction hx with
  | refl => exact .refl
  | @tail y z hy hs ih =>
    obtain ⟨e, ⟨he, hee⟩, b, h1, h2⟩ := hs
    by_cases hej : e = h.1
    · subst hej
      exfalso
      rcases bool_cases h.2 b with rfl | rfl
      · refine hI.not_reach hh' (!h'.2) ?_
        rw [Bool.not_not, ← hv, h1]
        exact hy
      · refine hI.not_reach hh h.2 ?_
        rw [hv, h1]
        exact ReflTransGen.head ⟨h'.1, ⟨hh', hne.symm⟩, h'.2, rfl, rfl⟩
          (ReflTransGen.mono (fun a c ⟨e', hP, hb⟩ => ⟨e', ⟨hP.1, hP.2.2⟩, hb⟩) _ _ ih)
    · exact ih.tail ⟨e, ⟨he, hee, hej⟩, b, h1, h2⟩

/-- What a child reaches, its parent reaches. -/
theorem side_child {h h' : Fin nE × Bool} (hh : h.1 ∉ Set.range loop)
    (hh' : h'.1 ∉ Set.range loop) (hne : h.1 ≠ h'.1) (hv : ends h.1 h.2 = ends h'.1 h'.2)
    {x : Fin nV} (hx : Side ends loop (h'.1, !h'.2) x) : Side ends loop h x :=
  ReflTransGen.head ⟨h'.1, ⟨hh', hne.symm⟩, h'.2, hv.symm, rfl⟩
    (ReflTransGen.mono (fun _ _ ⟨e', hP, hb⟩ => ⟨e', ⟨hP.1, hP.2.2⟩, hb⟩) _ _
      (hI.reach_avoid hh hh' hne hv hx))

/-- A child does not reach the vertex of its parent. -/
theorem not_side_child {h' : Fin nE × Bool} (hh' : h'.1 ∉ Set.range loop) :
    ¬ Side ends loop (h'.1, !h'.2) (ends h'.1 h'.2) := by
  have := hI.not_reach hh' (!h'.2)
  rwa [Bool.not_not] at this

/-- Two children reach different vertices. -/
theorem side_disjoint {h h' : Fin nE × Bool} (hh : h.1 ∉ Set.range loop)
    (hh' : h'.1 ∉ Set.range loop) (hne : h.1 ≠ h'.1) (hv : ends h.1 h.2 = ends h'.1 h'.2)
    {x : Fin nV} (hx : Side ends loop (h.1, !h.2) x) (hx' : Side ends loop (h'.1, !h'.2) x) :
    False := by
  refine hI.not_reach hh (!h.2) ?_
  rw [Bool.not_not]
  exact hx.trans ((reach_symm
    (ReflTransGen.mono (fun _ _ ⟨e', hP, hb⟩ => ⟨e', ⟨hP.1, hP.2.2⟩, hb⟩) _ _
      (hI.reach_avoid hh hh' hne hv hx'))).tail ⟨h'.1, ⟨hh', hne.symm⟩, !h'.2, rfl,
        by rw [Bool.not_not]; exact hv.symm⟩)

/-- The ends at the vertex of a loop. -/
theorem eq_or_loop {h h' : Fin nE × Bool} {i : Fin g} (hh : h.1 ∉ Set.range loop)
    (hi : ends h.1 h.2 = ends (loop i) false) (h'v : ends h'.1 h'.2 = ends h.1 h.2) :
    h' = h ∨ h'.1 = loop i := by
  by_contra hc
  rw [not_or] at hc
  have h1 : h.1 ≠ loop i := fun e => hh ⟨i, e.symm⟩
  have : ({h', h, (loop i, false), (loop i, true)} : Finset (Fin nE × Bool)) ⊆
      univ.filter fun k => ends k.1 k.2 = ends h.1 h.2 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp only [mem_filter, mem_univ, true_and]
    rcases hk with rfl | rfl | rfl | rfl
    · exact h'v
    · rfl
    · exact hi.symm
    · rw [hI.ends_loop i true]; exact hi.symm
  have hcard := card_le_card this
  rw [hI.card_ends, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
    card_singleton] at hcard
  · omega
  · simp
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => h1 (congrArg Prod.fst e), fun e => h1 (congrArg Prod.fst e)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hc.1, fun e => hc.2 (congrArg Prod.fst e), fun e => hc.2 (congrArg Prod.fst e)⟩

/-- The end two slots on and the end one slot on from an end. -/
theorem exists_slot_eq (h : Fin nE × Bool) (k : Fin 3) :
    ∃ h' : Fin nE × Bool, ends h'.1 h'.2 = ends h.1 h.2 ∧ slot h'.1 h'.2 = k := by
  set S := univ.filter fun k : Fin nE × Bool => ends k.1 k.2 = ends h.1 h.2
  have : S.image (fun k => slot k.1 k.2) = univ := by
    refine eq_univ_of_card _ ?_
    rw [card_image_of_injOn fun a ha b hb hab => hI.slot_injective a b
      ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm) hab, hI.card_ends, Fintype.card_fin]
  obtain ⟨h', hm, hk⟩ := mem_image.1 (this.symm ▸ mem_univ k)
  exact ⟨h', (mem_filter.1 hm).2, hk⟩

/-- Every edge that is not a loop has a tree hanging from either of its ends. -/
theorem exists_hangs (h : Fin nE × Bool) (hh : h.1 ∉ Set.range loop) :
    ∃ T : EdgeTree nE g, T.label = h ∧ T.Hangs ends loop slot := by
  obtain ⟨n, hn⟩ : ∃ n, {x | Side ends loop h x}.ncard = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing h with
  | _ n ih =>
  by_cases hi : ∃ i, ends h.1 h.2 = ends (loop i) false
  · obtain ⟨i, hi⟩ := hi
    exact ⟨.leaf h i, rfl, hh, hi⟩
  obtain ⟨l, hlv, hls⟩ := hI.exists_slot_eq h (slot h.1 h.2 + 2)
  obtain ⟨r, hrv, hrs⟩ := hI.exists_slot_eq h (slot h.1 h.2 + 1)
  have key : ∀ c : Fin nE × Bool, ends c.1 c.2 = ends h.1 h.2 →
      slot c.1 c.2 ≠ slot h.1 h.2 → ∃ T : EdgeTree nE g,
        T.label = (c.1, !c.2) ∧ T.Hangs ends loop slot := fun c hcv hcs => by
    have hc : c.1 ∉ Set.range loop := fun ⟨i, hci⟩ => hi ⟨i, by
      rw [← hcv, ← hci, hI.ends_loop]⟩
    have hne : h.1 ≠ c.1 := fun e => by
      rcases bool_cases h.2 c.2 with hb | hb
      · exact hcs (by rw [e, hb])
      · exact hI.ends_ne hh h.2 (by rw [← hb]; exact hcv.symm.trans (by rw [e]))
    refine ih _ ?_ (c.1, !c.2) hc rfl
    rw [← hn]
    exact Set.ncard_lt_ncard ⟨fun x hx => hI.side_child hh hc hne hcv.symm hx,
      fun hsub => hI.not_side_child hc (hcv ▸ hsub ReflTransGen.refl)⟩
  obtain ⟨L, hL, hL'⟩ := key l hlv (by rw [hls]; generalize slot h.1 h.2 = k; revert k; decide)
  obtain ⟨R, hR, hR'⟩ := key r hrv (by rw [hrs]; generalize slot h.1 h.2 = k; revert k; decide)
  refine ⟨.node h L R, rfl, hh, hL', hR', ?_, ?_, ?_, ?_⟩ <;>
    simp only [hL, hR, Bool.not_not] <;> assumption

/-- The edges of the children of a vertex differ from its own and from each other. -/
theorem node_ne {h : Fin nE × Bool} {l r : EdgeTree nE g}
    (hT : (EdgeTree.node h l r).Hangs ends loop slot) :
    h.1 ≠ l.label.1 ∧ h.1 ≠ r.label.1 ∧ l.label.1 ≠ r.label.1 := by
  obtain ⟨hh, hl, hr, hlv, hrv, hls, hrs⟩ := hT
  have key : ∀ {a b : Fin nE × Bool}, a.1 ∉ Set.range loop → ends a.1 a.2 = ends b.1 b.2 →
      slot a.1 a.2 ≠ slot b.1 b.2 → a.1 ≠ b.1 := fun {a b} ha hv hs e => by
    rcases bool_cases a.2 b.2 with hb | hb
    · exact hs (by rw [e, hb])
    · exact hI.ends_ne ha a.2 (by rw [← hb]; exact hv.trans (by rw [e]))
  refine ⟨key (b := (l.label.1, !l.label.2)) hh hlv.symm ?_,
    key (b := (r.label.1, !r.label.2)) hh hrv.symm ?_,
    key (a := (l.label.1, !l.label.2)) (b := (r.label.1, !r.label.2)) hl.label_notMem
      (hlv.trans hrv.symm) ?_⟩ <;>
    simp only [hls, hrs] <;> (generalize slot h.1 h.2 = k; revert k; decide)

/-- At a vertex with two children there is no other end. -/
theorem eq_of_node {h h' : Fin nE × Bool} {l r : EdgeTree nE g}
    (hT : (EdgeTree.node h l r).Hangs ends loop slot) (h'v : ends h'.1 h'.2 = ends h.1 h.2) :
    h' = h ∨ h' = (l.label.1, !l.label.2) ∨ h' = (r.label.1, !r.label.2) := by
  obtain ⟨-, -, -, hlv, hrv, hls, hrs⟩ := hT
  have : slot h'.1 h'.2 = slot h.1 h.2 ∨ slot h'.1 h'.2 = slot h.1 h.2 + 2 ∨
      slot h'.1 h'.2 = slot h.1 h.2 + 1 := by
    generalize slot h'.1 h'.2 = a
    generalize slot h.1 h.2 = b
    revert a b
    decide
  rcases this with e | e | e
  · exact .inl (hI.slot_injective _ _ h'v e)
  · exact .inr (.inl (hI.slot_injective _ _ (h'v.trans hlv.symm) (e.trans hls.symm)))
  · exact .inr (.inr (hI.slot_injective _ _ (h'v.trans hrv.symm) (e.trans hrs.symm)))

/-- No loop is at a vertex with two children. -/
theorem node_ne_loop {h : Fin nE × Bool} {l r : EdgeTree nE g}
    (hT : (EdgeTree.node h l r).Hangs ends loop slot) (i : Fin g) :
    ends h.1 h.2 ≠ ends (loop i) false := fun e => by
  have hne := hI.node_ne hT
  obtain ⟨hh, hl, -, hlv, -, -, -⟩ := hT
  rcases hI.eq_or_loop (h' := (l.label.1, !l.label.2)) hh e hlv with h1 | h1
  · exact hne.1 (congrArg Prod.fst h1).symm
  · exact hl.label_notMem ⟨i, h1.symm⟩

/-- What is beyond the left child is beyond its parent. -/
theorem side_of_node_left {h : Fin nE × Bool} {l r : EdgeTree nE g}
    (hT : (EdgeTree.node h l r).Hangs ends loop slot) {x : Fin nV}
    (hx : Side ends loop l.label x) : Side ends loop h x :=
  hI.side_child (h' := (l.label.1, !l.label.2)) hT.1 hT.2.1.label_notMem (hI.node_ne hT).1
    hT.2.2.2.1.symm (by rw [Bool.not_not]; exact hx)

/-- What is beyond the right child is beyond its parent. -/
theorem side_of_node_right {h : Fin nE × Bool} {l r : EdgeTree nE g}
    (hT : (EdgeTree.node h l r).Hangs ends loop slot) {x : Fin nV}
    (hx : Side ends loop r.label x) : Side ends loop h x :=
  hI.side_child (h' := (r.label.1, !r.label.2)) hT.1 hT.2.2.1.label_notMem (hI.node_ne hT).2.1
    hT.2.2.2.2.1.symm (by rw [Bool.not_not]; exact hx)

/-- The vertices beyond a vertex are itself and those beyond its children. -/
theorem side_node {h : Fin nE × Bool} {l r : EdgeTree nE g}
    (hT : (EdgeTree.node h l r).Hangs ends loop slot) {x : Fin nV} (hx : Side ends loop h x) :
    x = ends h.1 h.2 ∨ Side ends loop l.label x ∨ Side ends loop r.label x := by
  induction hx with
  | refl => exact .inl rfl
  | @tail y z hy hs ih =>
    obtain ⟨e, ⟨he, hee⟩, b, h1, h2⟩ := hs
    obtain ⟨-, -, -, hlv, hrv, -, -⟩ := id hT
    have step : ∀ (c : EdgeTree nE g), ends c.label.1 (!c.label.2) = ends h.1 h.2 →
        Side ends loop c.label y → z = ends h.1 h.2 ∨ Side ends loop c.label z :=
      fun c hcv hy' => by
        by_cases hec : e = c.label.1
        · subst hec
          rcases bool_cases c.label.2 b with rfl | rfl
          · exact .inl (h2 ▸ hcv)
          · exact .inr (by rw [Bool.not_not] at h2; exact h2 ▸ ReflTransGen.refl)
        · exact .inr (hy'.tail ⟨e, ⟨he, hec⟩, b, h1, h2⟩)
    rcases ih with rfl | hl | hr
    · rcases hI.eq_of_node hT (h' := (e, b)) h1 with e' | e' | e'
      · exact absurd (congrArg Prod.fst e') hee
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
        exact .inr (.inl (by rw [← h2, Bool.not_not]; exact .refl))
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
        exact .inr (.inr (by rw [← h2, Bool.not_not]; exact .refl))
    · rcases step l hlv hl with e' | e'
      · exact .inl e'
      · exact .inr (.inl e')
    · rcases step r hrv hr with e' | e'
      · exact .inl e'
      · exact .inr (.inr e')

/-- The vertices beyond a leaf are itself. -/
theorem side_leaf {h : Fin nE × Bool} {i : Fin g}
    (hT : (EdgeTree.leaf h i).Hangs ends loop slot) {x : Fin nV} (hx : Side ends loop h x) :
    x = ends h.1 h.2 := by
  induction hx with
  | refl => rfl
  | @tail y z hy hs ih =>
    obtain ⟨e, ⟨he, hee⟩, b, h1, h2⟩ := hs
    rcases hI.eq_or_loop (h' := (e, b)) hT.1 hT.2 (h1.trans ih) with e' | e'
    · exact absurd (congrArg Prod.fst e') hee
    · exact absurd ⟨i, e'.symm⟩ he

/-- The edges beyond the root edge lie beyond it and so do the loops. -/
theorem side_of_mem : ∀ {T : EdgeTree nE g}, T.Hangs ends loop slot →
    (∀ e ∈ T.edges, e ≠ T.label.1 → ∀ b, Side ends loop T.label (ends e b)) ∧
      ∀ i ∈ T.leaves, Side ends loop T.label (ends (loop i) false)
  | .leaf h i, hT => by
    refine ⟨fun e he hne => absurd (List.mem_singleton.1 he) hne, fun j hj => ?_⟩
    rw [List.mem_singleton.1 hj, ← hT.2]
    exact .refl
  | .node h l r, hT => by
    obtain ⟨hle, hli⟩ := side_of_mem hT.2.1
    obtain ⟨hre, hri⟩ := side_of_mem hT.2.2.1
    have key : ∀ (c : EdgeTree nE g), ends c.label.1 (!c.label.2) = ends h.1 h.2 →
        (∀ {x}, Side ends loop c.label x → Side ends loop h x) →
        ∀ b, Side ends loop h (ends c.label.1 b) := fun c hcv hc b => by
      rcases bool_cases c.label.2 b with rfl | rfl
      · exact hc .refl
      · rw [hcv]
        exact .refl
    refine ⟨fun e he hne b => ?_, fun j hj => ?_⟩
    · simp only [EdgeTree.edges, List.mem_cons, List.mem_append] at he
      rcases he with rfl | he | he
      · exact absurd rfl hne
      · by_cases hel : e = l.label.1
        · subst hel
          exact key l hT.2.2.2.1 (hI.side_of_node_left hT) b
        · exact hI.side_of_node_left hT (hle e he hel b)
      · by_cases her : e = r.label.1
        · subst her
          exact key r hT.2.2.2.2.1 (hI.side_of_node_right hT) b
        · exact hI.side_of_node_right hT (hre e he her b)
    · rcases List.mem_append.1 hj with hj | hj
      · exact hI.side_of_node_left hT (hli j hj)
      · exact hI.side_of_node_right hT (hri j hj)

omit hI in
/-- The edges of a hanging tree are not loops. -/
theorem notMem_of_mem_edges : ∀ {T : EdgeTree nE g}, T.Hangs ends loop slot → ∀ {e : Fin nE},
    e ∈ T.edges → e ∉ Set.range loop
  | .leaf _ _, hT, e, he => List.mem_singleton.1 he ▸ hT.1
  | .node _ _ _, hT, e, he => by
    rcases List.mem_cons.1 he with rfl | he
    · exact hT.1
    · exact (List.mem_append.1 he).elim (notMem_of_mem_edges hT.2.1)
        (notMem_of_mem_edges hT.2.2.1)

/-- No edge and no loop occurs twice in a hanging tree. -/
theorem nodup : ∀ {T : EdgeTree nE g}, T.Hangs ends loop slot →
    T.edges.Nodup ∧ T.leaves.Nodup
  | .leaf _ _, _ => ⟨List.nodup_singleton _, List.nodup_singleton _⟩
  | .node h l r, hT => by
    obtain ⟨hl1, hl2⟩ := nodup hT.2.1
    obtain ⟨hr1, hr2⟩ := nodup hT.2.2.1
    obtain ⟨hle, hli⟩ := hI.side_of_mem hT.2.1
    obtain ⟨hre, hri⟩ := hI.side_of_mem hT.2.2.1
    obtain ⟨n1, n2, n3⟩ := hI.node_ne hT
    obtain ⟨-, hl, hr, hlv, hrv, -, -⟩ := hT
    have notl : ¬ Side ends loop l.label (ends h.1 h.2) := fun hs =>
      hI.not_reach hl.label_notMem l.label.2 (by rw [hlv]; exact hs)
    have notr : ¬ Side ends loop r.label (ends h.1 h.2) := fun hs =>
      hI.not_reach hr.label_notMem r.label.2 (by rw [hrv]; exact hs)
    have disj : ∀ x, Side ends loop l.label x → Side ends loop r.label x → False := fun x hx hx' =>
      hI.side_disjoint (h := (l.label.1, !l.label.2)) (h' := (r.label.1, !r.label.2))
        hl.label_notMem hr.label_notMem n3 (hlv.trans hrv.symm)
        (by rw [Bool.not_not]; exact hx) (by rw [Bool.not_not]; exact hx')
    refine ⟨List.nodup_cons.2 ⟨?_, List.nodup_append.2 ⟨hl1, hr1, ?_⟩⟩,
      List.nodup_append.2 ⟨hl2, hr2, ?_⟩⟩
    · rw [List.mem_append, not_or]
      exact ⟨fun he => notl (hle _ he n1 h.2), fun he => notr (hre _ he n2 h.2)⟩
    · intro e he e' he' heq
      subst heq
      by_cases hel : e = l.label.1
      · subst hel
        exact notr (by rw [← hlv]; exact hre _ he' n3 (!l.label.2))
      · by_cases her : e = r.label.1
        · subst her
          exact notl (by rw [← hrv]; exact hle _ he hel (!r.label.2))
        · exact disj _ (hle _ he hel false) (hre _ he' her false)
    · intro i hi i' hi' heq
      subst heq
      exact disj _ (hli _ hi) (hri _ hi')

/-- A hanging tree holds every edge and loop at the vertices beyond its root edge. -/
theorem mem_of_side : ∀ {T : EdgeTree nE g}, T.Hangs ends loop slot → ∀ {x : Fin nV},
    Side ends loop T.label x →
      (∀ e ∉ Set.range loop, ∀ b, ends e b = x → e ∈ T.edges) ∧
        ∀ i, ends (loop i) false = x → i ∈ T.leaves
  | .leaf h i, hT, x, hx => by
    obtain rfl := hI.side_leaf hT hx
    refine ⟨fun e he b hb => ?_, fun j hj => ?_⟩
    · rcases hI.eq_or_loop (h' := (e, b)) hT.1 hT.2 hb with e' | e'
      · exact List.mem_singleton.2 (congrArg Prod.fst e')
      · exact absurd ⟨i, e'.symm⟩ he
    · rcases hI.eq_or_loop (h' := (loop j, false)) hT.1 hT.2 hj with e' | e'
      · exact absurd ⟨j, congrArg Prod.fst e'⟩ hT.1
      · exact List.mem_singleton.2 (hI.loop_injective e')
  | .node h l r, hT, x, hx => by
    simp only [EdgeTree.edges, EdgeTree.leaves, List.mem_cons, List.mem_append]
    rcases hI.side_node hT hx with rfl | hl | hr
    · refine ⟨fun e he b hb => ?_, fun i hi => absurd hi.symm (hI.node_ne_loop hT i)⟩
      rcases hI.eq_of_node hT (h' := (e, b)) hb with e' | e' | e' <;>
        obtain rfl := congrArg Prod.fst e'
      · exact .inl rfl
      · exact .inr (.inl l.label_mem_edges)
      · exact .inr (.inr r.label_mem_edges)
    · have := mem_of_side hT.2.1 hl
      exact ⟨fun e he b hb => .inr (.inl (this.1 e he b hb)), fun i hi => .inl (this.2 i hi)⟩
    · have := mem_of_side hT.2.2.1 hr
      exact ⟨fun e he b hb => .inr (.inr (this.1 e he b hb)), fun i hi => .inr (this.2 i hi)⟩

/-- There is an edge that is not a loop, and trees hang from both its ends. -/
theorem exists_rootEdge (hg : 1 ≤ g) :
    ∃ L R : EdgeTree nE g, L.Hangs ends loop slot ∧ R.Hangs ends loop slot ∧
      R.label = (L.label.1, !L.label.2) := by
  obtain ⟨h, hv, hh⟩ : ∃ h : Fin nE × Bool,
      ends h.1 h.2 = ends (loop ⟨0, hg⟩) false ∧ h.1 ∉ Set.range loop := by
    by_contra hc
    push Not at hc
    have hsub : (univ.filter fun h : Fin nE × Bool =>
        ends h.1 h.2 = ends (loop ⟨0, hg⟩) false) ⊆
          ({(loop ⟨0, hg⟩, false), (loop ⟨0, hg⟩, true)} : Finset _) := fun h hm => by
      simp only [mem_filter, mem_univ, true_and] at hm
      obtain ⟨j, hj⟩ := hc h hm
      by_contra hne
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
      have hj0 : j ≠ ⟨0, hg⟩ := fun e => by
        obtain ⟨e', b⟩ := h
        subst e
        cases b <;> simp [hj] at hne
      have hsub4 : ({(loop j, false), (loop j, true), (loop ⟨0, hg⟩, false),
          (loop ⟨0, hg⟩, true)} : Finset (Fin nE × Bool)) ⊆
            univ.filter fun k => ends k.1 k.2 = ends (loop ⟨0, hg⟩) false := by
        intro k hk
        have hjv : ends (loop j) false = ends (loop ⟨0, hg⟩) false := by
          rw [← hI.ends_loop j h.2, hj, hm]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        simp only [mem_filter, mem_univ, true_and]
        rcases hk with rfl | rfl | rfl | rfl <;> simp only [hI.ends_loop, hjv]
      have := card_le_card hsub4
      rw [hI.card_ends, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
        card_singleton] at this
      · omega
      all_goals simp [hI.loop_injective.eq_iff, hj0]
    have := card_le_card hsub
    rw [hI.card_ends] at this
    have := card_le_two (a := ((loop ⟨0, hg⟩, false) : Fin nE × Bool)) (b := (loop ⟨0, hg⟩, true))
    omega
  obtain ⟨L, hL, hL'⟩ := hI.exists_hangs h hh
  obtain ⟨R, hR, hR'⟩ := hI.exists_hangs (h.1, !h.2) hh
  exact ⟨L, R, hL', hR', by rw [hR, hL]⟩

/-- Every vertex is beyond one of the two ends of an edge. -/
theorem side_or {e : Fin nE} (he : e ∉ Set.range loop) (b : Bool) (x : Fin nV) :
    Side ends loop (e, b) x ∨ Side ends loop (e, !b) x := by
  induction hI.connected (ends e b) x with
  | refl => exact .inl .refl
  | @tail y z _ hs ih =>
    obtain ⟨e', he', b', h1, h2⟩ := hs
    by_cases hee : e' = e
    · subst hee
      rcases bool_cases b b' with rfl | rfl
      · exact .inr (h2 ▸ ReflTransGen.refl)
      · exact .inl (by rw [Bool.not_not] at h2; exact h2 ▸ ReflTransGen.refl)
    · exact ih.imp (·.tail ⟨e', ⟨he', hee⟩, b', h1, h2⟩) (·.tail ⟨e', ⟨he', hee⟩, b', h1, h2⟩)

variable {L R : EdgeTree nE g} (hL : L.Hangs ends loop slot) (hR : R.Hangs ends loop slot)
  (hLR : R.label = (L.label.1, !L.label.2))
include hL hR hLR

/-- The loops at the leaves of the two trees of an edge are all different. -/
theorem leaves_nodup : (L.leaves ++ R.leaves).Nodup := by
  refine List.nodup_append.2 ⟨(hI.nodup hL).2, (hI.nodup hR).2, ?_⟩
  intro i hi i' hi' heq
  subst heq
  have h1 := (hI.side_of_mem hL).2 i hi
  have h2 := (hI.side_of_mem hR).2 i hi'
  rw [hLR] at h2
  exact hI.not_reach hL.label_notMem L.label.2 (h1.trans (reach_symm h2))

/-- Every loop is a leaf of one of the two trees of an edge. -/
theorem mem_leaves (i : Fin g) : i ∈ L.leaves ++ R.leaves := by
  rw [List.mem_append]
  rcases hI.side_or hL.label_notMem L.label.2 (ends (loop i) false) with h | h
  · exact .inl ((hI.mem_of_side hL h).2 i rfl)
  · exact .inr ((hI.mem_of_side hR (hLR ▸ h)).2 i rfl)

/-- Every edge that is not a loop is in one of the two trees of an edge. -/
theorem mem_edges_or {e : Fin nE} (he : e ∉ Set.range loop) : e ∈ L.edges ∨ e ∈ R.edges := by
  rcases hI.side_or hL.label_notMem L.label.2 (ends e false) with h | h
  · exact .inl ((hI.mem_of_side hL h).1 e he false rfl)
  · exact .inr ((hI.mem_of_side hR (hLR ▸ h)).1 e he false rfl)

/-- The two trees of an edge share that edge alone. -/
theorem eq_of_mem_edges {e : Fin nE} (h1 : e ∈ L.edges) (h2 : e ∈ R.edges) : e = L.label.1 := by
  by_contra hne
  have a := (hI.side_of_mem hL).1 e h1 hne false
  have b := (hI.side_of_mem hR).1 e h2 (by rw [hLR]; exact hne) false
  rw [hLR] at b
  exact hI.not_reach hL.label_notMem L.label.2 (a.trans (reach_symm b))

end LollipopIncidence

end Canon

end
