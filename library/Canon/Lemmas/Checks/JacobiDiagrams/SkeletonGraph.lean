/-
Tangle Jacobi diagrams as graphs that contain their skeleton.
-/
import Canon.Lemmas.Checks.JacobiDiagrams.CyclicList
import Canon.Lemmas.Checks.JacobiDiagrams.DiagramsOfGraph
import Canon.Lemmas.Jacobi.StrandResolution.Bijective

/-!
# Tangle Jacobi diagrams as graphs with a skeleton

Chmutov, Duzhin and Mostovoy draw a tangle Jacobi diagram as a single graph, which contains its
skeleton `X`: the circles and intervals of `X` run through the graph in their directions, legs end
on them, every trivalent vertex off `X` carries a cyclic order, a univalent vertex is an end of an
interval, and no piece of the graph lies apart from `X`. `Jacobi.TangleDiagram` records the part off
`X` and lists, for each component of `X`, the vertices on it. Here is the graph of such a record;
that every tangle Jacobi diagram arises, and when two records give isomorphic graphs, is proved in
`Canon.Lemmas.Checks.JacobiDiagrams.SkeletonGraphListing` and
`Canon.Lemmas.Checks.JacobiDiagrams.SkeletonGraphIso`.

## Main definitions

* `Checks.SkeletonGraph.Graph circle`: tangle Jacobi diagrams, as graphs with a subgraph.
* `Checks.SkeletonGraph.Graph.Iso`: isomorphisms that preserve the skeleton and the cyclic orders.
* `Checks.SkeletonGraph.Graph.ofTangle`: the graph of a `Jacobi.TangleDiagram`.

## See more

* S. Chmutov, S. Duzhin, J. Mostovoy, *Introduction to Vassiliev knot invariants*, §5.10.1
-/

namespace Checks.SkeletonGraph

open Jacobi Jacobi.Diagram
open Jacobi.StrandResolution (mem_legs_siteOf siteOf siteOf_eq)

variable {S : Type}

/-- A tangle Jacobi diagram whose skeleton `X` has the components `S`, of which those with
`circle s = true` are oriented circles and the others oriented intervals: a finite graph in which
`X` is drawn with its directions and whose vertices have valence one or three.
The graph is given by its half-edges, and `side` tells which of them lie on `X`.  A circle of `X`
on which there is no vertex has no half-edges. -/
structure Graph (circle : S → Bool) where
  /-- The vertices. -/
  Vertex : Type
  /-- The half-edges. -/
  Half : Type
  [finite_half : Finite Half]
  /-- The vertex at which a half-edge ends. -/
  vertex : Half → Vertex
  /-- The other half of the edge. -/
  mate : Half → Half
  mate_mate : ∀ h, mate (mate h) = h
  mate_ne : ∀ h, mate h ≠ h
  /-- Each vertex is univalent or trivalent. -/
  valence : ∀ n, {h | vertex h = n}.ncard = 1 ∨ {h | vertex h = n}.ncard = 3
  /-- The component of `X` on which a half-edge lies, with `true` if the orientation of `X` leads
  from the vertex into the half-edge and `false` if it leads to the vertex; `none` for a half-edge
  that is not on `X`. -/
  side : Half → Option (S × Bool)
  /-- An edge that lies on `X` leaves one of its ends and arrives at the other. -/
  side_mate : ∀ h, side (mate h) = (side h).map fun p => (p.1, !p.2)
  /-- At a trivalent vertex on `X` one half-edge of `X` arrives, one leaves, and the third half-edge
  is not on `X`. -/
  side_of_ncard : ∀ h s b, side h = some (s, b) → {x | vertex x = vertex h}.ncard = 3 →
    ∃ h' a, side h' = some (s, !b) ∧ side a = none ∧ {x | vertex x = vertex h} = {h, h', a}
  /-- There are no univalent vertices other than the boundary points of `X`. -/
  side_ne_none : ∀ h, {x | vertex x = vertex h}.ncard = 1 → side h ≠ none
  /-- An interval of `X` starts at one boundary point and ends at another. -/
  existsUnique_end : ∀ s, circle s = false → ∀ b,
    ∃! h, side h = some (s, b) ∧ {x | vertex x = vertex h}.ncard = 1
  /-- A circle of `X` has no boundary points. -/
  ncard_of_circle : ∀ h s b, side h = some (s, b) → circle s = true →
    {x | vertex x = vertex h}.ncard = 3
  /-- The components of `X` are connected. -/
  connected : ∀ s h h', (side h).map Prod.fst = some s → (side h').map Prod.fst = some s →
    Relation.ReflTransGen (fun x y => (side y).map Prod.fst = some s ∧
      (y = mate x ∨ vertex y = vertex x)) h h'
  /-- Each connected component of the graph contains a component of `X`. -/
  component : ∀ h, ∃ h', side h' ≠ none ∧
    Relation.ReflTransGen (fun x y => y = mate x ∨ vertex y = vertex x) h h'
  /-- The half-edge that follows a half-edge in the cyclic order at its vertex; at a vertex on `X`
  there is no such order, and a half-edge is sent to itself. -/
  next : Equiv.Perm Half
  isCycleOn_next : ∀ n, (∀ h, vertex h = n → side h = none) → next.IsCycleOn {h | vertex h = n}
  next_eq : ∀ h h', vertex h' = vertex h → side h' ≠ none → next h = h

namespace Graph

variable {circle : S → Bool}

/-- An equivalence of tangle Jacobi diagrams: an isomorphism of graphs that preserves the skeleton
and the cyclic orders at the vertices off the skeleton. -/
structure Iso (G K : Graph circle) where
  /-- The bijection of the vertices. -/
  onVertex : G.Vertex ≃ K.Vertex
  /-- The bijection of the half-edges. -/
  onHalf : G.Half ≃ K.Half
  vertex_onHalf : ∀ h, K.vertex (onHalf h) = onVertex (G.vertex h)
  mate_onHalf : ∀ h, K.mate (onHalf h) = onHalf (G.mate h)
  side_onHalf : ∀ h, K.side (onHalf h) = G.side h
  next_onHalf : ∀ h, K.next (onHalf h) = onHalf (G.next h)

section OfTangle

variable (circle)

/-- The points of a skeleton that has been closed up: the legs, and for each interval one more point
where its two ends are joined. -/
abbrev Point (D : TangleDiagram S) : Type :=
  D.L ⊕ {s : S // circle s = false}

/-- The component on which a point lies. -/
noncomputable def pointSite (D : TangleDiagram S) : Point circle D → S :=
  Sum.elim (siteOf D) Subtype.val

open Classical in
/-- The points on a component in the order in which its orientation meets them; on an interval the
list begins with the joined ends. -/
noncomputable def ring (D : TangleDiagram S) (s : S) : List (Point circle D) :=
  if h : circle s = false then Sum.inr ⟨s, h⟩ :: (D.legs s).map Sum.inl else (D.legs s).map Sum.inl

/-- The list of a component contains the points that lie on it. -/
theorem mem_ring {D : TangleDiagram S} {s : S} {p : Point circle D} :
    p ∈ ring circle D s ↔ pointSite circle D p = s := by
  unfold ring
  rcases p with l | ⟨t, ht⟩
  · have h : l ∈ D.legs s ↔ siteOf D l = s :=
      ⟨siteOf_eq, fun h => h ▸ mem_legs_siteOf D l⟩
    split <;> simp [pointSite, h]
  · split
    · simp [pointSite, eq_comm]
    · next h => simpa [pointSite] using fun hts : t = s => h (hts ▸ ht)

/-- The list of a component contains each point once. -/
theorem ring_nodup (D : TangleDiagram S) (s : S) : (ring circle D s).Nodup := by
  unfold ring
  split
  · exact List.nodup_cons.2 ⟨by simp, (D.legs_nodup s).map Sum.inl_injective⟩
  · exact (D.legs_nodup s).map Sum.inl_injective

open Classical in
/-- The next point on the closed-up skeleton. -/
noncomputable def succ (D : TangleDiagram S) : Equiv.Perm (Point circle D) where
  toFun p := (ring circle D (pointSite circle D p)).formPerm p
  invFun p := (ring circle D (pointSite circle D p)).formPerm.symm p
  left_inv p := by
    have h : pointSite circle D ((ring circle D (pointSite circle D p)).formPerm p) =
        pointSite circle D p :=
      (mem_ring circle).1 (List.formPerm_apply_mem_of_mem ((mem_ring circle).2 rfl))
    simp only [h, Equiv.symm_apply_apply]
  right_inv p := by
    have h : pointSite circle D ((ring circle D (pointSite circle D p)).formPerm.symm p) =
        pointSite circle D p := by
      refine (mem_ring circle).1 (List.mem_of_formPerm_apply_mem ?_)
      rw [Equiv.apply_symm_apply]
      exact (mem_ring circle).2 rfl
    simp only [h, Equiv.apply_symm_apply]

open Classical in
/-- The next point on the closed-up skeleton lies on the same component. -/
theorem pointSite_succ (D : TangleDiagram S) (p : Point circle D) :
    pointSite circle D (succ circle D p) = pointSite circle D p :=
  (mem_ring circle).1 (List.formPerm_apply_mem_of_mem ((mem_ring circle).2 rfl))

/-- The half-edges of the graph of a diagram: those of its part off the skeleton, and for each point
of the closed-up skeleton the half-edge by which the orientation leaves it, with `true`, and the one
by which it arrives. -/
abbrev TangleHalf (D : TangleDiagram S) : Type :=
  HalfEdge D.V D.L ⊕ Point circle D × Bool

/-- The vertices of the graph of a diagram: its trivalent vertices and legs, and the two ends of
each interval, the one where the orientation starts with `true`. -/
abbrev TangleVertex (D : TangleDiagram S) : Type :=
  (D.V ⊕ D.L) ⊕ {s : S // circle s = false} × Bool

/-- The vertex at which a half-edge ends. -/
def tangleVertex (D : TangleDiagram S) : TangleHalf circle D → TangleVertex circle D
  | Sum.inl x => Sum.inl (vertexOf x)
  | Sum.inr (Sum.inl l, _) => Sum.inl (Sum.inr l)
  | Sum.inr (Sum.inr s, b) => Sum.inr (s, b)

/-- The other half of an edge: on the skeleton an edge leads from each point to the next one. -/
noncomputable def tangleMate (D : TangleDiagram S) : TangleHalf circle D → TangleHalf circle D
  | Sum.inl x => Sum.inl (D.graph.pair x)
  | Sum.inr (p, true) => Sum.inr (succ circle D p, false)
  | Sum.inr (p, false) => Sum.inr ((succ circle D).symm p, true)

/-- The component of the skeleton on which a half-edge lies, and its direction. -/
noncomputable def tangleSide (D : TangleDiagram S) : TangleHalf circle D → Option (S × Bool)
  | Sum.inl _ => none
  | Sum.inr (p, b) => some (pointSite circle D p, b)

variable {circle}

/-- The half-edges at a trivalent vertex off the skeleton are those of the diagram at this
vertex. -/
theorem setOf_tangleVertex_inl_inl (D : TangleDiagram S) (v : D.V) :
    {h | tangleVertex circle D h = Sum.inl (Sum.inl v)} =
      Sum.inl '' {h | vertexOf h = Sum.inl v} := by
  ext h
  rcases h with h | ⟨l | s, b⟩ <;> simp [tangleVertex]

/-- The half-edges at a leg are that of the leg and the two of the skeleton at this point. -/
theorem setOf_tangleVertex_inl_inr (D : TangleDiagram S) (l : D.L) :
    {h | tangleVertex circle D h = Sum.inl (Sum.inr l)} =
      {Sum.inl (Sum.inr l), Sum.inr (Sum.inl l, true), Sum.inr (Sum.inl l, false)} := by
  ext h
  rcases h with (⟨v, i⟩ | m) | ⟨m | s, _ | _⟩ <;> simp [tangleVertex, vertexOf]

/-- At an end of an interval there is one half-edge. -/
theorem setOf_tangleVertex_inr (D : TangleDiagram S) (s : {s : S // circle s = false}) (b : Bool) :
    {h | tangleVertex circle D h = Sum.inr (s, b)} = {Sum.inr (Sum.inr s, b)} := by
  ext h
  rcases h with h | ⟨l | t, c⟩ <;> simp [tangleVertex]

/-- Trivalent vertices and legs are vertices of valence three of the graph. -/
theorem ncard_tangleVertex_inl (D : TangleDiagram S) (n : D.V ⊕ D.L) :
    {h | tangleVertex circle D h = Sum.inl n}.ncard = 3 := by
  rcases n with v | l
  · rw [setOf_tangleVertex_inl_inl, Set.ncard_image_of_injective _ Sum.inl_injective]
    exact UniTrivalentGraph.ncard_setOf_vertexOf_inl v
  · rw [setOf_tangleVertex_inl_inr, Set.ncard_eq_three]
    exact ⟨_, _, _, by simp, by simp, by simp, rfl⟩

/-- The ends of the intervals are vertices of valence one of the graph. -/
theorem ncard_tangleVertex_inr (D : TangleDiagram S) (n : {s : S // circle s = false} × Bool) :
    {h | tangleVertex circle D h = Sum.inr n}.ncard = 1 := by
  rw [setOf_tangleVertex_inr, Set.ncard_singleton]

/-- The half-edges at vertices of valence one are those at the ends of the intervals. -/
theorem ncard_eq_one_iff {D : TangleDiagram S} {h : TangleHalf circle D} :
    {x | tangleVertex circle D x = tangleVertex circle D h}.ncard = 1 ↔
      ∃ s b, h = Sum.inr (Sum.inr s, b) := by
  rcases h with h | ⟨l | s, b⟩
  · exact iff_of_false (fun h1 => absurd ((ncard_tangleVertex_inl D _).symm.trans h1) (by decide))
      (by simp)
  · exact iff_of_false (fun h1 => absurd ((ncard_tangleVertex_inl D _).symm.trans h1) (by decide))
      (by simp)
  · exact iff_of_true (ncard_tangleVertex_inr D _) ⟨s, b, rfl⟩

open Classical in
/-- The next point on the closed-up skeleton is the next one in the list of its component, and the
first one after the last. -/
theorem succ_apply {D : TangleDiagram S} {s : S} {p : Point circle D}
    (hp : pointSite circle D p = s) : succ circle D p = (ring circle D s).formPerm p := by
  subst hp
  rfl

/-- Only finitely many points lie on a component. -/
theorem finite_pointSite (D : TangleDiagram S) (s : S) : {p | pointSite circle D p = s}.Finite :=
  (List.finite_toSet (ring circle D s)).subset fun _ hp => (mem_ring circle).2 hp

/-- The passage to the next point runs through all the points on a component. -/
theorem isCycleOn_succ (D : TangleDiagram S) (s : S) :
    (succ circle D).IsCycleOn {p | pointSite circle D p = s} := by
  classical
  have hc := (ring_nodup circle D s).isCycleOn_formPerm
  have hset : {p | p ∈ ring circle D s} = {p | pointSite circle D p = s} :=
    Set.ext fun p => mem_ring circle
  rw [hset] at hc
  refine ⟨⟨fun p hp => (pointSite_succ circle D p).trans hp, (succ circle D).injective.injOn,
    fun p hp => ⟨(succ circle D).symm p, ?_, (succ circle D).apply_symm_apply p⟩⟩,
    fun p hp q hq => ?_⟩
  · have := pointSite_succ circle D ((succ circle D).symm p)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm.trans hp
  · obtain ⟨k, hk⟩ := hc.exists_pow_eq' (finite_pointSite D s) hp hq
    refine ⟨k, ?_⟩
    rw [zpow_natCast, ← hk]
    clear hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
      exact succ_apply (hc.1.mapsTo.perm_pow k hp)

/-- The half-edges on a component of the skeleton are joined by chains along the component. -/
theorem connected_tangle (D : TangleDiagram S) (s : S) (h h' : TangleHalf circle D)
    (hs : (tangleSide circle D h).map Prod.fst = some s)
    (hs' : (tangleSide circle D h').map Prod.fst = some s) :
    Relation.ReflTransGen (fun x y => (tangleSide circle D y).map Prod.fst = some s ∧
      (y = tangleMate circle D x ∨ tangleVertex circle D y = tangleVertex circle D x)) h h' := by
  set R : TangleHalf circle D → TangleHalf circle D → Prop := fun x y =>
    (tangleSide circle D y).map Prod.fst = some s ∧
      (y = tangleMate circle D x ∨ tangleVertex circle D y = tangleVertex circle D x)
  have hon : ∀ {p b}, pointSite circle D p = s →
      (tangleSide circle D (Sum.inr (p, b))).map Prod.fst = some s := fun h => congrArg some h
  -- a chain of half-edges on the component can be read backwards
  have hsymm : ∀ {x y}, (tangleSide circle D x).map Prod.fst = some s →
      Relation.ReflTransGen R x y → Relation.ReflTransGen R y x := by
    intro x y hx hxy
    induction hxy with
    | refl => exact .refl
    | @tail y z hxy hyz ih =>
      have hy : (tangleSide circle D y).map Prod.fst = some s := by
        rcases hxy.cases_tail with h | ⟨w, -, h⟩
        · exact h ▸ hx
        · exact h.1
      refine Relation.ReflTransGen.head ⟨hy, ?_⟩ ih
      rcases hyz.2 with h | h
      · refine Or.inl ?_
        rw [h]
        rcases y with y | ⟨p, _ | _⟩
        · exact congrArg Sum.inl (D.graph.pair_pair y).symm
        · exact congrArg (fun q => Sum.inr (q, false)) ((succ circle D).apply_symm_apply p).symm
        · exact congrArg (fun q => Sum.inr (q, true)) ((succ circle D).symm_apply_apply p).symm
      · exact Or.inr h.symm
  -- the half-edge that arrives at the next point is joined to that which leaves a point
  have hstep : ∀ {p}, pointSite circle D p = s →
      Relation.ReflTransGen R (Sum.inr (p, true)) (Sum.inr (succ circle D p, false)) := fun h =>
    .single ⟨hon ((pointSite_succ circle D _).trans h), Or.inl rfl⟩
  -- a point of the component from which the orientation leads to all the others
  obtain ⟨p₀, hp₀, hend⟩ : ∃ p₀, pointSite circle D p₀ = s ∧
      ∀ t, pointSite circle D (Sum.inr t) = s → Sum.inr t = p₀ := by
    by_cases hc : circle s = false
    · exact ⟨Sum.inr ⟨s, hc⟩, rfl, fun t ht => congrArg Sum.inr (Subtype.ext ht)⟩
    · rcases h with x | ⟨p, b⟩
      · cases hs
      · exact ⟨p, Option.some.inj hs, fun t ht => absurd (ht ▸ t.2) hc⟩
  have hk : ∀ k : ℕ, pointSite circle D (((succ circle D) ^ k) p₀) = s := fun k =>
    (isCycleOn_succ D s).1.mapsTo.perm_pow k hp₀
  have hchain : ∀ k : ℕ, Relation.ReflTransGen R (Sum.inr (p₀, true))
      (Sum.inr (((succ circle D) ^ (k + 1)) p₀, false)) := by
    intro k
    induction k with
    | zero => exact hstep hp₀
    | succ k ih =>
      have hq := hk (k + 1)
      rw [pow_succ', Equiv.Perm.mul_apply]
      generalize ((succ circle D) ^ (k + 1)) p₀ = q at ih hq
      rcases q with l | t
      · exact (ih.tail ⟨hon hq, Or.inr rfl⟩ :
          Relation.ReflTransGen R _ (Sum.inr (Sum.inl l, true))).trans (hstep hq)
      · rw [hend t hq]
        exact hstep hp₀
  have hall : ∀ x, (tangleSide circle D x).map Prod.fst = some s →
      Relation.ReflTransGen R (Sum.inr (p₀, true)) x := by
    have harrive : ∀ p, pointSite circle D p = s →
        Relation.ReflTransGen R (Sum.inr (p₀, true)) (Sum.inr (p, false)) := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := (isCycleOn_succ D s).1.surjOn hp
      obtain ⟨k, rfl⟩ := (isCycleOn_succ D s).exists_pow_eq' (finite_pointSite D s) hp₀ hq
      have := hchain k
      rwa [pow_succ', Equiv.Perm.mul_apply] at this
    rintro (x | ⟨p, _ | _⟩) hx
    · cases hx
    · exact harrive p (Option.some.inj hx)
    · exact (harrive _ ((pointSite_succ circle D p).trans (Option.some.inj hx))).tail
        ⟨hx, Or.inl (congrArg (fun q => Sum.inr (q, true))
          ((succ circle D).symm_apply_apply p).symm)⟩
  exact (hsymm (hon hp₀) (hall h hs)).trans (hall h' hs')

/-- Every half-edge is joined by a chain of half-edges to one on the skeleton. -/
theorem component_tangle (D : TangleDiagram S) (h : TangleHalf circle D) :
    ∃ h', tangleSide circle D h' ≠ none ∧ Relation.ReflTransGen (fun x y =>
      y = tangleMate circle D x ∨ tangleVertex circle D y = tangleVertex circle D x) h h' := by
  set R : TangleHalf circle D → TangleHalf circle D → Prop := fun x y =>
    y = tangleMate circle D x ∨ tangleVertex circle D y = tangleVertex circle D x
  have hlink : ∀ {a b : D.V ⊕ D.L}, D.graph.Linked a b → ∀ x, vertexOf x = a →
      ∃ y, vertexOf y = b ∧ Relation.ReflTransGen R (Sum.inl x) (Sum.inl y) := by
    intro a b hab
    induction hab with
    | refl => exact fun x hx => ⟨x, hx, .refl⟩
    | tail _ hbc ih =>
      intro x hx
      obtain ⟨y, hy, hxy⟩ := ih x hx
      obtain ⟨z, hz, hz'⟩ := hbc
      have h1 : R (Sum.inl y) (Sum.inl z) := Or.inr (congrArg Sum.inl (hz.trans hy.symm))
      have h2 : R (Sum.inl z) (Sum.inl (D.graph.pair z)) := Or.inl rfl
      exact ⟨D.graph.pair z, hz', (hxy.tail h1).tail h2⟩
  have hleg : ∀ (x : HalfEdge D.V D.L) (l : D.L), vertexOf x = Sum.inr l →
      R (Sum.inl x) (Sum.inr (Sum.inl l, true)) := fun x l hx => Or.inr (congrArg Sum.inl hx.symm)
  rcases h with x | y
  · rcases hx : vertexOf x with v | l
    · obtain ⟨l, hl⟩ := D.linked_leg v
      obtain ⟨y, hy, hxy⟩ := hlink hl x hx
      exact ⟨Sum.inr (Sum.inl l, true), Option.some_ne_none _, hxy.tail (hleg y l hy)⟩
    · exact ⟨Sum.inr (Sum.inl l, true), Option.some_ne_none _, .single (hleg x l hx)⟩
  · exact ⟨Sum.inr y, Option.some_ne_none _, .refl⟩

/-- A permutation that runs through a set still does so when it is extended by the identity to a
disjoint union. -/
theorem isCycleOn_sumCongr {α β : Type*} {σ : Equiv.Perm α} {s : Set α} (h : σ.IsCycleOn s) :
    Equiv.Perm.IsCycleOn (Equiv.sumCongr σ (Equiv.refl β)) (Sum.inl '' s) := by
  refine ⟨⟨?_, (Equiv.injective _).injOn, ?_⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, h.1.mapsTo hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := h.1.surjOn hx
    exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨k, rfl⟩ := h.2 hx hy
    refine ⟨k, ?_⟩
    have := map_zpow (Equiv.Perm.sumCongrHom α β) (σ, 1) k
    exact (congrArg (fun τ : Equiv.Perm (α ⊕ β) => τ (Sum.inl x)) this).symm

variable (circle) in
/-- The graph with skeleton that a diagram presents. -/
noncomputable def ofTangle [Finite S] (D : TangleDiagram S) : Graph circle where
  Vertex := TangleVertex circle D
  Half := TangleHalf circle D
  vertex := tangleVertex circle D
  mate := tangleMate circle D
  mate_mate := by
    rintro (x | ⟨p, _ | _⟩)
    · exact congrArg Sum.inl (D.graph.pair_pair x)
    · exact congrArg (fun q => Sum.inr (q, false)) ((succ circle D).apply_symm_apply p)
    · exact congrArg (fun q => Sum.inr (q, true)) ((succ circle D).symm_apply_apply p)
  mate_ne := by
    rintro (x | ⟨p, _ | _⟩)
    · exact fun h => D.graph.pair_ne x (Sum.inl_injective h)
    · simp [tangleMate]
    · simp [tangleMate]
  valence := by
    rintro (n | n)
    · exact Or.inr (ncard_tangleVertex_inl D n)
    · exact Or.inl (ncard_tangleVertex_inr D n)
  side := tangleSide circle D
  side_mate := by
    rintro (x | ⟨p, _ | _⟩)
    · rfl
    · have h := pointSite_succ circle D ((succ circle D).symm p)
      rw [Equiv.apply_symm_apply] at h
      exact congrArg (fun s => some (s, true)) h.symm
    · exact congrArg (fun s => some (s, false)) (pointSite_succ circle D p)
  side_of_ncard := by
    rintro (x | ⟨l | t, c⟩) s b h h3
    · cases h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨Sum.inr (Sum.inl l, !c), Sum.inl (Sum.inr l), rfl, rfl, ?_⟩
      refine (setOf_tangleVertex_inl_inr D l).trans ?_
      cases c
      · ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Bool.not_false]
        tauto
      · ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Bool.not_true]
        tauto
    · exact absurd ((ncard_tangleVertex_inr D (t, c)).symm.trans h3) (by decide)
  side_ne_none := by
    intro h h1
    obtain ⟨s, b, rfl⟩ := ncard_eq_one_iff.1 h1
    exact Option.some_ne_none _
  existsUnique_end := by
    intro s hs b
    refine ⟨Sum.inr (Sum.inr ⟨s, hs⟩, b), ⟨rfl, ncard_tangleVertex_inr D (_, b)⟩, ?_⟩
    rintro h ⟨h1, h2⟩
    obtain ⟨t, c, rfl⟩ := ncard_eq_one_iff.1 h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
    rfl
  ncard_of_circle := by
    rintro (x | ⟨l | t, c⟩) s b h hs
    · cases h
    · exact ncard_tangleVertex_inl D (Sum.inr l)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact absurd (t.2.symm.trans hs) (by decide)
  connected := connected_tangle D
  component := component_tangle D
  next := Equiv.sumCongr UniTrivalentGraph.rotate (Equiv.refl _)
  isCycleOn_next := by
    rintro ((v | l) | ⟨s, b⟩) h
    · rw [setOf_tangleVertex_inl_inl]
      exact isCycleOn_sumCongr (UniTrivalentGraph.isCycleOn_rotate (Sum.inl v))
    · exact absurd (h (Sum.inr (Sum.inl l, true)) rfl) (Option.some_ne_none _)
    · exact absurd (h (Sum.inr (Sum.inr s, b)) rfl) (Option.some_ne_none _)
  next_eq := by
    rintro (x | x) h' hv hs
    · rcases h' with y | ⟨l | t, c⟩
      · exact absurd rfl hs
      · have hx : vertexOf x = Sum.inr l := (Sum.inl_injective hv).symm
        have : x ∈ ({Sum.inr l} : Set (HalfEdge D.V D.L)) :=
          UniTrivalentGraph.setOf_vertexOf_inr l ▸ hx
        rw [Set.mem_singleton_iff.1 this]
        rfl
      · cases hv
    · rfl

end OfTangle

end Graph

end Checks.SkeletonGraph
