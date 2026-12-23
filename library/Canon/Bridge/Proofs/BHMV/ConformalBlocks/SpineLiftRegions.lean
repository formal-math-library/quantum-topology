import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SideOrbits
import Canon.Other.Proofs.TQFT.BHMV.ConformalBlocks

/-!
# The vertices of a spine with chosen lifts of its edges and the pieces of the surface

A trivalent graph whose lifted edges are matched with the lifted planes, so that a lifted edge
meets only its own plane, has the stars of the lifted pieces of the surface cut along the
boundaries of the planes, also when an edge meets its plane several times. This adapts
`Canon.RegionLifts.SpineData`, which asks every edge to cross its plane once.

## Main results

* `Canon.RegionLifts.SpineLiftData.exists_vertex_of_region`
* `Canon.RegionLifts.SpineLiftData.exists_region_of_vertex`
-/

noncomputable section

open Set Filter Topology Relation
open scoped unitInterval

namespace Canon.RegionLifts

variable {F X E : Type*} [TopologicalSpace F] [TopologicalSpace X] [TopologicalSpace E] {n : ℕ}

/-- A graph without circles whose lifted edges are matched with the lifted planes of a cut level,
with connected lifts. -/
structure SpineLiftData (D : LevelPieces F X n) {p : E → X} (hp : IsCoveringMap p) where
  /-- The graph. -/
  graph : EmbeddedTrivalentGraph X
  /-- The edge of each plane. -/
  dual : Fin n ≃ Fin graph.numEdges
  ends_ne_none : ∀ e, graph.ends e ≠ none
  nonempty_vertex : Nonempty (Fin graph.numVertices)
  /-- The lifted edge of each lifted plane. -/
  edgeLift : D.Edge p → C(I, E)
  p_edgeLift : ∀ e t, p (edgeLift e t) = graph.edge (dual e.1) t
  exists_edgeLift_eq : ∀ i {L : C(I, E)}, p ∘ L = graph.edge (dual i) →
    ∃ e : D.Edge p, e.1 = i ∧ edgeLift e = L
  edgeLift_injective : Function.Injective edgeLift
  eq_of_edgeLift_mem : ∀ {h e : D.Edge p} {t : I},
    edgeLift h t ∈ range (D.discLift hp e) → h = e
  connected : ∀ u v : {z : E // p z ∈ range graph.vertex}, ReflTransGen (fun a b =>
    ∃ (i : Fin graph.numEdges) (L : C(I, E)), p ∘ L = graph.edge i ∧
      ((L 0 = a.1 ∧ L 1 = b.1) ∨ (L 0 = b.1 ∧ L 1 = a.1))) u v

namespace SpineLiftData

variable {D : LevelPieces F X n} {p : E → X} {hp : IsCoveringMap p} (S : SpineLiftData D hp)

/-- The ends of the edges are vertices. -/
lemma edge_end_mem (i : Fin S.graph.numEdges) (b : Bool) :
    S.graph.edge i (bif b then 1 else 0) ∈ range S.graph.vertex := by
  rcases he : S.graph.ends i with _ | ⟨u, v⟩
  · exact absurd he (S.ends_ne_none i)
  · obtain ⟨h0, h1⟩ := S.graph.edge_ends _ _ _ he
    cases b
    · exact ⟨u, h0.symm⟩
    · exact ⟨v, h1.symm⟩

/-- The vertices of the lifted graph. -/
abbrev Vertex : Type _ := {z : E // p z ∈ range S.graph.vertex}

/-- The two ends of a lifted edge. -/
def endPoint (e : D.Edge p) (b : Bool) : S.Vertex :=
  ⟨S.edgeLift e (bif b then 1 else 0), by rw [S.p_edgeLift]; exact S.edge_end_mem _ b⟩

/-- Along a lifted edge other than the one of `e` the side of `e` does not change. -/
lemma sideAt_endPoint {h e : D.Edge p} (hne : h ≠ e) (b b' : Bool) :
    D.sideAt hp e (S.endPoint h b).1 = D.sideAt hp e (S.endPoint h b').1 := by
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, left_mem_Icc.2 zero_le_one⟩)
  refine D.sideAt_eq_of_joinedIn hp e ⟨(PathConnectedSpace.somePath (bif b then (1 : I) else 0)
    (bif b' then 1 else 0)).map (S.edgeLift h).continuous, fun t ht => ?_⟩
  exact hne (S.eq_of_edgeLift_mem ht)

/-- The lifted edge at a half edge of a lifted vertex. -/
lemma exists_edge_at (z : S.Vertex) {v : Fin S.graph.numVertices} (hv : S.graph.vertex v = p z.1)
    (h : {h // S.graph.endVertex h = some v}) :
    ∃ e : D.Edge p, S.dual e.1 = h.1.1 ∧ S.endPoint e h.1.2 = z := by
  have : SimplyConnectedSpace I := by
    have := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
    infer_instance
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨⟨i, b⟩, hh⟩ := h
  obtain ⟨j, rfl⟩ := S.dual.surjective i
  have hend : S.graph.edge (S.dual j) (bif b then 1 else 0) = p z.1 := by
    rcases he : S.graph.ends (S.dual j) with _ | ⟨u, w⟩
    · exact absurd he (S.ends_ne_none _)
    simp only [EmbeddedTrivalentGraph.endVertex, he, Option.map_some, Option.some.injEq] at hh
    obtain ⟨h0, h1⟩ := S.graph.edge_ends _ _ _ he
    subst hh
    cases b
    · exact h0.trans hv
    · exact h1.trans hv
  obtain ⟨L, ⟨hLz, hL⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts (S.graph.edge (S.dual j)) _ z.1 hend.symm
  obtain ⟨e, he, heL⟩ := S.exists_edgeLift_eq j hL
  refine ⟨e, by rw [he], Subtype.ext ?_⟩
  show S.edgeLift e _ = z.1
  rw [heL]
  exact hLz

/-- The vertex below a lifted vertex. -/
def base (z : S.Vertex) : Fin S.graph.numVertices := z.2.choose

lemma vertex_base (z : S.Vertex) : S.graph.vertex (S.base z) = p z.1 := z.2.choose_spec

/-- The lifted edge at a half edge. -/
def edgeAt (z : S.Vertex) (h : {h // S.graph.endVertex h = some (S.base z)}) : D.Edge p :=
  (S.exists_edge_at z (S.vertex_base z) h).choose

lemma edgeAt_spec (z : S.Vertex) (h : {h // S.graph.endVertex h = some (S.base z)}) :
    S.dual (S.edgeAt z h).1 = h.1.1 ∧ S.endPoint (S.edgeAt z h) h.1.2 = z :=
  (S.exists_edge_at z (S.vertex_base z) h).choose_spec

/-- The edges at a lifted vertex. -/
def star (z : S.Vertex) : Finset (D.Edge p) := by
  classical
  exact Finset.univ.image (S.edgeAt z)

theorem mem_star_iff (z : S.Vertex) (e : D.Edge p) :
    e ∈ S.star z ↔ ∃ b, S.endPoint e b = z := by
  classical
  simp only [star, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨h, he⟩ => ⟨h.1.2, he ▸ (S.edgeAt_spec z h).2⟩, fun ⟨b, hb⟩ => ?_⟩
  have hh : S.graph.endVertex (S.dual e.1, b) = some (S.base z) := by
    rcases he : S.graph.ends (S.dual e.1) with _ | ⟨u, w⟩
    · exact absurd he (S.ends_ne_none _)
    obtain ⟨h0, h1⟩ := S.graph.edge_ends _ _ _ he
    have hval := congrArg (fun y : S.Vertex => p y.1) hb
    simp only [endPoint, S.p_edgeLift, ← S.vertex_base z] at hval
    simp only [EmbeddedTrivalentGraph.endVertex, he, Option.map_some, Option.some.injEq]
    cases b
    · exact S.graph.vertex_injective (h0.symm.trans hval)
    · exact S.graph.vertex_injective (h1.symm.trans hval)
  refine ⟨⟨_, hh⟩, ?_⟩
  obtain ⟨h1, h2⟩ := S.edgeAt_spec z ⟨(S.dual e.1, b), hh⟩
  have hi := S.dual.injective h1
  set e' := S.edgeAt z ⟨(S.dual e.1, b), hh⟩
  have hconn : PreconnectedSpace I :=
    isPreconnected_iff_preconnectedSpace.1 (convex_Icc (0 : ℝ) 1).isPreconnected
  have hL : S.edgeLift e' = S.edgeLift e := ContinuousMap.ext (congrFun
    (hp.eq_of_comp_eq (S.edgeLift e').continuous (S.edgeLift e).continuous
      (funext fun t => by
        rw [Function.comp_apply, Function.comp_apply, S.p_edgeLift, S.p_edgeLift, hi])
      _ (congrArg Subtype.val (h2.trans hb.symm))))
  exact S.edgeLift_injective hL

variable [LocallyPathConnectedSpace F] [T2Space X] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E]
  (hsurj : Function.Surjective p)

include hsurj in
/-- Whether an intersection of sides holds infinitely many vertices of the lifted graph is told
by the lifted pieces. -/
theorem finite_quadrant_iff (e f : D.Edge p) (a b : Bool) :
    {z : S.Vertex | D.sideAt hp e z.1 = a ∧ D.sideAt hp f z.1 = b}.Finite ↔
      ((D.sideSystem hp).quadrant e a f b).Finite := by
  have := S.nonempty_vertex
  choose z hz using fun v : Fin S.graph.numVertices => hsurj (S.graph.vertex v)
  choose c hc using fun r => hsurj (D.lvl (D.centre r))
  have := D.fintypeRegion
  have : Nonempty D.Region := by
    obtain ⟨v⟩ := S.nonempty_vertex
    have hpos : 0 < Nat.card {h // S.graph.endVertex h = some v} := by
      rw [show Nat.card {h // S.graph.endVertex h = some v} = 3 from S.graph.trivalent v]; simp
    obtain ⟨⟨⟨i, -⟩, -⟩⟩ := (Nat.card_pos_iff.1 hpos).1
    exact ⟨D.sideRegion (S.dual.symm i, true)⟩
  obtain ⟨r₀⟩ := (inferInstance : Nonempty D.Region)
  rw [D.finite_iff_of_orbits hp (fun w : S.Vertex => w.1) Subtype.val_injective z
    (fun w => by obtain ⟨v, hv⟩ := w.2; exact ⟨v, hv.symm.trans (hz v).symm⟩)
    (fun v g => ⟨⟨g • z v, v, ((g.2 _).trans (hz v)).symm⟩, rfl⟩) (c r₀)]
  refine (D.finite_iff_of_orbits hp (fun w : D.Vertex p => w.2.1) (fun u w huw => ?_) c
    (fun w => ⟨w.1, w.2.2.trans (hc w.1).symm⟩)
    (fun r g => ⟨⟨r, g • c r, (g.2 _).trans (hc r)⟩, rfl⟩) (c r₀)).symm
  obtain ⟨r, a⟩ := u
  obtain ⟨r', a'⟩ := w
  have huw : a.1 = a'.1 := huw
  have hlvl : D.lvl (D.centre r) = D.lvl (D.centre r') := by rw [← a.2, ← a'.2, huw]
  obtain rfl : r = r' :=
    D.eq_of_mem_region (D.centre_mem r) (D.lvl_injective hlvl ▸ D.centre_mem r')
  rw [Subtype.ext huw]

include hsurj in
/-- The two ends of a lifted edge lie on the two sides of its plane. -/
theorem sideAt_endPoint_ne (e : D.Edge p) :
    D.sideAt hp e (S.endPoint e false).1 ≠ D.sideAt hp e (S.endPoint e true).1 := by
  intro heq
  have hconst : ∀ u v : S.Vertex, D.sideAt hp e u.1 = D.sideAt hp e v.1 := by
    intro u v
    induction S.connected u v with
    | refl => rfl
    | tail _ hbc ih =>
      refine ih.trans ?_
      obtain ⟨i, L, hL, hends⟩ := hbc
      obtain ⟨j, rfl⟩ := S.dual.surjective i
      obtain ⟨e', -, rfl⟩ := S.exists_edgeLift_eq j hL
      have hb : ∀ b b', D.sideAt hp e (S.endPoint e' b).1 =
          D.sideAt hp e (S.endPoint e' b').1 := by
        rcases eq_or_ne e' e with rfl | hne
        · intro b b'
          cases b <;> cases b' <;> first | rfl | exact heq | exact heq.symm
        · exact S.sideAt_endPoint hne
      rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [← h0, ← h1]; exact hb false true
      · rw [← h0, ← h1]; exact hb true false
  classical
  obtain ⟨f, -, hfe⟩ := Finset.exists_mem_ne
    (s := D.star hp (D.edgeEnd hp e true)) (by rw [D.card_star]; omega) e
  have hsome : ∀ a : Bool, ∃ z : S.Vertex, D.sideAt hp e z.1 = a := by
    intro a
    by_contra hno
    simp only [not_exists] at hno
    have hfin : ∀ b, ((D.sideSystem hp).quadrant e a f b).Finite := fun b =>
      (S.finite_quadrant_iff hsurj e f a b).1
        ((Set.finite_empty).subset fun z hz => absurd hz.1 (hno z))
    exact (D.sideSystem hp).infinite_side e a
        (((hfin true).union (hfin false)).subset fun w hw => by
      change (D.sideSystem hp).side e w = a at hw
      cases hb : (D.sideSystem hp).side f w
      · exact .inr ⟨hw, hb⟩
      · exact .inl ⟨hw, hb⟩)
  obtain ⟨u, hu⟩ := hsome true
  obtain ⟨v, hv⟩ := hsome false
  exact absurd ((hu.symm.trans (hconst u v)).trans hv) (by simp)

include hsurj in
lemma edgeAt_injective (z : S.Vertex) : Function.Injective (S.edgeAt z) := by
  rintro ⟨⟨i, b⟩, hh⟩ ⟨⟨j, b'⟩, hh'⟩ he
  obtain ⟨h1, h2⟩ := S.edgeAt_spec z ⟨⟨i, b⟩, hh⟩
  obtain ⟨h1', h2'⟩ := S.edgeAt_spec z ⟨⟨j, b'⟩, hh'⟩
  rw [← he] at h1' h2'
  obtain rfl : i = j := h1.symm.trans h1'
  have hb : b = b' := by
    by_contra hne
    refine S.sideAt_endPoint_ne hsurj (S.edgeAt z ⟨(i, b), hh⟩) ?_
    cases b <;> cases b'
    · exact absurd rfl hne
    · rw [h2, h2']
    · rw [h2, h2']
    · exact absurd rfl hne
  subst hb
  rfl

/-- The cubic tree of the lifted graph. -/
def sideSystem : SideSystem S.Vertex (D.Edge p) where
  star := S.star
  side e z := D.sideAt hp e z.1
  card_star z := by
    classical
    rw [star, Finset.card_image_of_injective _ (S.edgeAt_injective hsurj z), Finset.card_univ,
      ← Nat.card_eq_fintype_card]
    exact S.graph.trivalent _
  exists_mem e := ⟨_, (S.mem_star_iff _ e).2 ⟨true, rfl⟩⟩
  exists_other {z e} he := by
    obtain ⟨b, rfl⟩ := (S.mem_star_iff z e).1 he
    refine ⟨S.endPoint e (!b), fun h => S.sideAt_endPoint_ne hsurj e ?_,
      (S.mem_star_iff _ e).2 ⟨!b, rfl⟩⟩
    cases b
    · rw [← h]; rfl
    · rw [← h]; rfl
  eq_of_mem {u v x e} hu hv hx huv := by
    obtain ⟨a, rfl⟩ := (S.mem_star_iff _ e).1 hu
    obtain ⟨b, rfl⟩ := (S.mem_star_iff _ e).1 hv
    obtain ⟨d, rfl⟩ := (S.mem_star_iff _ e).1 hx
    cases a <;> cases b <;> cases d <;> first | exact .inl rfl | exact .inr rfl |
      exact absurd rfl huv
  side_ne {u v e} hu hv huv := by
    obtain ⟨a, rfl⟩ := (S.mem_star_iff _ e).1 hu
    obtain ⟨b, rfl⟩ := (S.mem_star_iff _ e).1 hv
    have h := S.sideAt_endPoint_ne hsurj e
    cases a <;> cases b <;> first | exact absurd rfl huv | exact h | exact h.symm
  side_eq {u v e h} hu hv hne := by
    obtain ⟨a, rfl⟩ := (S.mem_star_iff _ h).1 hu
    obtain ⟨b, rfl⟩ := (S.mem_star_iff _ h).1 hv
    exact S.sideAt_endPoint hne a b
  connected u v := by
    refine ReflTransGen.mono (fun a b ⟨i, L, hL, hends⟩ => ?_) _ _ (S.connected u v)
    obtain ⟨j, rfl⟩ := S.dual.surjective i
    obtain ⟨e, -, rfl⟩ := S.exists_edgeLift_eq j hL
    refine ⟨e, ?_⟩
    rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨(S.mem_star_iff a e).2 ⟨false, Subtype.ext h0⟩,
        (S.mem_star_iff b e).2 ⟨true, Subtype.ext h1⟩⟩
    · exact ⟨(S.mem_star_iff a e).2 ⟨true, Subtype.ext h1⟩,
        (S.mem_star_iff b e).2 ⟨false, Subtype.ext h0⟩⟩

omit [LocallyPathConnectedSpace E] in
/-- A piece and a vertex with one star have their sides and half edges matched. -/
theorem exists_equiv_of_star_eq {w : D.Vertex p} {z : S.Vertex}
    (h : S.star z = D.star hp w) :
    ∃ β : {q // D.sideRegion q = w.1} ≃ {k // S.graph.endVertex k = some (S.base z)},
      ∀ q, (β q).1.1 = S.dual q.1.1 := by
  classical
  have hex : ∀ q : {q // D.sideRegion q = w.1}, ∃ k, S.edgeAt z k = D.edgeAt hp w q.1.1
      q.1.2 q.2 := by
    intro q
    have hq : D.edgeAt hp w q.1.1 q.1.2 q.2 ∈ S.star z :=
      h ▸ (D.mem_star_iff hp w _).2 ⟨q.1.2, (D.edgeEnd_edgeAt hp w _ _ q.2).2⟩
    simpa [star] using hq
  choose β hβ using hex
  have hinj : Function.Injective β := by
    intro q q' hqq
    have he := (hβ q).symm.trans ((congrArg (S.edgeAt z) hqq).trans (hβ q'))
    obtain ⟨hi, hb⟩ := D.edgeEnd_edgeAt hp w q.1.1 q.1.2 q.2
    obtain ⟨hi', hb'⟩ := D.edgeEnd_edgeAt hp w q'.1.1 q'.1.2 q'.2
    rw [← he] at hi' hb'
    refine Subtype.ext (Prod.ext (hi.symm.trans hi') ?_)
    exact (D.sideAt_edgeEnd hp (D.edgeAt hp w q.1.1 q.1.2 q.2) q.1.2).symm.trans
      ((congrArg (fun x : D.Vertex p => D.sideAt hp (D.edgeAt hp w q.1.1 q.1.2 q.2) x.2.1)
        (hb.trans hb'.symm)).trans (D.sideAt_edgeEnd hp _ q'.1.2))
  have hcard : Fintype.card {q // D.sideRegion q = w.1} =
      Fintype.card {k // S.graph.endVertex k = some (S.base z)} := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, D.card_sides]
    exact (S.graph.trivalent _).symm
  refine ⟨Equiv.ofBijective β ((Fintype.bijective_iff_injective_and_card β).2 ⟨hinj, hcard⟩),
    fun q => ?_⟩
  show (β q).1.1 = S.dual q.1.1
  rw [← (S.edgeAt_spec z (β q)).1, hβ q, (D.edgeEnd_edgeAt hp w _ _ q.2).1]

include hsurj in
/-- Every piece matches a vertex with the same three edges. -/
theorem exists_vertex_of_region (r : D.Region) :
    ∃ (v : Fin S.graph.numVertices)
      (β : {q // D.sideRegion q = r} ≃ {k // S.graph.endVertex k = some v}),
      ∀ q, (β q).1.1 = S.dual q.1.1 := by
  obtain ⟨a, ha⟩ := hsurj (D.lvl (D.centre r))
  obtain ⟨z, hz, -⟩ := (D.sideSystem hp).existsUnique_star_eq (S.sideSystem hsurj)
    (fun e f a b _ => (S.finite_quadrant_iff hsurj e f a b).symm) ⟨r, a, ha⟩
  exact ⟨_, S.exists_equiv_of_star_eq (w := ⟨r, a, ha⟩) hz⟩

include hsurj in
/-- Every vertex matches a piece with the same three edges. -/
theorem exists_region_of_vertex (v : Fin S.graph.numVertices) :
    ∃ (r : D.Region) (β : {q // D.sideRegion q = r} ≃ {k // S.graph.endVertex k = some v}),
      ∀ q, (β q).1.1 = S.dual q.1.1 := by
  obtain ⟨a, ha⟩ := hsurj (S.graph.vertex v)
  let z : S.Vertex := ⟨a, v, ha.symm⟩
  obtain ⟨w, hw, -⟩ := (S.sideSystem hsurj).existsUnique_star_eq (D.sideSystem hp)
    (fun e f a b _ => S.finite_quadrant_iff hsurj e f a b) z
  have hb : S.base z = v := S.graph.vertex_injective ((S.vertex_base z).trans ha)
  refine ⟨w.1, ?_⟩
  rw [← hb]
  exact S.exists_equiv_of_star_eq hw.symm

end SpineLiftData

end Canon.RegionLifts
