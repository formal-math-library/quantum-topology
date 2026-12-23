/-
Every graph with a skeleton is presented by a tangle Jacobi diagram.
-/
import Canon.Lemmas.Checks.JacobiDiagrams.SkeletonGraph

/-!
# Every tangle Jacobi diagram is presented by lists

A tangle Jacobi diagram, as a graph that contains its skeleton, is presented by a
`Jacobi.TangleDiagram`: the orientation of each component of the skeleton lists the vertices on it.

## Main results

* `Checks.SkeletonGraph.Graph.exists_iso_ofTangle`: every graph with a skeleton is that of a
  `Jacobi.TangleDiagram`.
-/

namespace Checks.SkeletonGraph.Graph

open Jacobi Jacobi.Diagram CyclicList
open Jacobi.StrandResolution (siteOf_eq)

variable {S : Type} {circle : S → Bool} (G : Graph circle)

section Vertices

variable {G} {h h' a a' : G.Half} {s s' : S} {b b' : Bool}

/-- At a vertex the skeleton leaves by one half-edge and arrives by one. -/
theorem eq_of_vertex (hv : G.vertex h' = G.vertex h) (hs : G.side h = some (s, b))
    (hs' : G.side h' = some (s', b)) : h' = h := by
  rcases G.valence (G.vertex h) with h1 | h3
  · obtain ⟨x, hx⟩ := Set.ncard_eq_one.1 h1
    exact (hx.le hv : h' = x).trans (hx.le rfl : h = x).symm
  · obtain ⟨y, c, hy, hc, hset⟩ := G.side_of_ncard h s b hs h3
    rcases hset.le hv with rfl | rfl | rfl
    · rfl
    · have := (Prod.mk.inj (Option.some.inj (hs'.symm.trans hy))).2
      cases b <;> cases this
    · exact absurd (hs'.symm.trans hc) (Option.some_ne_none _)

/-- At a vertex on the skeleton at most one half-edge is off the skeleton. -/
theorem eq_of_vertex_none (hs : G.side h ≠ none) (hv : G.vertex a = G.vertex h)
    (hv' : G.vertex a' = G.vertex h) (ha : G.side a = none) (ha' : G.side a' = none) : a = a' := by
  obtain ⟨⟨s, b⟩, hs⟩ := Option.ne_none_iff_exists'.1 hs
  rcases G.valence (G.vertex h) with h1 | h3
  · obtain ⟨x, hx⟩ := Set.ncard_eq_one.1 h1
    exact (hx.le hv : a = x).trans (hx.le hv' : a' = x).symm
  · obtain ⟨y, c, hy, hc, hset⟩ := G.side_of_ncard h s b hs h3
    have hmem : ∀ {x}, G.vertex x = G.vertex h → G.side x = none → x = c := by
      intro x hx hn
      rcases hset.le hx with rfl | rfl | rfl
      · exact absurd (hn.symm.trans hs) (Option.some_ne_none _).symm
      · exact absurd (hn.symm.trans hy) (Option.some_ne_none _).symm
      · rfl
    exact (hmem hv ha).trans (hmem hv' ha').symm

/-- At a vertex of the skeleton where a half-edge off the skeleton ends, the skeleton leaves by one
half-edge and arrives by another. -/
theorem exists_side (ha : G.side a = none) (hv : G.vertex h = G.vertex a)
    (hs : G.side h = some (s, b)) (c : Bool) :
    ∃ x, G.vertex x = G.vertex a ∧ G.side x = some (s, c) := by
  have h3 : {x | G.vertex x = G.vertex h}.ncard = 3 := by
    refine (G.valence (G.vertex h)).resolve_left fun h1 => ?_
    obtain ⟨x, hx⟩ := Set.ncard_eq_one.1 h1
    rw [(hx.le rfl : h = x), ← (hx.le hv.symm : a = x), ha] at hs
    cases hs
  obtain ⟨y, d, hy, -, hset⟩ := G.side_of_ncard h s b hs h3
  by_cases hc : c = b
  · exact ⟨h, hv, hc ▸ hs⟩
  · refine ⟨y, (hset.ge (Or.inr (Or.inl rfl)) : G.vertex y = G.vertex h).trans hv, ?_⟩
    rw [hy]
    cases b <;> cases c <;> first | rfl | exact absurd rfl hc

end Vertices

/-- The vertices off the skeleton. -/
def OffVertex : Type :=
  {n : G.Vertex // ∀ h, G.vertex h = n → G.side h = none}

/-- The trivalent vertices on the skeleton, each named by its half-edge off the skeleton. -/
def Leg : Type :=
  {a : G.Half // G.side a = none ∧ ∃ h, G.vertex h = G.vertex a ∧ G.side h ≠ none}

/-- The points of the closed-up skeleton: the trivalent vertices on it, and for each interval one
more point where its two ends are joined. -/
abbrev SkeletonPoint : Type :=
  G.Leg ⊕ {s : S // circle s = false}

/-- The half-edge by which the skeleton leaves a point or arrives at it. -/
theorem exists_touch (p : G.SkeletonPoint) : ∃ s, ∀ b, ∃ h, G.side h = some (s, b) ∧
    Sum.elim (fun a : G.Leg => G.vertex h = G.vertex a.1)
      (fun t => s = t.1 ∧ {x | G.vertex x = G.vertex h}.ncard = 1) p := by
  rcases p with ⟨a, ha, h, hv, hs⟩ | t
  · obtain ⟨⟨s, b⟩, hs⟩ := Option.ne_none_iff_exists'.1 hs
    exact ⟨s, fun c => (exists_side ha hv hs c).imp fun x hx => ⟨hx.2, hx.1⟩⟩
  · exact ⟨t.1, fun b => (G.existsUnique_end t.1 t.2 b).exists.imp fun x hx => ⟨hx.1, rfl, hx.2⟩⟩

/-- The component on which a point of the skeleton lies. -/
noncomputable def site (p : G.SkeletonPoint) : S :=
  (G.exists_touch p).choose

/-- The half-edge by which the skeleton leaves a point, for `true`, or arrives at it. -/
noncomputable def touch (p : G.SkeletonPoint × Bool) : G.Half :=
  ((G.exists_touch p.1).choose_spec p.2).choose

variable {G}

/-- The half-edges of the skeleton at a point lie on the component of this point, with the direction
in which they leave it or arrive. -/
theorem side_touch (p : G.SkeletonPoint) (b : Bool) :
    G.side (G.touch (p, b)) = some (G.site p, b) :=
  ((G.exists_touch p).choose_spec b).choose_spec.1

/-- The half-edges of the skeleton at a trivalent vertex end at this vertex. -/
theorem vertex_touch_inl (a : G.Leg) (b : Bool) :
    G.vertex (G.touch (Sum.inl a, b)) = G.vertex a.1 :=
  ((G.exists_touch (Sum.inl a)).choose_spec b).choose_spec.2

/-- The joined ends of an interval lie on this interval. -/
theorem site_inr (t : {s : S // circle s = false}) : G.site (Sum.inr t) = t.1 :=
  ((G.exists_touch (Sum.inr t)).choose_spec true).choose_spec.2.1

/-- The ends of an interval are vertices of valence one. -/
theorem ncard_touch_inr (t : {s : S // circle s = false}) (b : Bool) :
    {x | G.vertex x = G.vertex (G.touch (Sum.inr t, b))}.ncard = 1 :=
  ((G.exists_touch (Sum.inr t)).choose_spec b).choose_spec.2.2

/-- A trivalent vertex on the skeleton has valence three. -/
theorem ncard_touch_inl (a : G.Leg) (b : Bool) :
    {x | G.vertex x = G.vertex (G.touch (Sum.inl a, b))}.ncard = 3 := by
  refine (G.valence _).resolve_left fun h1 => ?_
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.1 h1
  have h2 := side_touch (Sum.inl a) b
  rw [(hx.le rfl : G.touch (Sum.inl a, b) = x),
    ← (hx.le (vertex_touch_inl a b).symm : a.1 = x), a.2.1] at h2
  cases h2

/-- Different points and directions have different half-edges. -/
theorem touch_injective : Function.Injective G.touch := by
  rintro ⟨p, b⟩ ⟨q, c⟩ h
  have hs : some (G.site p, b) = some (G.site q, c) := by
    rw [← side_touch p b, h, side_touch]
  obtain ⟨hs', rfl⟩ := Prod.mk.inj (Option.some.inj hs)
  congr 1
  rcases p with a | t <;> rcases q with a' | t'
  · have h1 := vertex_touch_inl a b
    have h2 := vertex_touch_inl a' b
    rw [h] at h1
    refine congrArg Sum.inl (Subtype.ext (eq_of_vertex_none (h := G.touch (Sum.inl a', b)) ?_
      h1.symm h2.symm a.2.1 a'.2.1))
    rw [side_touch]
    exact Option.some_ne_none _
  · exact absurd ((ncard_touch_inl a b).symm.trans (h ▸ ncard_touch_inr t' b)) (by decide)
  · exact absurd ((ncard_touch_inl a' b).symm.trans (h ▸ ncard_touch_inr t b)) (by decide)
  · rw [site_inr, site_inr] at hs'
    exact congrArg Sum.inr (Subtype.ext hs')

/-- Every half-edge on the skeleton leaves a point or arrives at one. -/
theorem exists_touch_eq {h : G.Half} (hs : G.side h ≠ none) : ∃ p, G.touch p = h := by
  obtain ⟨⟨s, b⟩, hs⟩ := Option.ne_none_iff_exists'.1 hs
  rcases G.valence (G.vertex h) with h1 | h3
  · have hc : circle s = false := by
      by_contra hc
      exact absurd (h1.symm.trans (G.ncard_of_circle h s b hs (by simpa using hc))) (by decide)
    refine ⟨(Sum.inr ⟨s, hc⟩, b), (G.existsUnique_end s hc b).unique ⟨?_, ncard_touch_inr _ b⟩
      ⟨hs, h1⟩⟩
    rw [side_touch, site_inr]
  · obtain ⟨y, a, hy, ha, hset⟩ := G.side_of_ncard h s b hs h3
    have hav : G.vertex a = G.vertex h := hset.ge (Or.inr (Or.inr rfl))
    let l : G.Leg := ⟨a, ha, h, hav.symm, by rw [hs]; exact Option.some_ne_none _⟩
    exact ⟨(Sum.inl l, b), eq_of_vertex ((vertex_touch_inl l b).trans hav) hs (side_touch _ b)⟩

/-- The vertices off the skeleton have valence three. -/
theorem ncard_offVertex (v : G.OffVertex) : {h | G.vertex h = v.1}.ncard = 3 := by
  refine (G.valence v.1).resolve_left fun h1 => ?_
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.1 h1
  have hv : G.vertex x = v.1 := hx.ge rfl
  exact G.side_ne_none x (by rwa [hv]) (v.2 x hv)

variable (G) in
/-- A half-edge at each vertex off the skeleton, from which the others are numbered. -/
noncomputable def first (v : G.OffVertex) : G.Half :=
  (Set.nonempty_of_ncard_ne_zero (s := {h | G.vertex h = v.1})
    ((ncard_offVertex v).trans_ne (by decide))).choose

/-- The chosen half-edge at a vertex off the skeleton ends at this vertex. -/
theorem vertex_first (v : G.OffVertex) : G.vertex (G.first v) = v.1 :=
  (Set.nonempty_of_ncard_ne_zero (s := {h | G.vertex h = v.1})
    ((ncard_offVertex v).trans_ne (by decide))).choose_spec

variable (G) in
/-- The half-edges off the skeleton: three at each vertex off it, numbered along the cyclic order,
and one at each trivalent vertex on it. -/
noncomputable def off : HalfEdge G.OffVertex G.Leg → G.Half :=
  Sum.elim (fun p => (G.next ^ (p.2 : ℕ)) (G.first p.1)) Subtype.val

/-- The three numbered half-edges of a vertex off the skeleton end at this vertex. -/
theorem vertex_off_inl (v : G.OffVertex) (i : Fin 3) : G.vertex (G.off (Sum.inl (v, i))) = v.1 :=
  (G.isCycleOn_next v.1 v.2).1.mapsTo.perm_pow i (vertex_first v)

/-- The numbered half-edges lie off the skeleton. -/
theorem side_off (x : HalfEdge G.OffVertex G.Leg) : G.side (G.off x) = none := by
  rcases x with ⟨v, i⟩ | a
  · exact v.2 _ (vertex_off_inl v i)
  · exact a.2.1

/-- Each half-edge off the skeleton has at most one number. -/
theorem off_injective : Function.Injective G.off := by
  have hne : ∀ (v : G.OffVertex) (i : Fin 3) (a : G.Leg), G.off (Sum.inl (v, i)) ≠ a.1 := by
    rintro v i ⟨a, ha, h, hv, hs⟩ (he : G.off (Sum.inl (v, i)) = a)
    exact hs (v.2 h (hv.trans (he ▸ vertex_off_inl v i)))
  rintro (⟨v, i⟩ | a) (⟨w, j⟩ | a') h
  · obtain rfl : v = w :=
      Subtype.ext ((vertex_off_inl v i).symm.trans
        ((congrArg G.vertex h).trans (vertex_off_inl w j)))
    exact congrArg (fun k => Sum.inl (v, k)) ((existsUnique_pow_eq (G.isCycleOn_next v.1 v.2)
      (ncard_offVertex v) (vertex_first v) (vertex_off_inl v j)).unique h rfl)
  · exact absurd h (hne v i a')
  · exact absurd h.symm (hne w j a)
  · exact congrArg Sum.inr (Subtype.ext h)

/-- Every half-edge off the skeleton has a number. -/
theorem exists_off_eq {h : G.Half} (hs : G.side h = none) : ∃ x, G.off x = h := by
  by_cases hv : ∀ h', G.vertex h' = G.vertex h → G.side h' = none
  · obtain ⟨i, hi, -⟩ := existsUnique_pow_eq (G.isCycleOn_next _ hv) (ncard_offVertex ⟨_, hv⟩)
      (vertex_first ⟨_, hv⟩) rfl
    exact ⟨Sum.inl (⟨_, hv⟩, i), hi⟩
  · push Not at hv
    exact ⟨Sum.inr ⟨h, hs, hv⟩, rfl⟩

variable (G) in
/-- The names of the half-edges. -/
noncomputable def names : HalfEdge G.OffVertex G.Leg ⊕ G.SkeletonPoint × Bool ≃ G.Half :=
  Equiv.ofBijective (Sum.elim G.off G.touch) <| by
    refine ⟨off_injective.sumElim touch_injective fun x p h => ?_, fun h => ?_⟩
    · have := side_off x
      rw [h, side_touch] at this
      cases this
    · by_cases hs : G.side h = none
      · exact (exists_off_eq hs).imp' Sum.inl fun _ => id
      · exact (exists_touch_eq hs).imp' Sum.inr fun _ => id

/-- The other half of an edge off the skeleton has a number too. -/
theorem exists_off_eq_mate (x : HalfEdge G.OffVertex G.Leg) : ∃ y, G.off y = G.mate (G.off x) :=
  exists_off_eq (by rw [G.side_mate, side_off]; rfl)

variable (G) in
/-- The part of the graph off the skeleton. -/
noncomputable def offGraph : Jacobi.Diagram G.OffVertex G.Leg where
  pair := Function.Involutive.toPerm (fun x => (exists_off_eq_mate x).choose) fun x =>
    off_injective (by
      rw [(exists_off_eq_mate _).choose_spec, (exists_off_eq_mate x).choose_spec, G.mate_mate])
  pair_pair x := off_injective (by
    change G.off (exists_off_eq_mate (exists_off_eq_mate x).choose).choose = _
    rw [(exists_off_eq_mate _).choose_spec, (exists_off_eq_mate x).choose_spec, G.mate_mate])
  pair_ne x h := G.mate_ne (G.off x) ((exists_off_eq_mate x).choose_spec.symm.trans (congrArg _ h))
  finite_vertices := by
    have := G.finite_half
    exact Finite.of_injective G.first fun v w h =>
      Subtype.ext ((vertex_first v).symm.trans ((congrArg _ h).trans (vertex_first w)))
  finite_legs := by
    have := G.finite_half
    exact Subtype.finite

/-- The pairing of the numbers is that of the two halves of an edge. -/
theorem off_pair (x : HalfEdge G.OffVertex G.Leg) : G.off (G.offGraph.pair x) = G.mate (G.off x) :=
  (exists_off_eq_mate x).choose_spec

/-- An edge of the skeleton that leaves a point arrives at a point. -/
theorem exists_touch_eq_mate (p : G.SkeletonPoint) (b : Bool) :
    ∃ q, G.touch (q, !b) = G.mate (G.touch (p, b)) := by
  have h : G.side (G.mate (G.touch (p, b))) = some (G.site p, !b) := by
    rw [G.side_mate, side_touch]
    rfl
  obtain ⟨⟨q, c⟩, hq⟩ := exists_touch_eq (h.trans_ne (Option.some_ne_none _))
  rw [← hq, side_touch] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨q, hq⟩

variable (G) in
/-- The next point along the closed-up skeleton. -/
noncomputable def follow : Equiv.Perm G.SkeletonPoint where
  toFun p := (exists_touch_eq_mate p true).choose
  invFun p := (exists_touch_eq_mate p false).choose
  left_inv p := congrArg Prod.fst (touch_injective
    ((exists_touch_eq_mate (exists_touch_eq_mate p true).choose false).choose_spec.trans
      ((congrArg G.mate (exists_touch_eq_mate p true).choose_spec).trans (G.mate_mate _))))
  right_inv p := congrArg Prod.fst (touch_injective
    ((exists_touch_eq_mate (exists_touch_eq_mate p false).choose true).choose_spec.trans
      ((congrArg G.mate (exists_touch_eq_mate p false).choose_spec).trans (G.mate_mate _))))

/-- The edge that leaves a point of the skeleton arrives at the next point. -/
theorem touch_follow (p : G.SkeletonPoint) :
    G.touch (G.follow p, false) = G.mate (G.touch (p, true)) :=
  (exists_touch_eq_mate p true).choose_spec

/-- The next point lies on the same component. -/
theorem site_follow (p : G.SkeletonPoint) : G.site (G.follow p) = G.site p := by
  have h := side_touch (G.follow p) false
  rw [touch_follow, G.side_mate, side_touch] at h
  exact (Prod.mk.inj (Option.some.inj h)).1.symm

/-- Half-edges of the skeleton at one vertex belong to one point. -/
theorem eq_of_vertex_touch {p q : G.SkeletonPoint} {b c : Bool}
    (h : G.vertex (G.touch (q, c)) = G.vertex (G.touch (p, b))) : q = p := by
  rcases p with a | t <;> rcases q with a' | t'
  · have h1 := vertex_touch_inl a b
    have h2 := vertex_touch_inl a' c
    rw [h] at h2
    refine congrArg Sum.inl (Subtype.ext (eq_of_vertex_none (h := G.touch (Sum.inl a, b)) ?_
      h2.symm h1.symm a'.2.1 a.2.1))
    rw [side_touch]
    exact Option.some_ne_none _
  · exact absurd ((ncard_touch_inl a b).symm.trans (h ▸ ncard_touch_inr t' c)) (by decide)
  · exact absurd ((ncard_touch_inl a' c).symm.trans (h ▸ ncard_touch_inr t b)) (by decide)
  · obtain ⟨x, hx⟩ := Set.ncard_eq_one.1 (ncard_touch_inr t b)
    exact congrArg Prod.fst (touch_injective
      ((hx.le h : G.touch (Sum.inr t', c) = x).trans (hx.le rfl : G.touch (Sum.inr t, b) = x).symm))

/-- The points of a component of the skeleton form one cycle. -/
theorem isCycleOn_follow (s : S) : G.follow.IsCycleOn {p | G.site p = s} := by
  refine ⟨⟨fun p hp => (site_follow p).trans hp, G.follow.injective.injOn, fun p hp =>
    ⟨G.follow.symm p, ?_, G.follow.apply_symm_apply p⟩⟩, fun p hp q hq => ?_⟩
  · have := site_follow (G.follow.symm p)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm.trans hp
  · have hside : ∀ {p}, G.site p = s → (G.side (G.touch (p, true))).map Prod.fst = some s := by
      intro p hp
      rw [side_touch, hp]
      rfl
    have key : ∀ y, Relation.ReflTransGen (fun x y => (G.side y).map Prod.fst = some s ∧
        (y = G.mate x ∨ G.vertex y = G.vertex x)) (G.touch (p, true)) y →
        ∃ r c, G.touch (r, c) = y ∧ G.follow.SameCycle p r := by
      intro y hy
      induction hy with
      | refl => exact ⟨p, true, rfl, .refl _ _⟩
      | @tail y z _ hyz ih =>
        obtain ⟨r, c, rfl, hr⟩ := ih
        obtain ⟨hz, hyz⟩ := hyz
        obtain ⟨⟨u, d⟩, rfl⟩ := exists_touch_eq (G := G) (h := z) (fun h => by simp [h] at hz)
        refine ⟨u, d, rfl, ?_⟩
        rcases hyz with h | h
        · cases c
          · have := touch_follow (G.follow.symm r)
            rw [Equiv.apply_symm_apply] at this
            rw [this, G.mate_mate] at h
            have h2 := congrArg Prod.fst (touch_injective h)
            change u = G.follow.symm r at h2
            rw [h2]
            exact hr.trans (Equiv.Perm.sameCycle_symm_apply_right.2 (.refl _ _))
          · rw [← touch_follow] at h
            have h2 := congrArg Prod.fst (touch_injective h)
            change u = G.follow r at h2
            rw [h2]
            exact hr.apply_right
        · rw [eq_of_vertex_touch h]
          exact hr
    obtain ⟨r, c, hr, hpr⟩ := key _ (G.connected s _ _ (hside hp) (hside hq))
    have hrq : r = q := congrArg Prod.fst (touch_injective hr)
    exact hrq ▸ hpr

open Classical in
/-- The legs on each component can be listed in the order in which its orientation meets them. -/
theorem exists_legs (s : S) : ∃ m : List G.Leg, m.Nodup ∧ (∀ l, l ∈ m ↔ G.site (Sum.inl l) = s) ∧
    ∀ p, G.site p = s → List.formPerm (if h : circle s = false then
      (Sum.inr ⟨s, h⟩ : G.SkeletonPoint) :: m.map Sum.inl else m.map Sum.inl) p = G.follow p := by
  have := G.finite_half
  have : Finite G.SkeletonPoint := Finite.of_injective (fun p => G.touch (p, true))
    fun p q h => congrArg Prod.fst (touch_injective h)
  have hfin := Set.toFinite {p | G.site p = s}
  -- a list of points without joined ends is a list of legs
  have hlegs : ∀ k : List G.SkeletonPoint, (∀ t, Sum.inr t ∉ k) → ∃ m : List G.Leg,
      m.map Sum.inl = k := by
    intro k hk
    have : k ∈ Set.range (List.map (Sum.inl : G.Leg → G.SkeletonPoint)) := by
      rw [Set.range_list_map]
      rintro (l | t) hx
      · exact ⟨l, rfl⟩
      · exact absurd hx (hk t)
    exact this
  by_cases hc : circle s = false
  · obtain ⟨k, hnd, hmem, hk⟩ := exists_cons_formPerm_eq hfin (isCycleOn_follow s)
      (a := Sum.inr ⟨s, hc⟩) (site_inr _)
    obtain ⟨m, rfl⟩ := hlegs k fun t ht => by
      have h1 : G.site (Sum.inr t) = s := (hmem _).1 (List.mem_cons_of_mem _ ht)
      rw [site_inr] at h1
      exact (List.nodup_cons.1 hnd).1 (by rwa [show t = ⟨s, hc⟩ from Subtype.ext h1] at ht)
    refine ⟨m, (List.nodup_cons.1 hnd).2.of_map _, fun l => ?_, fun p hp => ?_⟩
    · refine Iff.trans ?_ (hmem (Sum.inl l))
      simp
    · rw [dif_pos hc]
      exact hk p hp
  · have hno : ∀ t, G.site (Sum.inr t) ≠ s := fun t ht => hc ((site_inr t).symm.trans ht ▸ t.2)
    rcases Set.eq_empty_or_nonempty {p | G.site p = s} with h0 | ⟨p, hp⟩
    · refine ⟨[], List.nodup_nil, fun l => ?_, fun p hp => absurd hp (h0.le · |>.elim)⟩
      exact iff_of_false List.not_mem_nil fun h => (h0.le h).elim
    · obtain ⟨k, hnd, hmem, hk⟩ := exists_cons_formPerm_eq hfin (isCycleOn_follow s) hp
      obtain ⟨m, hm⟩ := hlegs (p :: k) fun t ht => hno t ((hmem _).1 ht)
      rw [← hm] at hnd hmem hk
      refine ⟨m, hnd.of_map _, fun l => ?_, fun q hq => ?_⟩
      · refine Iff.trans ?_ (hmem (Sum.inl l))
        simp
      · rw [dif_neg hc]
        exact hk q hq

/-- Every vertex off the skeleton is joined to a leg by a chain of edges off the skeleton. -/
theorem exists_linked_leg (v : G.OffVertex) :
    ∃ a : G.Leg, G.offGraph.Linked (Sum.inl v) (Sum.inr a) := by
  obtain ⟨h, hs, hchain⟩ := G.component (G.first v)
  have key : (∃ a : G.Leg, G.offGraph.Linked (Sum.inl v) (Sum.inr a)) ∨
      ∃ x, G.off x = h ∧ G.offGraph.Linked (Sum.inl v) (vertexOf x) := by
    clear hs
    induction hchain with
    | refl => exact Or.inr ⟨Sum.inl (v, 0), rfl, Relation.ReflTransGen.refl⟩
    | @tail y z _ hyz ih =>
      rcases ih with ih | ⟨x, rfl, hx⟩
      · exact Or.inl ih
      · rcases hyz with h | h
        · exact Or.inr ⟨_, (off_pair x).trans h.symm, hx.tail ⟨x, rfl, rfl⟩⟩
        · rcases x with ⟨w, i⟩ | a
          · rw [vertex_off_inl] at h
            obtain ⟨x', rfl⟩ := exists_off_eq (w.2 z h)
            refine Or.inr ⟨x', rfl, ?_⟩
            rcases x' with ⟨w', j⟩ | ⟨a, ha, h', hv, hs⟩
            · obtain rfl : w' = w := Subtype.ext ((vertex_off_inl w' j).symm.trans h)
              exact hx
            · exact absurd (w.2 h' (hv.trans h)) hs
          · exact Or.inl ⟨a, hx⟩
  rcases key with h | ⟨x, rfl, -⟩
  · exact h
  · exact absurd (side_off x) hs

/-- Every tangle Jacobi diagram, as a graph with a distinguished subgraph, is presented by the list
of its vertices on each component of the skeleton. -/
theorem exists_iso_ofTangle [Finite S] (G : Graph circle) :
    ∃ D : TangleDiagram S, Nonempty ((ofTangle circle D).Iso G) := by
  classical
  have := G.finite_half
  have := G.offGraph.finite_vertices
  have := G.offGraph.finite_legs
  choose legs hnd hmem hform using fun s => exists_legs (G := G) s
  let D : TangleDiagram S :=
    { V := G.OffVertex
      L := G.Leg
      fintypeV := Fintype.ofFinite _
      decEqV := Classical.decEq _
      fintypeL := Fintype.ofFinite _
      decEqL := Classical.decEq _
      graph := G.offGraph
      legs := legs
      legs_nodup := hnd
      legs_disjoint := fun s t hst l hl hl' =>
        hst (((hmem s l).1 hl).symm.trans ((hmem t l).1 hl'))
      legs_cover := fun l => ⟨_, (hmem _ l).2 rfl⟩
      linked_leg := exists_linked_leg }
  have hsite : ∀ p : Point circle D, pointSite circle D p = G.site p := by
    rintro (l | t)
    · exact siteOf_eq (D := D) ((hmem _ l).2 rfl)
    · exact (site_inr t).symm
  have hsucc : ∀ p : Point circle D, succ circle D p = G.follow p := by
    intro p
    rw [succ_apply (hsite p), ← hform _ p rfl]
    congr 1
  let ν : TangleVertex circle D → G.Vertex := Sum.elim
    (Sum.elim (fun v : G.OffVertex => v.1) fun a : G.Leg => G.vertex a.1)
    fun p => G.vertex (G.touch (Sum.inr p.1, p.2))
  have hν : ∀ h, G.vertex (G.names h) = ν (tangleVertex circle D h) := by
    rintro ((⟨v, i⟩ | a) | ⟨a | t, b⟩)
    · exact vertex_off_inl v i
    · rfl
    · exact vertex_touch_inl a b
    · rfl
  have hoff : ∀ (v : G.OffVertex) (h : G.Half), G.side h ≠ none → G.vertex h ≠ v.1 :=
    fun v h hs hv => hs (v.2 h hv)
  have hνb : Function.Bijective ν := by
    refine ⟨?_, fun n => ?_⟩
    · have hside : ∀ p b, G.side (G.touch (p, b)) ≠ none := fun p b => by
        rw [side_touch]
        exact Option.some_ne_none _
      rintro ((v | a) | ⟨t, b⟩) ((w | a') | ⟨t', b'⟩) h
      · exact congrArg (fun v => Sum.inl (Sum.inl v)) (Subtype.ext h)
      · exact absurd ((vertex_touch_inl a' true).trans h.symm) (hoff v _ (hside _ _))
      · exact absurd h.symm (hoff v _ (hside _ _))
      · exact absurd ((vertex_touch_inl a true).trans h) (hoff w _ (hside _ _))
      · have := eq_of_vertex_touch (b := true) (c := true)
          ((vertex_touch_inl a true).trans (h.trans (vertex_touch_inl a' true).symm))
        exact congrArg (fun a => Sum.inl (Sum.inr a)) (Sum.inl_injective this)
      · have := eq_of_vertex_touch ((vertex_touch_inl a true).trans h)
        cases this
      · exact absurd h (hoff w _ (hside _ _))
      · have := eq_of_vertex_touch ((vertex_touch_inl a' true).trans h.symm)
        cases this
      · obtain ⟨x, hx⟩ := Set.ncard_eq_one.1 (ncard_touch_inr t b)
        have := touch_injective ((hx.le rfl : G.touch (Sum.inr t, b) = x).trans
          (hx.le h.symm : G.touch (Sum.inr t', b') = x).symm)
        obtain ⟨h1, rfl⟩ := Prod.mk.inj this
        rw [Sum.inr_injective h1]
    · obtain ⟨h, hh⟩ : ∃ h, G.vertex h = n := Set.nonempty_of_ncard_ne_zero
        (s := {h | G.vertex h = n}) (by rcases G.valence n with h | h <;> rw [h] <;> decide)
      obtain ⟨x, rfl⟩ := G.names.surjective h
      exact ⟨_, (hν x).symm.trans hh⟩
  refine ⟨D, ⟨⟨Equiv.ofBijective ν hνb, G.names, hν, ?_, ?_, ?_⟩⟩⟩
  · rintro (x | ⟨p, _ | _⟩)
    · exact (off_pair x).symm
    · have h := touch_follow ((succ circle D).symm p)
      rw [← hsucc, Equiv.apply_symm_apply] at h
      exact (congrArg G.mate h).trans (G.mate_mate _)
    · exact (touch_follow p).symm.trans (congrArg (fun q => G.touch (q, false)) (hsucc p).symm)
  · rintro (x | ⟨p, b⟩)
    · exact side_off x
    · exact (side_touch p b).trans (congrArg (fun s => some (s, b)) (hsite p).symm)
  · rintro ((⟨v, i⟩ | a) | ⟨p, b⟩)
    · match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => exact pow_three_apply (G.isCycleOn_next v.1 v.2) (ncard_offVertex v) (vertex_first v)
    · obtain ⟨h', hv, hs⟩ := a.2.2
      exact G.next_eq a.1 h' hv hs
    · refine G.next_eq (G.touch (p, b)) (G.touch (p, b)) rfl ?_
      rw [side_touch]
      exact Option.some_ne_none _

end Checks.SkeletonGraph.Graph
