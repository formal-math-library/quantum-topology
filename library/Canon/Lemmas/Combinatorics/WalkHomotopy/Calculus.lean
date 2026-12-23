import Canon.Combinatorics.WalkHomotopy

/-!
# Calculus of walks in a graph with two-cells

Homotopy of walks is a congruence for concatenation and reversal, and a map of complexes that
sends each edge to a walk and each cell to a null walk preserves it.

## Main results

* `SimpleGraph.WalkHomotopic.append`, `SimpleGraph.WalkHomotopic.reverse`
* `SimpleGraph.WalkHomotopic.mapWalk`
* `SimpleGraph.IsSimplyConnectedWith.of_mapWalk`
-/

namespace SimpleGraph

open Walk

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {F F' : ∀ u, Set (G.Walk u u)} {K : ∀ x, Set (H.Walk x x)}

namespace WalkHomotopic

/-- Equal walks are homotopic. -/
theorem of_eq {u v : V} {p q : G.Walk u v} (h : p = q) : WalkHomotopic F p q := h ▸ .refl p

instance {u v : V} : Trans (α := G.Walk u v) (WalkHomotopic F) (WalkHomotopic F)
    (WalkHomotopic F) :=
  ⟨.trans⟩

/-- Homotopy is kept by a common initial walk. -/
theorem append_left {u v w : V} (r : G.Walk u v) {p q : G.Walk v w} (h : WalkHomotopic F p q) :
    WalkHomotopic F (r.append p) (r.append q) := by
  induction h generalizing u with
  | refl p => exact .refl _
  | symm _ ih => exact (ih r).symm
  | trans _ _ ih ih' => exact (ih r).trans (ih' r)
  | backtrack p h q =>
    simp only [Walk.append_assoc]
    exact .backtrack (r.append p) h q
  | cell p hc q =>
    rw [Walk.append_assoc r p, Walk.append_assoc r p]
    exact .cell (r.append p) hc q

/-- Homotopy is kept by a common final walk. -/
theorem append_right {u v w : V} {p q : G.Walk u v} (h : WalkHomotopic F p q) (r : G.Walk v w) :
    WalkHomotopic F (p.append r) (q.append r) := by
  induction h generalizing w with
  | refl p => exact .refl _
  | symm _ ih => exact (ih r).symm
  | trans _ _ ih ih' => exact (ih r).trans (ih' r)
  | backtrack p h q =>
    rw [← Walk.append_assoc, ← Walk.append_assoc, cons_append, cons_append]
    exact .backtrack p h (q.append r)
  | cell p hc q =>
    rw [← Walk.append_assoc, ← Walk.append_assoc, ← Walk.append_assoc]
    exact .cell p hc (q.append r)

/-- Concatenation respects homotopy. -/
theorem append {u v w : V} {p p' : G.Walk u v} {q q' : G.Walk v w}
    (h : WalkHomotopic F p p') (h' : WalkHomotopic F q q') :
    WalkHomotopic F (p.append q) (p'.append q') :=
  (h.append_right q).trans (append_left p' h')

/-- Homotopy is kept by a common first edge. -/
theorem cons {u v w : V} (h : G.Adj u v) {p q : G.Walk v w} (hpq : WalkHomotopic F p q) :
    WalkHomotopic F (Walk.cons h p) (Walk.cons h q) :=
  append_left (Walk.cons h .nil) hpq

/-- The boundary of a cell is null-homotopic. -/
theorem of_mem {a : V} {c : G.Walk a a} (hc : c ∈ F a) : WalkHomotopic F c .nil := by
  simpa using WalkHomotopic.cell (.nil) hc (.nil)

/-- A step followed by the step back is null-homotopic. -/
theorem step_back {a b : V} (h : G.Adj a b) :
    WalkHomotopic F (Walk.cons h (Walk.cons h.symm .nil)) .nil :=
  .backtrack .nil h .nil

/-- A walk followed by its reverse is null. -/
theorem append_reverse_nil {u v : V} (p : G.Walk u v) :
    WalkHomotopic F (p.append p.reverse) .nil := by
  induction p with
  | nil => exact .refl _
  | cons h p ih =>
    have h1 := ih.append_right (Walk.cons h.symm .nil)
    rw [nil_append] at h1
    rw [cons_append, reverse_cons, Walk.append_assoc]
    exact (h1.cons h).trans (step_back h)

/-- The reverse followed by the walk is null. -/
theorem reverse_append_nil {u v : V} (p : G.Walk u v) :
    WalkHomotopic F (p.reverse.append p) .nil := by
  simpa using append_reverse_nil (F := F) p.reverse

/-- A null closed walk read backwards is null. -/
theorem reverse_nil_of_nil {u : V} {c : G.Walk u u} (h : WalkHomotopic F c .nil) :
    WalkHomotopic F c.reverse .nil := by
  have h1 := h.append_right c.reverse
  rw [nil_append] at h1
  exact h1.symm.trans (append_reverse_nil c)

/-- Reversal respects homotopy. -/
theorem reverse {u v : V} {p q : G.Walk u v} (h : WalkHomotopic F p q) :
    WalkHomotopic F p.reverse q.reverse := by
  induction h with
  | refl p => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | backtrack p h q =>
    simp only [Walk.reverse_append, reverse_cons, ← Walk.append_assoc, cons_append, nil_append]
    exact .backtrack _ h _
  | cell p hc q =>
    simp only [Walk.reverse_append, ← Walk.append_assoc]
    refine append_left _ ?_
    have := (of_mem hc).reverse_nil_of_nil.append_right p.reverse
    rwa [nil_append] at this

/-- The null closed walk `p` followed by `q` may be read from the end of `p`. -/
theorem rotate_nil {a b : V} {p : G.Walk a b} {q : G.Walk b a}
    (h : WalkHomotopic F (p.append q) .nil) : WalkHomotopic F (q.append p) .nil := by
  have h1 := ((reverse_append_nil (F := F) p).append_right (q.append p)).symm
  have h2 := append_left p.reverse (h.append_right p)
  simp only [nil_append, ← Walk.append_assoc] at h1 h2
  exact (h1.trans h2).trans (reverse_append_nil p)

/-- Walks with the same ends that bound a null closed walk are homotopic. -/
theorem of_append_reverse_nil {u v : V} {p q : G.Walk u v}
    (h : WalkHomotopic F (p.append q.reverse) .nil) : WalkHomotopic F p q := by
  have h1 := (append_left p (reverse_append_nil (F := F) q)).symm
  have h2 := h.append_right q
  simp only [append_nil, nil_append, ← Walk.append_assoc] at h1 h2
  exact h1.trans h2

/-- More cells keep homotopy. -/
theorem mono (hF : ∀ u, F u ⊆ F' u) {u v : V} {p q : G.Walk u v} (h : WalkHomotopic F p q) :
    WalkHomotopic F' p q := by
  induction h with
  | refl p => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | backtrack p h q => exact .backtrack p h q
  | cell p hc q => exact .cell p (hF _ hc) q

end WalkHomotopic

/-- The image of a walk under a map that sends each edge to a walk. -/
def mapWalk (f : V → W) (e : ∀ a b, G.Adj a b → H.Walk (f a) (f b)) :
    ∀ {u v : V}, G.Walk u v → H.Walk (f u) (f v)
  | _, _, .nil => .nil
  | _, _, @Walk.cons _ _ a b _ h p => (e a b h).append (mapWalk f e p)

/-- The image of a concatenation is the concatenation of the images. -/
theorem mapWalk_append (f : V → W) (e : ∀ a b, G.Adj a b → H.Walk (f a) (f b)) :
    ∀ {u v w : V} (p : G.Walk u v) (q : G.Walk v w),
      mapWalk f e (p.append q) = (mapWalk f e p).append (mapWalk f e q)
  | _, _, _, .nil, q => by simp [mapWalk]
  | _, _, _, .cons h p, q => by
    rw [cons_append, mapWalk, mapWalk, mapWalk_append f e p q, Walk.append_assoc]

/-- A map of complexes along walks preserves homotopy. -/
theorem WalkHomotopic.mapWalk (f : V → W) (e : ∀ a b, G.Adj a b → H.Walk (f a) (f b))
    (hrev : ∀ a b (h : G.Adj a b), WalkHomotopic K ((e a b h).append (e b a h.symm)) .nil)
    (hcell : ∀ a, ∀ c ∈ F a, WalkHomotopic K (SimpleGraph.mapWalk f e c) .nil)
    {u v : V} {p q : G.Walk u v} (h : WalkHomotopic F p q) :
    WalkHomotopic K (SimpleGraph.mapWalk f e p) (SimpleGraph.mapWalk f e q) := by
  induction h with
  | refl p => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | backtrack p h q =>
    simp only [mapWalk_append, SimpleGraph.mapWalk]
    refine append_left _ ?_
    have := (hrev _ _ h).append_right (SimpleGraph.mapWalk f e q)
    rwa [nil_append, ← Walk.append_assoc] at this
  | cell p hc q =>
    simp only [mapWalk_append]
    refine append_left _ ?_
    have := (hcell _ _ hc).append_right (SimpleGraph.mapWalk f e q)
    rwa [nil_append] at this

namespace IsSimplyConnectedWith

/-- Two walks with the same ends are homotopic in a simply connected complex. -/
theorem homotopic (h : G.IsSimplyConnectedWith F) {u v : V} (p q : G.Walk u v) :
    WalkHomotopic F p q :=
  .of_append_reverse_nil (h.2 u _)

/-- More cells keep simple connectedness. -/
theorem mono (h : G.IsSimplyConnectedWith F) (hF : ∀ u, F u ⊆ F' u) :
    G.IsSimplyConnectedWith F' :=
  ⟨h.1, fun u p => (h.2 u p).mono hF⟩

/-- A complex is simply connected if a simply connected one maps to it so that every edge below
comes, up to homotopy, from a walk above and every fibre is joined by walks that map to null
walks. -/
theorem of_mapWalk (hG : G.IsSimplyConnectedWith F) (f : V → W) (hf : Function.Surjective f)
    (e : ∀ a b, G.Adj a b → H.Walk (f a) (f b))
    (hrev : ∀ a b (h : G.Adj a b), WalkHomotopic K ((e a b h).append (e b a h.symm)) .nil)
    (hcell : ∀ a, ∀ c ∈ F a, WalkHomotopic K (SimpleGraph.mapWalk f e c) .nil)
    (hfib : ∀ a a' (he : f a = f a'), ∃ p : G.Walk a a',
      WalkHomotopic K ((SimpleGraph.mapWalk f e p).copy he rfl) .nil)
    (hedge : ∀ x y (h : H.Adj x y), ∃ (a b : V) (p : G.Walk a b) (ha : f a = x) (hb : f b = y),
      WalkHomotopic K ((SimpleGraph.mapWalk f e p).copy ha hb) (Walk.cons h .nil)) :
    H.IsSimplyConnectedWith K := by
  have hlift : ∀ {x y : W} (q : H.Walk x y) (a : V) (ha : f a = x),
      ∃ (b : V) (p : G.Walk a b) (hb : f b = y),
        WalkHomotopic K ((SimpleGraph.mapWalk f e p).copy ha hb) q := by
    intro x y q
    induction q with
    | nil => exact fun a ha => ⟨a, .nil, ha, by subst ha; exact .refl _⟩
    | cons h q ih =>
      intro a ha
      obtain ⟨a', b', p, ha', hb', hp⟩ := hedge _ _ h
      obtain ⟨p₀, hp₀⟩ := hfib a a' (ha.trans ha'.symm)
      obtain ⟨b, p', hb, hp'⟩ := ih b' hb'
      subst ha' hb' hb
      refine ⟨b, (p₀.append p).append p', rfl, ?_⟩
      rw [copy_rfl_rfl] at hp hp'
      rw [mapWalk_append, mapWalk_append, ← Walk.append_copy_copy (hv := rfl),
        ← Walk.append_copy_copy (hv := rfl), copy_rfl_rfl, copy_rfl_rfl]
      have h1 := hp₀.append (hp.append hp')
      rw [cons_append, nil_append, nil_append, Walk.append_assoc] at h1
      exact h1
  refine ⟨connected_iff_exists_forall_reachable _ |>.2 ?_, fun x q => ?_⟩
  · obtain ⟨a⟩ := hG.1.nonempty
    refine ⟨f a, fun y => ?_⟩
    obtain ⟨b, rfl⟩ := hf y
    obtain ⟨p⟩ := hG.1.preconnected a b
    exact ⟨SimpleGraph.mapWalk f e p⟩
  · obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, p, hb, hp⟩ := hlift q a rfl
    obtain ⟨p', hp'⟩ := hfib b a hb
    have h1 := WalkHomotopic.mapWalk f e hrev hcell (hG.homotopic (p.append p') .nil)
    rw [mapWalk_append] at h1
    have h2 := hp.symm.append hp'.symm
    rw [Walk.append_copy_copy, copy_rfl_rfl, append_nil] at h2
    exact h2.trans h1

end IsSimplyConnectedWith

end SimpleGraph
