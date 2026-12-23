import Canon.Lemmas.ComplementaryLemmas.Pasting.Composite
import Mathlib.Combinatorics.Quiver.Path.Vertices

/-!
# Every path of a plane pasting diagram is passed

Suppose that a pasting diagram without cycles is built from its source path by gluing on cells one
after the other, each along its source path, so that the inner vertices of the target path of a cell
are new. Then the diagram is plane, and every path from its source object to its target object is
passed by a sequence of steps.

## Main results

* `ComplementaryLemmas.Pasting.Inner`: the inner vertices of a path.
* `ComplementaryLemmas.Pasting.exists_sweep_through`: every path is passed.
-/

open CategoryTheory Bicategory

universe w v u

namespace ComplementaryLemmas.Pasting

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {D : PastingDiagram B}

/-- Without cycles a vertex cuts a path in one way. -/
theorem comp_unique (hac : ∀ (x : D.V) (p : Quiver.Path x x), p.length = 0) {x y v : D.V}
    {p p' : Quiver.Path x v} {q q' : Quiver.Path v y} (h : p.comp q = p'.comp q') :
    p = p' ∧ q = q' := by
  refine (Quiver.Path.comp_inj' ?_).1 h
  rcases le_total p.length p'.length with hl | hl
  · obtain ⟨m, rfl, -⟩ := exists_comp_of_comp_eq_comp h hl
    rw [Quiver.Path.length_comp, hac _ m, Nat.add_zero]
  · obtain ⟨m, rfl, -⟩ := exists_comp_of_comp_eq_comp h.symm hl
    rw [Quiver.Path.length_comp, hac _ m, Nat.add_zero]

/-- The inner vertices of a path. -/
def Inner {x y : D.V} (p : Quiver.Path x y) (v : D.V) : Prop :=
  ∃ (q : Quiver.Path x v) (r : Quiver.Path v y), p = q.comp r ∧ 0 < q.length ∧ 0 < r.length

/-- The edge at which a path is cut is one of its edges. -/
theorem mem_edges_comp_cons {x y u v : D.V} (p : Quiver.Path x u) (e : u ⟶ v)
    (q : Quiver.Path v y) :
    (⟨u, v, e⟩ : Σ u v : D.V, u ⟶ v) ∈ D.edges ((p.cons e).comp q) := by
  simp [edges_comp, PastingDiagram.edges]

/-- A path that uses an edge of `d` runs through all of `d`, or ends on the way, if no other edge
at hand meets an inner vertex of `d`. -/
theorem exists_eq_comp_of_mem (hac : ∀ (x : D.V) (p : Quiver.Path x x), p.length = 0)
    {E : (Σ u v : D.V, u ⟶ v) → Prop} {b c : D.V} {d : Quiver.Path b c}
    (hE : ∀ e, E e → Inner d e.1 ∨ Inner d e.2.1 → e ∈ D.edges d) {a x : D.V} (ha : ¬ Inner d a)
    (p : Quiver.Path a x) (hp : ∀ e ∈ D.edges p, E e) (h : ∃ e ∈ D.edges p, e ∈ D.edges d) :
    (∃ (u : Quiver.Path a b) (v : Quiver.Path c x), p = (u.comp d).comp v) ∨
      ∃ (u : Quiver.Path a b) (d₁ : Quiver.Path b x) (d₂ : Quiver.Path x c),
        0 < d₁.length ∧ 0 < d₂.length ∧ d = d₁.comp d₂ ∧ p = u.comp d₁ := by
  induction p with
  | nil => simp [PastingDiagram.edges] at h
  | @cons x₀ x p g ih =>
    have hp₀ : ∀ e ∈ D.edges p, E e := fun e he => hp e (by simp [PastingDiagram.edges, he])
    have hg : E ⟨x₀, x, g⟩ := hp _ (by simp [PastingDiagram.edges])
    by_cases h₀ : ∃ e ∈ D.edges p, e ∈ D.edges d
    · rcases ih hp₀ h₀ with ⟨u, v, rfl⟩ | ⟨u, d₁, d₂, h₁, h₂, rfl, rfl⟩
      · exact Or.inl ⟨u, v.cons g, rfl⟩
      · have hgd := hE _ hg (Or.inl ⟨d₁, d₂, rfl, h₁, h₂⟩)
        obtain ⟨q₁, q₂, hq⟩ := exists_eq_of_mem_edges hgd
        obtain ⟨rfl, rfl⟩ := comp_unique hac (p := d₁) (p' := q₁) (q' := g.toPath.comp q₂)
          (by rw [hq, ← Quiver.Path.comp_assoc, Quiver.Path.comp_toPath_eq_cons])
        rcases Nat.eq_zero_or_pos q₂.length with hz | hz
        · obtain rfl := q₂.eq_of_length_zero hz
          obtain rfl := q₂.eq_nil_of_length_zero hz
          exact Or.inl ⟨u, .nil, by simp [← Quiver.Path.comp_toPath_eq_cons]⟩
        · exact Or.inr ⟨u, d₁.cons g, q₂, by simp, hz, by
            rw [← Quiver.Path.comp_toPath_eq_cons, Quiver.Path.comp_assoc], rfl⟩
    · obtain ⟨e, he, hed⟩ := h
      rw [PastingDiagram.edges, List.mem_append, List.mem_singleton] at he
      obtain rfl := he.resolve_left fun he => h₀ ⟨e, he, hed⟩
      obtain ⟨q₁, q₂, rfl⟩ := exists_eq_of_mem_edges hed
      rcases Nat.eq_zero_or_pos q₁.length with hz | hz
      · obtain rfl := q₁.eq_of_length_zero hz
        obtain rfl := q₁.eq_nil_of_length_zero hz
        rcases Nat.eq_zero_or_pos q₂.length with hz | hz
        · obtain rfl := q₂.eq_of_length_zero hz
          obtain rfl := q₂.eq_nil_of_length_zero hz
          exact Or.inl ⟨p, .nil, rfl⟩
        · exact Or.inr ⟨p, .cons .nil g, q₂, by simp, hz, rfl, rfl⟩
      · have hx : Inner ((q₁.cons g).comp q₂) x₀ := ⟨q₁, g.toPath.comp q₂, by
          rw [← Quiver.Path.comp_toPath_eq_cons, Quiver.Path.comp_assoc], hz, by
          rw [Quiver.Path.length_comp, Quiver.Path.length_toPath]; omega⟩
        cases p with
        | nil => exact absurd hx ha
        | cons p g' =>
          exact absurd ⟨_, by simp [PastingDiagram.edges],
            hE ⟨_, _, g'⟩ (hp₀ _ (by simp [PastingDiagram.edges])) (Or.inr hx)⟩ h₀


/-- A path made of edges of `s` is an initial part of `s`. -/
theorem exists_comp_of_edges (hac : ∀ (x : D.V) (p : Quiver.Path x x), p.length = 0) {a z x : D.V}
    {s : Quiver.Path a z} (p : Quiver.Path a x) (hp : ∀ e ∈ D.edges p, e ∈ D.edges s) :
    ∃ r : Quiver.Path x z, s = p.comp r := by
  induction p with
  | nil => exact ⟨s, by simp⟩
  | cons p g ih =>
    obtain ⟨r, rfl⟩ := ih fun e he => hp e (by simp [PastingDiagram.edges, he])
    obtain ⟨q₁, q₂, hq⟩ := exists_eq_of_mem_edges (hp ⟨_, _, g⟩ (by simp [PastingDiagram.edges]))
    obtain ⟨rfl, rfl⟩ := comp_unique hac (p := p) (p' := q₁) (q' := g.toPath.comp q₂)
      (by rw [hq, ← Quiver.Path.comp_assoc, Quiver.Path.comp_toPath_eq_cons])
    exact ⟨q₂, hq⟩

/-- The vertices of a path are the places where it can be cut. -/
theorem mem_vertices_iff {x y v : D.V} {p : Quiver.Path x y} :
    v ∈ p.vertices ↔ ∃ (q : Quiver.Path x v) (r : Quiver.Path v y), p = q.comp r := by
  constructor
  · intro h
    obtain ⟨q, r, h⟩ := p.exists_eq_comp_of_mem_vertices h
    exact ⟨q, r, h⟩
  · rintro ⟨q, r, rfl⟩
    rw [Quiver.Path.vertices_comp]
    exact List.mem_append_right _ r.start_mem_vertices

/-- The vertices of a composite path. -/
theorem mem_vertices_comp {x y z v : D.V} {p : Quiver.Path x y} {q : Quiver.Path y z} :
    v ∈ (p.comp q).vertices ↔ v ∈ p.vertices ∨ v ∈ q.vertices := by
  constructor
  · rw [Quiver.Path.vertices_comp, List.mem_append]
    exact Or.imp_left List.mem_of_mem_dropLast
  · rw [mem_vertices_iff, mem_vertices_iff, mem_vertices_iff]
    rintro (⟨r, s, rfl⟩ | ⟨r, s, rfl⟩)
    · exact ⟨r, s.comp q, by rw [Quiver.Path.comp_assoc]⟩
    · exact ⟨p.comp r, s, by rw [Quiver.Path.comp_assoc]⟩

/-- A vertex of a path is an end or an inner vertex. -/
theorem inner_or_of_mem_vertices {x y v : D.V} {p : Quiver.Path x y} (h : v ∈ p.vertices) :
    Inner p v ∨ v = x ∨ v = y := by
  obtain ⟨q, r, rfl⟩ := mem_vertices_iff.1 h
  rcases Nat.eq_zero_or_pos q.length with hq | hq
  · exact Or.inr (Or.inl (q.eq_of_length_zero hq).symm)
  rcases Nat.eq_zero_or_pos r.length with hr | hr
  · exact Or.inr (Or.inr (r.eq_of_length_zero hr))
  exact Or.inl ⟨q, r, rfl, hq, hr⟩

/-- Without cycles the target of a cell is no single point. -/
theorem cod_pos (hac : ∀ (x : D.V) (p : Quiver.Path x x), p.length = 0)
    (hpos : ∀ i, 0 < (D.dom i).length) (i : Fin D.n) : 0 < (D.cod i).length := by
  have h : ∀ {x y : D.V} (p q : Quiver.Path x y), q.length = 0 → p.length = 0 := fun p q hq => by
    obtain rfl := q.eq_of_length_zero hq
    exact hac _ p
  exact Nat.pos_of_ne_zero fun hi => (hpos i).ne' (h _ _ hi)

open scoped Classical in
/-- If the target of the cell `i` lies on both ends of a sequence that does not apply `i`, the same
cells lead from the one path to the other with the source of `i` in its place. -/
theorem nonempty_sweep_dom (hac : ∀ (x : D.V) (p : Quiver.Path x x), p.length = 0)
    (hpos : ∀ i, 0 < (D.dom i).length)
    (hcod : ∀ i j, ∀ e ∈ D.edges (D.cod i), e ∈ D.edges (D.cod j) → i = j) {x y : D.V}
    {r r' : Quiver.Path x y} {l : List (Fin D.n)} (T : D.Sweep r r' l) {i : Fin D.n} (hi : i ∉ l)
    (pre u : Quiver.Path x (D.cellSrc i)) (post v : Quiver.Path (D.cellTgt i) y)
    (hr : r = (pre.comp (D.cod i)).comp post) (hr' : r' = (u.comp (D.cod i)).comp v) :
    Nonempty (D.Sweep ((pre.comp (D.dom i)).comp post) ((u.comp (D.dom i)).comp v) l) := by
  have hposi := cod_pos hac hpos i
  induction T generalizing pre post with
  | nil =>
    rw [hr, Quiver.Path.comp_assoc, Quiver.Path.comp_assoc] at hr'
    obtain ⟨rfl, h⟩ := comp_unique hac hr'
    rw [Quiver.Path.comp_inj_right] at h
    exact h ▸ ⟨.nil _⟩
  | @cons k pre' post' r' l T ih =>
    rw [List.mem_cons, not_or] at hi
    have hdisj : ∀ e ∈ D.edges (D.dom k), e ∉ D.edges (D.cod i) := by
      intro e he he'
      have h := count_edges (.cons k pre' post' T) e
      have h₁ : ((k :: l).map fun j => (D.edges (D.cod j)).count e).sum = 0 := by
        refine List.sum_eq_zero fun n hn => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hn
        refine List.count_eq_zero.2 fun hj' => ?_
        obtain rfl := hcod i j e he' hj'
        rcases List.mem_cons.1 hj with hj | hj
        · exact hi.1 hj
        · exact hi.2 hj
      have h₂ := List.nodup_iff_count_le_one.1
        (nodup_edges hac ((pre'.comp (D.dom k)).comp post')) e
      have h₃ : 0 < (D.edges r').count e := List.count_pos_iff.2 (by simp [hr', edges_comp, he'])
      have h₄ := List.count_pos_iff.2 he
      rw [h₁, List.map_cons, List.sum_cons] at h
      omega
    rcases le_total pre'.length pre.length with hl | hl
    · obtain ⟨m, rfl, rfl⟩ := exists_between hr hposi hdisj hl
      obtain ⟨T'⟩ := ih hi.2 ((pre'.comp (D.cod k)).comp m) post
        (by simp only [Quiver.Path.comp_assoc]) hr'
      obtain ⟨T₁, -⟩ := exists_sweep_congr
        (p' := (pre'.comp (D.cod k)).comp ((m.comp (D.dom i)).comp post))
        (by simp only [Quiver.Path.comp_assoc]) T'
      obtain ⟨T₂, -⟩ := exists_sweep_congr
        (p' := ((((pre'.comp (D.dom k)).comp m).comp (D.dom i)).comp post))
        (by simp only [Quiver.Path.comp_assoc]) (.cons k pre' _ T₁)
      exact ⟨T₂⟩
    · obtain ⟨m, rfl, rfl⟩ := exists_between hr.symm (hpos k) (fun e he he' => hdisj e he' he) hl
      obtain ⟨T'⟩ := ih hi.2 pre ((m.comp (D.cod k)).comp post')
        (by simp only [Quiver.Path.comp_assoc]) hr'
      obtain ⟨T₁, -⟩ := exists_sweep_congr
        (p' := ((((pre.comp (D.dom i)).comp m).comp (D.cod k)).comp post'))
        (by simp only [Quiver.Path.comp_assoc]) T'
      obtain ⟨T₂, -⟩ := exists_sweep_congr
        (p' := (pre.comp (D.dom i)).comp ((m.comp (D.dom k)).comp post'))
        (by simp only [Quiver.Path.comp_assoc]) (.cons k _ _ T₁)
      exact ⟨T₂⟩


/-- A vertex off the path that no remaining cell brings in is the end of no remaining cell. -/
theorem ne_of_notMem_vertices {x y : D.V} {s q : Quiver.Path x y} {l : List (Fin D.n)}
    (T : D.Sweep s q l) {v : D.V} (hs : v ∉ s.vertices) (hv : ∀ j ∈ l, ¬ Inner (D.cod j) v) :
    ∀ j ∈ l, v ≠ D.cellSrc j ∧ v ≠ D.cellTgt j := by
  induction T with
  | nil => simp
  | @cons i pre post q l T ih =>
    simp only [mem_vertices_comp, not_or] at hs
    have h₁ : v ≠ D.cellSrc i := fun h => hs.1.2 (h ▸ (D.dom i).start_mem_vertices)
    have h₂ : v ≠ D.cellTgt i := fun h => hs.1.2 (h ▸ (D.dom i).end_mem_vertices)
    intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · exact ⟨h₁, h₂⟩
    refine ih ?_ (fun k hk => hv k (List.mem_cons_of_mem _ hk)) j hj
    simp only [mem_vertices_comp, not_or]
    refine ⟨⟨hs.1.1, fun h => ?_⟩, hs.2⟩
    rcases inner_or_of_mem_vertices h with h | h | h
    · exact hv i List.mem_cons_self h
    · exact h₁ h
    · exact h₂ h

/-- An inner vertex of a part of a path lies on no other part. -/
theorem notMem_of_inner (hac : ∀ (x : D.V) (p : Quiver.Path x x), p.length = 0) {x y b c v : D.V}
    {p : Quiver.Path x b} {d : Quiver.Path b c} {q : Quiver.Path c y} (hv : Inner d v) :
    v ∉ p.vertices ∧ v ∉ q.vertices ∧ v ≠ b ∧ v ≠ c := by
  obtain ⟨d₁, d₂, rfl, h₁, h₂⟩ := hv
  refine ⟨fun h => ?_, fun h => ?_, ?_, ?_⟩
  · obtain ⟨r, s, rfl⟩ := mem_vertices_iff.1 h
    have := hac _ (s.comp d₁)
    rw [Quiver.Path.length_comp] at this
    omega
  · obtain ⟨r, s, rfl⟩ := mem_vertices_iff.1 h
    have := hac _ (d₂.comp r)
    rw [Quiver.Path.length_comp] at this
    omega
  · rintro rfl
    exact h₁.ne' (hac _ d₁)
  · rintro rfl
    exact h₂.ne' (hac _ d₂)

/-- The ends of an edge of a path are vertices of the path. -/
theorem mem_vertices_of_mem_edges {x y : D.V} {p : Quiver.Path x y} {e : Σ u v : D.V, u ⟶ v}
    (h : e ∈ D.edges p) : e.1 ∈ p.vertices ∧ e.2.1 ∈ p.vertices := by
  obtain ⟨u, v, e⟩ := e
  obtain ⟨p₁, p₂, rfl⟩ := exists_eq_of_mem_edges h
  exact ⟨mem_vertices_iff.2 ⟨p₁, e.toPath.comp p₂, by
    rw [← Quiver.Path.comp_toPath_eq_cons, Quiver.Path.comp_assoc]⟩, mem_vertices_iff.2 ⟨_, _, rfl⟩⟩

/-- **The pasting theorem**, existence, for the cells that remain. -/
theorem exists_sweep_through_aux (hac : ∀ (x : D.V) (p : Quiver.Path x x), p.length = 0)
    (hpos : ∀ i, 0 < (D.dom i).length)
    (hcod : ∀ i j, ∀ e ∈ D.edges (D.cod i), e ∈ D.edges (D.cod j) → i = j) {a z : D.V}
    {s q : Quiver.Path a z} {l : List (Fin D.n)} (T : D.Sweep s q l) (hl : l.Nodup)
    (hnew : ∀ i ∈ l, ∀ v, Inner (D.cod i) v →
      v ∉ s.vertices ∧ ∀ j ∈ l, Inner (D.cod j) v → i = j) (p : Quiver.Path a z)
    (hp : ∀ e ∈ D.edges p, e ∈ D.edges s ∨ ∃ j ∈ l, e ∈ D.edges (D.cod j)) :
    ∃ l₁ l₂ : List (Fin D.n), (l₁ ++ l₂).Perm l ∧ Nonempty (D.Sweep s p l₁) ∧
      Nonempty (D.Sweep p q l₂) := by
  induction T generalizing p with
  | nil s =>
    obtain ⟨r, rfl⟩ := exists_comp_of_edges hac p fun e he => by simpa using hp e he
    obtain rfl := r.eq_nil_of_length_zero (hac _ r)
    exact ⟨[], [], .refl _, ⟨.nil _⟩, ⟨.nil _⟩⟩
  | @cons i pre post q l T ih =>
    rw [List.nodup_cons] at hl
    have hnew' : ∀ k ∈ l, ∀ v, Inner (D.cod k) v →
        v ∉ ((pre.comp (D.cod i)).comp post).vertices ∧ ∀ j ∈ l, Inner (D.cod j) v → k = j := by
      intro k hk v hv
      obtain ⟨h₁, h₂⟩ := hnew k (List.mem_cons_of_mem _ hk) v hv
      refine ⟨?_, fun j hj => h₂ j (List.mem_cons_of_mem _ hj)⟩
      simp only [mem_vertices_comp, not_or] at h₁ ⊢
      refine ⟨⟨h₁.1.1, fun h => ?_⟩, h₁.2⟩
      rcases inner_or_of_mem_vertices h with h | rfl | rfl
      · exact hl.1 (h₂ i List.mem_cons_self h ▸ hk)
      · exact h₁.1.2 (D.dom i).start_mem_vertices
      · exact h₁.1.2 (D.dom i).end_mem_vertices
    by_cases hd : ∃ e ∈ D.edges p, e ∈ D.edges (D.dom i)
    · have hE : ∀ x, Inner (D.dom i) x → ∀ e : Σ u v : D.V, u ⟶ v, (e.1 = x ∨ e.2.1 = x) →
          (e ∈ D.edges ((pre.comp (D.dom i)).comp post) ∨ ∃ j ∈ i :: l, e ∈ D.edges (D.cod j)) →
            e ∈ D.edges (D.dom i) := by
        intro x hx e hex he
        obtain ⟨hx₁, hx₂, hx₃, hx₄⟩ := notMem_of_inner hac (p := pre) (q := post) hx
        have hmem : ∀ {y y' : D.V} {r : Quiver.Path y y'}, e ∈ D.edges r → x ∈ r.vertices := by
          intro y y' r h
          rcases hex with rfl | rfl
          · exact (mem_vertices_of_mem_edges h).1
          · exact (mem_vertices_of_mem_edges h).2
        have hxs : x ∈ ((pre.comp (D.dom i)).comp post).vertices := by
          obtain ⟨d₁, d₂, h, -⟩ := hx
          exact mem_vertices_comp.2 (Or.inl (mem_vertices_comp.2 (Or.inr
            (mem_vertices_iff.2 ⟨d₁, d₂, h⟩))))
        have hxn : ∀ j ∈ i :: l, ¬ Inner (D.cod j) x := fun j hj h => (hnew j hj x h).1 hxs
        rcases he with he | ⟨j, hj, he⟩
        · rw [edges_comp, edges_comp, List.mem_append, List.mem_append] at he
          rcases he with (he | he) | he
          · exact absurd (hmem he) hx₁
          · exact he
          · exact absurd (hmem he) hx₂
        · exfalso
          have hij : x = D.cellSrc j ∨ x = D.cellTgt j :=
            (inner_or_of_mem_vertices (hmem he)).resolve_left (hxn j hj)
          rcases List.mem_cons.1 hj with rfl | hj
          · exact hij.elim hx₃ hx₄
          have h := ne_of_notMem_vertices T (v := x) (by
            simp only [mem_vertices_comp, not_or]
            refine ⟨⟨hx₁, fun h => ?_⟩, hx₂⟩
            rcases inner_or_of_mem_vertices h with h | h | h
            · exact hxn i List.mem_cons_self h
            · exact hx₃ h
            · exact hx₄ h) (fun k hk => hxn k (List.mem_cons_of_mem _ hk)) j hj
          exact hij.elim h.1 h.2
      have key := exists_eq_comp_of_mem hac (d := D.dom i) (fun e he h => h.elim
        (fun h => hE _ h e (Or.inl rfl) he) fun h => hE _ h e (Or.inr rfl) he)
        (fun h => (notMem_of_inner hac (p := pre) (q := post) h).1 pre.start_mem_vertices) p hp hd
      rcases key with ⟨u, v, rfl⟩ | ⟨u, d₁, d₂, h₁, h₂, h, -⟩
      · obtain ⟨l₁, l₂, h, ⟨T₁⟩, ⟨T₂⟩⟩ := ih hl.2 hnew' ((u.comp (D.cod i)).comp v) fun e he => by
          have hnd := nodup_edges hac ((u.comp (D.dom i)).comp v)
          rw [edges_comp, edges_comp, List.nodup_append, List.nodup_append] at hnd
          rw [edges_comp, edges_comp, List.mem_append, List.mem_append] at he
          by_cases hei : e ∈ D.edges (D.cod i)
          · exact Or.inl (by simp [edges_comp, hei])
          have he' : e ∈ D.edges u ∨ e ∈ D.edges v := by tauto
          have hed : e ∉ D.edges (D.dom i) := fun hed => he'.elim
            (fun h => hnd.1.2.2 e h e hed rfl)
            fun h => hnd.2.2 e (List.mem_append_right _ hed) e h rfl
          rcases hp e (by simp only [edges_comp, List.mem_append]; tauto) with h | ⟨j, hj, h⟩
          · simp only [edges_comp, List.mem_append] at h ⊢
            tauto
          · rcases List.mem_cons.1 hj with rfl | hj
            · exact absurd h hei
            · exact Or.inr ⟨j, hj, h⟩
        have hi : i ∉ l₁ := fun hi => hl.1 (h.mem_iff.1 (List.mem_append_left _ hi))
        exact ⟨l₁, i :: l₂, List.perm_middle.trans (h.cons i),
          nonempty_sweep_dom hac hpos hcod T₁ hi pre u post v rfl rfl, ⟨.cons i u v T₂⟩⟩
      · exact absurd post.end_mem_vertices
          (notMem_of_inner hac (p := pre) (q := post) ⟨d₁, d₂, h, h₁, h₂⟩).2.1
    · obtain ⟨l₁, l₂, h, ⟨T₁⟩, ⟨T₂⟩⟩ := ih hl.2 hnew' p fun e he => by
        rcases hp e he with h | ⟨j, hj, h⟩
        · simp only [edges_comp, List.mem_append] at h ⊢
          rcases h with (h | h) | h
          · exact Or.inl (Or.inl (Or.inl h))
          · exact absurd ⟨e, he, h⟩ hd
          · exact Or.inl (Or.inr h)
        · rcases List.mem_cons.1 hj with rfl | hj
          · exact Or.inl (by simp [edges_comp, h])
          · exact Or.inr ⟨j, hj, h⟩
      exact ⟨i :: l₁, l₂, h.cons i, ⟨.cons i pre post T₁⟩, ⟨T₂⟩⟩


/-- **The pasting theorem**, existence: every path is passed. -/
theorem exists_sweep_through (hac : ∀ (x : D.V) (p : Quiver.Path x x), p.length = 0)
    (hpos : ∀ i, 0 < (D.dom i).length)
    (hcod : ∀ i j, ∀ e ∈ D.edges (D.cod i), e ∈ D.edges (D.cod j) → i = j) {a z : D.V}
    {src tgt : Quiver.Path a z} {l : List (Fin D.n)} (S₀ : D.Sweep src tgt l)
    (hl : l.Perm (List.finRange D.n))
    (hcover : ∀ e, e ∈ D.edges src ∨ ∃ i, e ∈ D.edges (D.cod i))
    (hnew : ∀ i v, Inner (D.cod i) v → v ∉ src.vertices ∧ ∀ j, Inner (D.cod j) v → i = j)
    (p : Quiver.Path a z) :
    ∃ l₁ l₂ : List (Fin D.n), (l₁ ++ l₂).Perm (List.finRange D.n) ∧
      Nonempty (D.Sweep src p l₁) ∧ Nonempty (D.Sweep p tgt l₂) := by
  obtain ⟨l₁, l₂, h, h'⟩ := exists_sweep_through_aux hac hpos hcod S₀
    (hl.nodup_iff.2 (List.nodup_finRange _)) (fun i _ v hv => ⟨(hnew i v hv).1, fun j _ =>
      (hnew i v hv).2 j⟩) p fun e _ => (hcover e).imp_right fun ⟨i, hi⟩ =>
        ⟨i, hl.mem_iff.2 (List.mem_finRange i), hi⟩
  exact ⟨l₁, l₂, h.trans hl, h'⟩

end ComplementaryLemmas.Pasting
