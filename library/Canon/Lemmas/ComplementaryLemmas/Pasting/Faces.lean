import Canon.Lemmas.ComplementaryLemmas.Pasting.Through
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Set.Card

/-!
# The faces of a pasting diagram

If every path from the source object to the target object of a pasting diagram is passed by a
sequence of steps, then every edge lies on the source path or in the target of a cell, and the inner
vertices of the target of a cell are new. So there are as many cells as a plane graph with these
vertices and edges has bounded faces: no face is left without a cell.

## Main results

* `ComplementaryLemmas.Pasting.mem_or_exists_of_through`, `ComplementaryLemmas.Pasting.inner_new_of_through`: the
  converse of `ComplementaryLemmas.Pasting.exists_sweep_through`.
* `ComplementaryLemmas.Pasting.card_add_eq`: Euler's formula.
-/

open CategoryTheory Bicategory

universe w v u

namespace ComplementaryLemmas.Pasting

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {D : PastingDiagram B}

/-- Sequences of steps compose. -/
theorem nonempty_append {x y : D.V} {p q r : Quiver.Path x y} {l l' : List (Fin D.n)}
    (S : D.Sweep p q l) (S' : D.Sweep q r l') : Nonempty (D.Sweep p r (l ++ l')) := by
  induction S with
  | nil => exact ⟨S'⟩
  | cons i pre post S ih =>
    obtain ⟨T⟩ := ih S'
    exact ⟨.cons i pre post T⟩

/-- Every vertex can be reached from the only vertex where no edge ends. -/
theorem nonempty_path_of_source (hac : ∀ (x : D.V) (p : Quiver.Path x x), p.length = 0) {a : D.V}
    (ha : ∀ b : D.V, (∀ x : D.V, IsEmpty (x ⟶ b)) → b = a) (v : D.V) :
    Nonempty (Quiver.Path a v) := by
  have hwf : WellFounded fun u v : D.V => ∃ p : Quiver.Path u v, 0 < p.length := by
    have : IsTrans D.V fun u v => ∃ p : Quiver.Path u v, 0 < p.length :=
      ⟨fun _ _ _ ⟨p, hp⟩ ⟨q, _⟩ => ⟨p.comp q, by rw [Quiver.Path.length_comp]; omega⟩⟩
    have : Std.Irrefl fun u v : D.V => ∃ p : Quiver.Path u v, 0 < p.length :=
      ⟨fun x ⟨p, hp⟩ => hp.ne' (hac x p)⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  induction v using hwf.induction with
  | _ v ih =>
    by_cases hv : ∀ x : D.V, IsEmpty (x ⟶ v)
    · exact ha v hv ▸ ⟨.nil⟩
    · simp only [not_forall, not_isEmpty_iff] at hv
      obtain ⟨x, ⟨e⟩⟩ := hv
      obtain ⟨p⟩ := ih x ⟨e.toPath, by simp⟩
      exact ⟨p.cons e⟩

/-- From every vertex one reaches the only vertex where no edge starts. -/
theorem nonempty_path_of_sink (hac : ∀ (x : D.V) (p : Quiver.Path x x), p.length = 0) {z : D.V}
    (hz : ∀ b : D.V, (∀ x : D.V, IsEmpty (b ⟶ x)) → b = z) (v : D.V) :
    Nonempty (Quiver.Path v z) := by
  have hwf : WellFounded fun u v : D.V => ∃ p : Quiver.Path v u, 0 < p.length := by
    have : IsTrans D.V fun u v => ∃ p : Quiver.Path v u, 0 < p.length :=
      ⟨fun _ _ _ ⟨p, hp⟩ ⟨q, _⟩ => ⟨q.comp p, by rw [Quiver.Path.length_comp]; omega⟩⟩
    have : Std.Irrefl fun u v : D.V => ∃ p : Quiver.Path v u, 0 < p.length :=
      ⟨fun x ⟨p, hp⟩ => hp.ne' (hac x p)⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  induction v using hwf.induction with
  | _ v ih =>
    by_cases hv : ∀ x : D.V, IsEmpty (v ⟶ x)
    · exact hz v hv ▸ ⟨.nil⟩
    · simp only [not_forall, not_isEmpty_iff] at hv
      obtain ⟨x, ⟨e⟩⟩ := hv
      obtain ⟨p⟩ := ih x ⟨e.toPath, by simp⟩
      exact ⟨e.toPath.comp p⟩

open scoped Classical in
/-- An edge on the last path lies on the first path or in the target of a cell applied. -/
theorem mem_or_exists_of_mem {x y : D.V} {p q : Quiver.Path x y} {l : List (Fin D.n)}
    (S : D.Sweep p q l) {e} (he : e ∈ D.edges q) :
    e ∈ D.edges p ∨ ∃ i ∈ l, e ∈ D.edges (D.cod i) := by
  induction S with
  | nil => exact Or.inl he
  | cons i pre post S ih =>
    rcases ih he with h | ⟨j, hj, h⟩
    · simp only [edges_comp, List.mem_append] at h ⊢
      rcases h with (h | h) | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inr ⟨i, List.mem_cons_self, h⟩
      · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨j, List.mem_cons_of_mem _ hj, h⟩

/-- If the cell `i` brings in the vertex `v` and an edge at `v` outside its target is on the last
path, a later cell brings in that edge. -/
theorem exists_later (hac : ∀ (x : D.V) (p : Quiver.Path x x), p.length = 0) {x y : D.V}
    {p q : Quiver.Path x y} {l : List (Fin D.n)} (S : D.Sweep p q l) {i : Fin D.n} (hi : i ∈ l)
    {v : D.V} (hv : Inner (D.cod i) v) {e : Σ u v : D.V, u ⟶ v} (he : e ∈ D.edges q)
    (hev : e.1 = v ∨ e.2.1 = v) (hei : e ∉ D.edges (D.cod i)) :
    ∃ l₁ l₂, l = l₁ ++ i :: l₂ ∧ ∃ k ∈ l₂, e ∈ D.edges (D.cod k) := by
  induction S with
  | nil => simp at hi
  | @cons j pre post q l S ih =>
    by_cases hij : i = j
    · subst hij
      refine ⟨[], l, rfl, (mem_or_exists_of_mem S he).resolve_left fun h => ?_⟩
      obtain ⟨h₁, h₂, -⟩ := notMem_of_inner hac (p := pre) (q := post) hv
      have hmem : ∀ {y y' : D.V} {r : Quiver.Path y y'}, e ∈ D.edges r → v ∈ r.vertices := by
        intro y y' r h
        rcases hev with rfl | rfl
        · exact (mem_vertices_of_mem_edges h).1
        · exact (mem_vertices_of_mem_edges h).2
      simp only [edges_comp, List.mem_append] at h
      rcases h with (h | h) | h
      · exact h₁ (hmem h)
      · exact hei h
      · exact h₂ (hmem h)
    · obtain ⟨l₁, l₂, rfl, h⟩ := ih ((List.mem_cons.1 hi).resolve_left hij) he
      exact ⟨j :: l₁, l₂, rfl, h⟩


/-- If every path is passed, every edge lies on the source path or in the target of a cell. -/
theorem mem_or_exists_of_through {a z : D.V} {src : Quiver.Path a z}
    (hthrough : ∀ p : Quiver.Path a z, ∃ l, Nonempty (D.Sweep src p l))
    (ha : ∀ v, Nonempty (Quiver.Path a v)) (hz : ∀ v, Nonempty (Quiver.Path v z))
    (e : Σ u v : D.V, u ⟶ v) : e ∈ D.edges src ∨ ∃ i, e ∈ D.edges (D.cod i) := by
  obtain ⟨u, v, e⟩ := e
  obtain ⟨p⟩ := ha u
  obtain ⟨q⟩ := hz v
  obtain ⟨l, ⟨S⟩⟩ := hthrough ((p.cons e).comp q)
  exact (mem_or_exists_of_mem S (mem_edges_comp_cons p e q)).imp_right fun ⟨i, _, h⟩ => ⟨i, h⟩

/-- In a list without repetition two entries do not each follow the other. -/
theorem false_of_nodup_of_later {ι : Type*} {l l₁ l₂ m₁ m₂ : List ι} {i j : ι} (h : l.Nodup)
    (h₁ : l = l₁ ++ i :: l₂) (hj : j ∈ l₂) (h₂ : l = m₁ ++ j :: m₂) (hi : i ∈ m₂) : False := by
  classical
  have hij : i ≠ j := by
    rintro rfl
    rw [h₁] at h
    exact (List.nodup_cons.1 (List.nodup_append.1 h).2.1).1 hj
  have k₁ : l.idxOf i < l.idxOf j := by
    rw [h₁] at h ⊢
    obtain ⟨-, -, h'⟩ := List.nodup_append.1 h
    rw [List.idxOf_append_of_notMem fun hi => h' i hi i List.mem_cons_self rfl,
      List.idxOf_append_of_notMem fun hj' => h' j hj' j (List.mem_cons_of_mem _ hj) rfl,
      List.idxOf_cons_self, List.idxOf_cons_ne _ hij]
    omega
  have k₂ : l.idxOf j < l.idxOf i := by
    rw [h₂] at h ⊢
    obtain ⟨-, -, h'⟩ := List.nodup_append.1 h
    rw [List.idxOf_append_of_notMem fun hi => h' j hi j List.mem_cons_self rfl,
      List.idxOf_append_of_notMem fun hj' => h' i hj' i (List.mem_cons_of_mem _ hi) rfl,
      List.idxOf_cons_self, List.idxOf_cons_ne _ hij.symm]
    omega
  omega

/-- If every path is passed, the inner vertices of the target of a cell are new. -/
theorem inner_new_of_through (hac : ∀ (x : D.V) (p : Quiver.Path x x), p.length = 0)
    (hpos : ∀ i, 0 < (D.dom i).length)
    (hcod : ∀ i j, ∀ e ∈ D.edges (D.cod i), e ∈ D.edges (D.cod j) → i = j) {a z : D.V}
    {src tgt : Quiver.Path a z} (hsrc : ∀ i, ∀ e ∈ D.edges src, e ∉ D.edges (D.cod i))
    {L : List (Fin D.n)} (S₀ : D.Sweep src tgt L) (hL : L.Perm (List.finRange D.n))
    (hthrough : ∀ p : Quiver.Path a z, ∃ l₁ l₂, Nonempty (D.Sweep src p l₁) ∧
      Nonempty (D.Sweep p tgt l₂))
    (ha : ∀ v, Nonempty (Quiver.Path a v)) (hz : ∀ v, Nonempty (Quiver.Path v z)) (i : Fin D.n)
    (v : D.V) (hv : Inner (D.cod i) v) :
    v ∉ src.vertices ∧ ∀ j, Inner (D.cod j) v → i = j := by
  have happly : ∀ {p : Quiver.Path a z} {l : List (Fin D.n)} (S : D.Sweep src p l) {k : Fin D.n}
      {e : Σ u v : D.V, u ⟶ v}, e ∈ D.edges p → e ∈ D.edges (D.cod k) → k ∈ l := by
    intro p l S k e he hek
    obtain ⟨m, hm, h⟩ := (mem_or_exists_of_mem S he).resolve_left fun h => hsrc k e h hek
    exact hcod m k e h hek ▸ hm
  obtain ⟨c₁, c₂, hc, hc₁, hc₂⟩ := hv
  obtain ⟨w, g, c₂', rfl, -⟩ := c₂.length_ne_zero_iff_eq_comp.1 hc₂.ne'
  constructor
  · intro hvs
    obtain ⟨s₁, s₂, rfl⟩ := mem_vertices_iff.1 hvs
    obtain ⟨r⟩ := hz (D.cellTgt i)
    obtain ⟨r'⟩ := ha (D.cellSrc i)
    have hs₁ : s₁.length ≠ 0 := fun h => by
      obtain rfl := s₁.eq_of_length_zero h
      have := hac _ (r'.comp c₁)
      rw [Quiver.Path.length_comp] at this
      omega
    obtain ⟨x, s₁', f, rfl⟩ := s₁.length_ne_zero_iff_eq_cons.1 hs₁
    obtain ⟨l₁, l₂, ⟨S⟩, -⟩ := hthrough ((s₁'.cons f).comp ((g.toPath.comp c₂').comp r))
    have hi : i ∈ l₁ := happly S (e := ⟨v, w, g⟩) (by
      simp [edges_comp, PastingDiagram.edges, Quiver.Hom.toPath]) (by
      rw [hc]; simp [edges_comp, PastingDiagram.edges, Quiver.Hom.toPath])
    have hf : (⟨x, v, f⟩ : Σ u v : D.V, u ⟶ v) ∈ D.edges ((s₁'.cons f).comp s₂) :=
      mem_edges_comp_cons _ _ _
    obtain ⟨m₁, m₂, -, k, -, hk⟩ := exists_later hac S hi ⟨c₁, _, hc, hc₁, hc₂⟩
      (mem_edges_comp_cons s₁' f _) (Or.inr rfl) (hsrc i _ hf)
    exact hsrc k _ hf hk
  · intro j hj
    by_contra hij
    obtain ⟨d₁, d₂, hd, hd₁, hd₂⟩ := hj
    obtain ⟨r⟩ := hz (D.cellTgt i)
    obtain ⟨r'⟩ := ha (D.cellSrc j)
    obtain ⟨x, d₁', f, rfl⟩ := d₁.length_ne_zero_iff_eq_cons.1 hd₁.ne'
    obtain ⟨l₁, l₂, ⟨S⟩, ⟨S'⟩⟩ :=
      hthrough ((r'.comp (d₁'.cons f)).comp ((g.toPath.comp c₂').comp r))
    have hgi : (⟨v, w, g⟩ : Σ u v : D.V, u ⟶ v) ∈ D.edges (D.cod i) := by
      rw [hc]; simp [edges_comp, PastingDiagram.edges, Quiver.Hom.toPath]
    have hfj : (⟨x, v, f⟩ : Σ u v : D.V, u ⟶ v) ∈ D.edges (D.cod j) := by
      rw [hd]; simp [edges_comp, PastingDiagram.edges]
    have hg : (⟨v, w, g⟩ : Σ u v : D.V, u ⟶ v) ∈
        D.edges ((r'.comp (d₁'.cons f)).comp ((g.toPath.comp c₂').comp r)) := by
      simp [edges_comp, PastingDiagram.edges, Quiver.Hom.toPath]
    have hf : (⟨x, v, f⟩ : Σ u v : D.V, u ⟶ v) ∈
        D.edges ((r'.comp (d₁'.cons f)).comp ((g.toPath.comp c₂').comp r)) := by
      simp [edges_comp, PastingDiagram.edges]
    obtain ⟨m₁, m₂, hm, k, hk, hk'⟩ := exists_later hac S (happly S hg hgi)
      ⟨c₁, _, hc, hc₁, hc₂⟩ hf (Or.inr rfl) fun h => hij (hcod i j _ h hfj)
    obtain rfl := hcod k j _ hk' hfj
    obtain ⟨n₁, n₂, hn, k', hk₂, hk₂'⟩ := exists_later hac S (happly S hf hfj)
      ⟨_, _, hd, hd₁, hd₂⟩ hg (Or.inl rfl) fun h => hij (hcod i k _ hgi h)
    obtain rfl := hcod k' i _ hk₂' hgi
    obtain ⟨T⟩ := nonempty_append S S'
    have hnd : (l₁ ++ l₂).Nodup :=
      ((perm_of_sweep hac hpos hcod hsrc S₀ hL T S₀).trans hL).nodup_iff.2 (List.nodup_finRange _)
    exact false_of_nodup_of_later (List.nodup_append.1 hnd).1 hm hk hn hk₂


/-- The end of an edge of a path is an inner vertex, or the edge is the last one. -/
theorem inner_or_getLast {x y : D.V} {p : Quiver.Path x y} {e : Σ u v : D.V, u ⟶ v}
    (h : e ∈ D.edges p) : Inner p e.2.1 ∨ (D.edges p).getLast? = some e := by
  obtain ⟨u, v, e⟩ := e
  obtain ⟨p₁, p₂, rfl⟩ := exists_eq_of_mem_edges h
  rcases Nat.eq_zero_or_pos p₂.length with hz | hz
  · obtain rfl := p₂.eq_of_length_zero hz
    obtain rfl := p₂.eq_nil_of_length_zero hz
    exact Or.inr (by simp [PastingDiagram.edges])
  · exact Or.inl ⟨_, p₂, rfl, by simp, hz⟩

/-- The last edge of a path ends where the path ends. -/
theorem eq_of_getLast {x y : D.V} {p : Quiver.Path x y} {e : Σ u v : D.V, u ⟶ v}
    (h : (D.edges p).getLast? = some e) : e.2.1 = y := by
  cases p with
  | nil => simp [PastingDiagram.edges] at h
  | cons p f =>
    rw [PastingDiagram.edges, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.some_inj] at h
    rw [← h]

/-- Without cycles two edges of a path with the same end are equal. -/
theorem eq_of_mem_edges (hac : ∀ (x : D.V) (p : Quiver.Path x x), p.length = 0) {x y : D.V}
    {p : Quiver.Path x y} {e e' : Σ u v : D.V, u ⟶ v} (h : e ∈ D.edges p) (h' : e' ∈ D.edges p)
    (hee' : e.2.1 = e'.2.1) : e = e' := by
  obtain ⟨u, v, e⟩ := e
  obtain ⟨u', v', e'⟩ := e'
  obtain rfl : v = v' := hee'
  obtain ⟨p₁, p₂, rfl⟩ := exists_eq_of_mem_edges h
  obtain ⟨p₁', p₂', h'⟩ := exists_eq_of_mem_edges h'
  have h := (comp_unique hac h').1
  rw [Quiver.Path.cons.injEq] at h
  obtain ⟨rfl, -, h⟩ := h
  rw [h.eq]

/-- A vertex of the target of a cell applied is on the first path or an inner vertex of a target. -/
theorem mem_or_inner_of_mem {x y : D.V} {s q : Quiver.Path x y} {l : List (Fin D.n)}
    (T : D.Sweep s q l) {v : D.V} {i : Fin D.n} (hi : i ∈ l) (hv : v ∈ (D.cod i).vertices) :
    v ∈ s.vertices ∨ ∃ j, Inner (D.cod j) v := by
  by_contra h
  rw [not_or, not_exists] at h
  have h' := ne_of_notMem_vertices T h.1 (fun j _ => h.2 j) i hi
  rcases inner_or_of_mem_vertices hv with hv | hv | hv
  · exact h.2 i hv
  · exact h'.1 hv
  · exact h'.2 hv

/-- **Euler's formula**: a plane diagram with `V` vertices and `E` edges has `E - V + 1` cells, so
that no bounded face is left without a cell. -/
theorem card_add_eq (hac : ∀ (x : D.V) (p : Quiver.Path x x), p.length = 0)
    (hpos : ∀ i, 0 < (D.dom i).length)
    (hcod : ∀ i j, ∀ e ∈ D.edges (D.cod i), e ∈ D.edges (D.cod j) → i = j) {a z : D.V}
    {src tgt : Quiver.Path a z} (hsrc : ∀ i, ∀ e ∈ D.edges src, e ∉ D.edges (D.cod i))
    {l : List (Fin D.n)} (S₀ : D.Sweep src tgt l) (hl : l.Perm (List.finRange D.n))
    (hcover : ∀ e, e ∈ D.edges src ∨ ∃ i, e ∈ D.edges (D.cod i))
    (hnew : ∀ i v, Inner (D.cod i) v → v ∉ src.vertices ∧ ∀ j, Inner (D.cod j) v → i = j)
    (ha : ∀ v, (∀ x : D.V, IsEmpty (x ⟶ v)) ↔ v = a) :
    Nat.card D.V + D.n = Nat.card (Σ u v : D.V, u ⟶ v) + 1 := by
  have hlast : ∀ i, ∃ e, (D.edges (D.cod i)).getLast? = some e := fun i => by
    have := cod_pos hac hpos i
    rw [← length_edges] at this
    exact ⟨_, List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos this)⟩
  choose last hlast using hlast
  have hmem : ∀ i, last i ∈ D.edges (D.cod i) := fun i => List.mem_of_getLast? (hlast i)
  have hinj : Function.Injective last := fun i j h => hcod i j _ (hmem i) (h ▸ hmem j)
  have h₁ : (Set.range last).ncard = D.n := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin]
  -- an edge that is no last edge is determined by its end
  have hN : ∀ e ∉ Set.range last, ∀ i, e ∈ D.edges (D.cod i) → Inner (D.cod i) e.2.1 :=
    fun e he i hi => (inner_or_getLast hi).resolve_right fun h =>
      he ⟨i, Option.some_injective _ ((hlast i).symm.trans h)⟩
  have h₂ : Set.InjOn (fun e : Σ u v : D.V, u ⟶ v => e.2.1) (Set.range last)ᶜ := by
    intro e he e' he' (hee' : e.2.1 = e'.2.1)
    rcases hcover e with h | ⟨i, h⟩ <;> rcases hcover e' with h' | ⟨j, h'⟩
    · exact eq_of_mem_edges hac h h' hee'
    · exact absurd (mem_vertices_of_mem_edges h).2 (hnew j _ (hee' ▸ hN e' he' j h')).1
    · exact absurd (mem_vertices_of_mem_edges h').2 (hnew i _ (hee' ▸ hN e he i h)).1
    · obtain rfl := (hnew i _ (hN e he i h)).2 j (hee' ▸ hN e' he' j h')
      exact eq_of_mem_edges hac h h' hee'
  have h₃ : (fun e : Σ u v : D.V, u ⟶ v => e.2.1) '' (Set.range last)ᶜ = {a}ᶜ := by
    ext v
    constructor
    · rintro ⟨e, -, rfl⟩ (h : e.2.1 = a)
      exact ((ha _).2 h e.1).false e.2.2
    · intro hv
      have hv' : ¬ ∀ x : D.V, IsEmpty (x ⟶ v) := fun h => hv ((ha v).1 h)
      simp only [not_forall, not_isEmpty_iff] at hv'
      obtain ⟨x, ⟨e⟩⟩ := hv'
      have hs : v ∈ src.vertices ∨ ∃ j, Inner (D.cod j) v := by
        rcases hcover ⟨x, v, e⟩ with h | ⟨i, h⟩
        · exact Or.inl (mem_vertices_of_mem_edges h).2
        · exact mem_or_inner_of_mem S₀ (hl.mem_iff.2 (List.mem_finRange i))
            (mem_vertices_of_mem_edges h).2
      rcases hs with hs | ⟨j, c₁, c₂, hc, hc₁, hc₂⟩
      · obtain ⟨s₁, s₂, rfl⟩ := mem_vertices_iff.1 hs
        cases s₁ with
        | nil => exact absurd rfl hv
        | cons s₁ f =>
          have hf := mem_edges_comp_cons s₁ f s₂
          refine ⟨⟨_, v, f⟩, fun ⟨i, hi⟩ => ?_, rfl⟩
          exact hsrc i _ hf (hi ▸ hmem i)
      · obtain ⟨y, c₁, f, rfl⟩ := c₁.length_ne_zero_iff_eq_cons.1 hc₁.ne'
        have hf : (⟨y, v, f⟩ : Σ u v : D.V, u ⟶ v) ∈ D.edges (D.cod j) :=
          hc ▸ mem_edges_comp_cons c₁ f c₂
        refine ⟨⟨y, v, f⟩, fun ⟨i, hi⟩ => ?_, rfl⟩
        obtain rfl := hcod i j _ (hi ▸ hmem i) hf
        exact (notMem_of_inner hac (p := .nil) (q := .nil) ⟨_, _, hc, hc₁, hc₂⟩).2.2.2
          (eq_of_getLast (hi ▸ hlast i))
  have h₄ := h₂.ncard_image
  rw [h₃] at h₄
  have h₅ := Set.ncard_add_ncard_compl (Set.range last)
  have h₆ := Set.ncard_add_ncard_compl ({a} : Set D.V)
  rw [Set.ncard_singleton] at h₆
  omega

end ComplementaryLemmas.Pasting
