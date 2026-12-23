/-
Properties of regions that pass to their subdivisions.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Connected
import Canon.Lemmas.Combinatorics.FinePattern.Region

/-!
# What passes to subdivisions

A function on the vertices that is constant on simplices (the surface a lifted vertex lies on)
gives one on fine vertices; connectivity of its fibres, simple connectivity and finiteness up to
the group all pass to subdivisions.

## Main definitions and results

* `FinePattern.IsLevel`, `FinePattern.fineLevel`, `FinePattern.isLevel_fineLevel`.
* `FinePattern.fineLevel_reachable`, `FinePattern.isSimplyConnectedComplex_cliques`.
* `FinePattern.exists_orbit_nodes`, `FinePattern.exists_orbit_cliques`.
-/

universe u v w z

namespace FinePattern

variable {V : Type u} {A : Type w} {K : Set (Finset V)}

/-- A function that is constant on every simplex. -/
def IsLevel (K : Set (Finset V)) (f : V → A) : Prop :=
  ∀ s ∈ K, ∀ a ∈ s, ∀ c ∈ s, f a = f c

/-- The value at a fine vertex of a function constant on simplices. -/
noncomputable def fineLevel (f : V → A) : FineVertex K → A
  | ⟨.old a, _⟩ => f a
  | ⟨.mid e, h⟩ => f (Finset.card_pos.1 (show 0 < e.card by
      have := h.2; omega)).choose
  | ⟨.inner _ a, _⟩ => f a

variable {f : V → A} (hf : IsLevel K f)

include hf

/-- The middle of an edge takes the value of each of its ends. -/
theorem fineLevel_mid {e : Finset V} (h : Node.IsValid K (.mid e)) {a : V} (ha : a ∈ e) :
    fineLevel f (⟨.mid e, h⟩ : FineVertex K) = f a :=
  hf e h.1 _ (Finset.card_pos.1 (show 0 < e.card by have := h.2; omega)).choose_spec _ ha

/-- Adjacent fine vertices have the same value. -/
theorem fineLevel_eq_of_adj {p q : FineVertex K} (h : (fineGraph K).Adj p q) :
    fineLevel f p = fineLevel f q := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨q, hq⟩ := q
  replace h : p.Adjacent q := h
  cases p <;> cases q <;> simp only [Node.Adjacent] at h
  · exact (fineLevel_mid hf hq h).symm
  · exact congrArg f h
  · exact fineLevel_mid hf hp h
  · exact fineLevel_mid hf hp h.2
  · exact congrArg f h.symm
  · exact (fineLevel_mid hf hq h.2).symm
  · obtain ⟨rfl, -⟩ := h
    exact hf _ hp.1 _ hp.2.2 _ hq.2.2

/-- The value on fine vertices is again constant on simplices. -/
theorem isLevel_fineLevel : IsLevel (cliques (fineGraph K)) (fineLevel (K := K) f) := by
  intro s hs p hp q hq
  by_cases e : p = q
  · rw [e]
  · exact fineLevel_eq_of_adj hf (hs.2 hp hq e)

/-- The fine boundary takes the values of the boundary. -/
theorem fineLevel_fineBoundary [DecidableEq V] {X : Type v} {b : X → V} {σ : Equiv.Perm X}
    (h : IsBoundary K b σ) (x : X × Bool) : fineLevel f (fineBoundary h x) = f (b x.1) := by
  obtain ⟨x, _ | _⟩ := x
  · rfl
  · exact fineLevel_mid hf _ (by simp)

/-- An action that moves the values moves those of the fine vertices. -/
theorem fineLevel_map [DecidableEq V] {π : Type z} [Group π] [MulAction π A]
    (φ : π →* Equiv.Perm V) (hφ : ∀ g : π, ∀ s ∈ K, s.image (φ g) ∈ K)
    (h : ∀ g a, f (φ g a) = g • f a) (g : π) (p : FineVertex K) :
    fineLevel f (fineHom φ hφ g p) = g • fineLevel f p := by
  obtain ⟨p, hp⟩ := p
  cases p
  · exact h g _
  · rename_i e
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < e.card by have := hp.2; omega)
    rw [fineLevel_mid hf hp ha, ← h g a]
    exact fineLevel_mid hf (Subtype.property (fineHom φ hφ g ⟨.mid e, hp⟩))
      (Finset.mem_image_of_mem _ ha)
  · exact h g _

omit hf in
/-- A relation of being joined by an edge of the complex. -/
def EdgeRel [DecidableEq V] (K : Set (Finset V)) (a c : V) : Prop :=
  a ≠ c ∧ ({a, c} : Finset V) ∈ K

/-- If the fibres of `f` are connected by edges, so are those of its extension. -/
theorem fineLevel_reachable [DecidableEq V]
    (hconn : ∀ a c, f a = f c → Relation.ReflTransGen (EdgeRel K) a c) {p q : FineVertex K}
    (h : fineLevel f p = fineLevel f q) : (fineGraph K).Reachable p q := by
  obtain ⟨a, ha, hpa⟩ := fineGraph_reachable p
  obtain ⟨c, hc, hqc⟩ := fineGraph_reachable q
  have value : ∀ {r : FineVertex K} {x : V},
      (r.1 = .old x ∨ (fineGraph K).Adj (oldVertex x) r) → fineLevel f r = f x := by
    intro r x hr
    rcases hr with e | e
    · obtain ⟨r, hr'⟩ := r
      subst e
      rfl
    · exact (fineLevel_eq_of_adj hf e).symm
  have hac : (fineGraph K).Reachable (oldVertex a) (oldVertex c) := by
    have walk : ∀ x, Relation.ReflTransGen (EdgeRel K) a x →
        (fineGraph K).Reachable (oldVertex a) (oldVertex x) := fun x hx => by
      induction hx with
      | refl => rfl
      | tail _ hstep ih => exact ih.trans (fineGraph_reachable_of_edge hstep.1 hstep.2)
    exact walk c (hconn a c (by rw [← value ha, ← value hc, h]))
  exact hpa.symm.trans (hac.trans hqc)

omit hf in
/-- The clique complex of a reachable pair joins it by edges. -/
theorem reflTransGen_cliques [DecidableEq V] {G : SimpleGraph V} {a c : V}
    (h : G.Reachable a c) : Relation.ReflTransGen (EdgeRel (cliques G)) a c := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact Relation.ReflTransGen.head ⟨hadj.ne, pair_mem_cliques hadj⟩ ih

omit hf in
/-- The subdivision of a simply connected complex is a simply connected complex. -/
theorem isSimplyConnectedComplex_cliques [DecidableEq V] (hc : IsClosedComplex K)
    (hK : IsSimplyConnectedComplex.{u, v} K) :
    IsSimplyConnectedComplex.{u, v} (cliques (fineGraph K)) := by
  intro H _ ω h₂ h₃
  obtain ⟨g, hg⟩ := fineGraph_cocycle (ω := ω) hc hK
    (fun p q h => h₂ p q h.ne (pair_mem_cliques h)) (fun p q r h₁ h₂' h₃' => by
      refine h₃ p q r h₁.ne h₂'.ne h₃'.ne.symm ⟨?_, ?_⟩
      · exact Finset.card_le_three
      · rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
        simp [SimpleGraph.isClique_insert, h₁, h₂', h₃'.symm])
  exact ⟨g, fun p q hne h => hg p q (adj_of_pair_mem_cliques h hne)⟩

omit hf in
/-- The nodes that lie on a set of vertices. -/
def nodesWithin [DecidableEq V] (s : Finset V) : Finset (Node V) :=
  s.image Node.old ∪ s.powerset.image Node.mid ∪
    (s.powerset ×ˢ s).image fun p => Node.inner p.1 p.2

omit hf in
/-- The vertices on which a node lies. -/
def support [DecidableEq V] : Node V → Finset V
  | .old a => {a}
  | .mid e => e
  | .inner t _ => t

omit hf in
theorem mem_nodesWithin [DecidableEq V] {s : Finset V} {p : FineVertex K}
    (h : support p.1 ⊆ s) : p.1 ∈ nodesWithin s := by
  obtain ⟨p, hp⟩ := p
  cases p <;> simp only [support, nodesWithin, Finset.mem_union, Finset.mem_image,
    Finset.mem_product, Finset.mem_powerset] at *
  · exact .inl (.inl ⟨_, h (by simp), rfl⟩)
  · exact .inl (.inr ⟨_, h, rfl⟩)
  · exact .inr ⟨(_, _), ⟨h, h hp.2.2⟩, rfl⟩

omit hf in
/-- A clique of the fine graph lies on one simplex, or is a single old vertex, or is empty. -/
theorem exists_simplex_of_clique [DecidableEq V] {s : Finset (FineVertex K)}
    (hs : (fineGraph K).IsClique (s : Set (FineVertex K))) :
    (∃ t, (t ∈ K ∨ ∃ a, t = {a}) ∧ ∀ p ∈ s, support p.1 ⊆ t) ∨ s = ∅ := by
  rcases s.eq_empty_or_nonempty with h | h
  · exact .inr h
  left
  by_cases h₁ : ∃ p ∈ s, ∃ t a, p.1 = .inner t a
  · obtain ⟨⟨_, hp⟩, hps, t, a, rfl⟩ := h₁
    refine ⟨t, .inl hp.1, fun q hq => ?_⟩
    by_cases e : (⟨.inner t a, hp⟩ : FineVertex K) = q
    · subst e; exact le_rfl
    · have hadj := hs hps hq e
      obtain ⟨q, hq'⟩ := q
      replace hadj : (Node.inner t a).Adjacent q := hadj
      cases q <;> simp only [Node.Adjacent] at hadj <;> simp only [support]
      · subst hadj; simp [hp.2.2]
      · exact hadj.1
      · rw [hadj.1]
  by_cases h₂ : ∃ p ∈ s, ∃ e, p.1 = .mid e
  · obtain ⟨⟨_, hp⟩, hps, e, rfl⟩ := h₂
    refine ⟨e, .inl hp.1, fun q hq => ?_⟩
    by_cases he : (⟨.mid e, hp⟩ : FineVertex K) = q
    · subst he; exact le_rfl
    · have hadj := hs hps hq he
      obtain ⟨q, hq'⟩ := q
      replace hadj : (Node.mid e).Adjacent q := hadj
      cases q <;> simp only [Node.Adjacent] at hadj
      · simp [support, hadj]
      · exact absurd ⟨_, hq, _, _, rfl⟩ h₁
  · obtain ⟨⟨p, hp⟩, hps⟩ := h
    cases p with
    | old a =>
      refine ⟨{a}, .inr ⟨a, rfl⟩, fun q hq => ?_⟩
      by_cases e : (⟨.old a, hp⟩ : FineVertex K) = q
      · subst e; exact le_rfl
      · have hadj := hs hps hq e
        obtain ⟨q, hq'⟩ := q
        replace hadj : (Node.old a).Adjacent q := hadj
        cases q <;> simp only [Node.Adjacent] at hadj
        · exact absurd ⟨_, hq, _, rfl⟩ h₂
        · exact absurd ⟨_, hq, _, _, rfl⟩ h₁
    | mid e => exact absurd ⟨_, hps, _, rfl⟩ h₂
    | inner t a => exact absurd ⟨_, hps, _, _, rfl⟩ h₁

section Orbits

variable [DecidableEq V] {π : Type z} [Group π] (φ : π →* Equiv.Perm V)
  (hφ : ∀ g : π, ∀ s ∈ K, s.image (φ g) ∈ K)

omit hf

theorem support_map (g : V → V) (p : Node V) : support (p.map g) = (support p).image g := by
  cases p <;> simp [support, Node.map]

/-- Finitely many orbits of vertices and simplices give finitely many orbits of fine vertices. -/
theorem exists_orbit_nodes {E₀ : Finset V} (hV : ∀ a, ∃ g, φ g a ∈ E₀)
    {E₁ : Finset (Finset V)} (hK : ∀ s ∈ K, ∃ g, s.image (φ g) ∈ E₁) :
    ∃ E : Finset (FineVertex K), ∀ p, ∃ g, fineHom φ hφ g p ∈ E := by
  classical
  let F := (E₁ ∪ E₀.image fun a => {a}).biUnion nodesWithin
  refine ⟨F.subtype _, fun p => ?_⟩
  have key : ∀ g, (support p.1).image (φ g) ∈ E₁ ∪ E₀.image (fun a => {a}) →
      fineHom φ hφ g p ∈ F.subtype _ := fun g hg => by
    rw [Finset.mem_subtype, Finset.mem_biUnion]
    exact ⟨_, hg, mem_nodesWithin (support_map (φ g) p.1).le⟩
  obtain ⟨p, hp⟩ := p
  cases p with
  | old a =>
    obtain ⟨g, hg⟩ := hV a
    exact ⟨g, key g (Finset.mem_union_right _ (by simp [support, hg]))⟩
  | mid e =>
    obtain ⟨g, hg⟩ := hK e hp.1
    exact ⟨g, key g (Finset.mem_union_left _ hg)⟩
  | inner t a =>
    obtain ⟨g, hg⟩ := hK t hp.1
    exact ⟨g, key g (Finset.mem_union_left _ hg)⟩

/-- Finitely many orbits of vertices and simplices give finitely many orbits of cliques of the
fine graph. -/
theorem exists_orbit_cliques {E₀ : Finset V} (hV : ∀ a, ∃ g, φ g a ∈ E₀)
    {E₁ : Finset (Finset V)} (hK : ∀ s ∈ K, ∃ g, s.image (φ g) ∈ E₁) :
    ∃ E : Finset (Finset (FineVertex K)), ∀ s ∈ cliques (fineGraph K),
      ∃ g, s.image (fineHom φ hφ g) ∈ E := by
  classical
  let F := (E₁ ∪ E₀.image fun a => {a}).biUnion nodesWithin
  refine ⟨(F.subtype _).powerset, fun s hs => ?_⟩
  rcases exists_simplex_of_clique hs.2 with ⟨t, ht, hst⟩ | rfl
  · have : ∃ g, t.image (φ g) ∈ E₁ ∪ E₀.image (fun a => {a}) := by
      rcases ht with ht | ⟨a, rfl⟩
      · exact (hK t ht).imp fun g => Finset.mem_union_left _
      · exact (hV a).imp fun g hg => Finset.mem_union_right _ (by simp [hg])
    obtain ⟨g, hg⟩ := this
    refine ⟨g, Finset.mem_powerset.2 fun q hq => ?_⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    rw [Finset.mem_subtype, Finset.mem_biUnion]
    exact ⟨_, hg, mem_nodesWithin ((support_map (φ g) p.1).trans_le
      (Finset.image_subset_image (hst p hp)))⟩
  · exact ⟨1, by simp⟩

end Orbits

omit hf in
/-- A function constant on simplices takes no new values on fine vertices. -/
theorem fineLevel_mem_range {B A : Type*} {W : Set (Finset B)} {φ : B → A}
    (hφ : IsLevel W φ) (r : FineVertex W) : fineLevel φ r ∈ Set.range φ := by
  classical
  obtain ⟨b, hb, -⟩ := fineGraph_reachable (K := W) r
  rcases hb with e | e
  · obtain ⟨r, hr⟩ := r
    subst e
    exact ⟨b, rfl⟩
  · rw [← fineLevel_eq_of_adj hφ e]
    exact ⟨b, rfl⟩

end FinePattern
