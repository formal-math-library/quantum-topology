/-
Complexes that are surfaces with boundary, and their subdivisions.
-/
import Canon.Lemmas.Combinatorics.FinePattern.RimCycles

/-!
# Combinatorial surfaces

In a combinatorial surface with boundary every edge lies in two triangles, an edge of the boundary
in one, and the link of every vertex is connected. The fine subdivision is again one.

## Main definitions and results

* `FinePattern.IsSurfaceComplex`, `FinePattern.trianglesAt_cliques`.
* `FinePattern.isSurfaceComplex_fine`.
-/

universe u w

namespace FinePattern

variable {V : Type u} {X : Type w} [DecidableEq V]

/-- A combinatorial surface with the given boundary. -/
structure IsSurfaceComplex (K : Set (Finset V)) (b : X → V) (σ : Equiv.Perm X) : Prop where
  /-- It contains the edges of its triangles. -/
  closed : IsClosedComplex K
  /-- An edge of the boundary lies in one triangle. -/
  boundary : ∀ x, (trianglesAt K (b x) (b (σ x))).encard = 1
  /-- Every other edge lies in two. -/
  interior : ∀ a c, a ≠ c → ({a, c} : Finset V) ∈ K →
    (∀ x, ({a, c} : Finset V) ≠ {b x, b (σ x)}) → (trianglesAt K a c).encard = 2
  /-- The link of a vertex is connected. -/
  link : ∀ a, (linkGraph K a).Preconnected

/-- The triangles do not depend on the order of the pair. -/
theorem trianglesAt_comm (K : Set (Finset V)) (a c : V) :
    trianglesAt K a c = trianglesAt K c a := Set.ext fun d => by
  simp only [trianglesAt, Set.mem_ofPred_eq, Finset.insert_comm c a]
  tauto

/-- In a graph the triangles on an edge are the common neighbours of its ends. -/
theorem trianglesAt_cliques {G : SimpleGraph V} {p q : V} (h : G.Adj p q) :
    trianglesAt (cliques G) p q = {r | G.Adj p r ∧ G.Adj q r} := by
  ext r
  constructor
  · rintro ⟨hp, hq, -, hcl⟩
    exact ⟨hcl (by simp) (by simp) hp.symm, hcl (by simp) (by simp) hq.symm⟩
  · rintro ⟨hp, hq⟩
    refine ⟨hp.ne', hq.ne', Finset.card_le_three, ?_⟩
    simp [SimpleGraph.isClique_insert, h, hp, hq]

private theorem mem_trianglesAt {K : Set (Finset V)} {t : Finset V} (ht : t ∈ K ∧ t.card = 3)
    {a c : V} (hne : a ≠ c) (ha : a ∈ t) (hc : c ∈ t) :
    ∃ d ∈ trianglesAt K a c, t = {a, c, d} := by
  obtain ⟨d, hd⟩ := Finset.card_eq_one.1 (show ((t.erase a).erase c).card = 1 by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne.symm, hc⟩),
      Finset.card_erase_of_mem ha, ht.2])
  have hd' : d ∈ (t.erase a).erase c := by rw [hd]; simp
  simp only [Finset.mem_erase, ne_eq] at hd'
  have he : t = {a, c, d} := by
    rw [← hd, Finset.insert_erase (Finset.mem_erase.2 ⟨hne.symm, hc⟩), Finset.insert_erase ha]
  exact ⟨d, ⟨hd'.2.1, hd'.1, he ▸ ht.1⟩, he⟩

variable {K : Set (Finset V)} {b : X → V} {σ : Equiv.Perm X}

/-- The triangles of the subdivision on the two halves of an edge are those on the edge. -/
theorem encard_common_old_mid {a c : V} (hne : a ≠ c) (h : Node.IsValid K (.mid {a, c})) :
    {r : FineVertex K | (fineGraph K).Adj (oldVertex a) r ∧
      (fineGraph K).Adj ⟨.mid {a, c}, h⟩ r}.encard = (trianglesAt K a c).encard := by
  have valid : ∀ d ∈ trianglesAt K a c, Node.IsValid K (.inner {a, c, d} a) := fun d hd =>
    ⟨hd.2.2, by
      rw [Finset.card_insert_of_notMem (by simp [hne, hd.1.symm]), Finset.card_pair hd.2.1.symm],
      by simp⟩
  refine (Set.encard_congr (Equiv.ofBijective (fun d : trianglesAt K a c =>
    (⟨⟨.inner {a, c, d.1} a, valid d.1 d.2⟩, by
      simp [fineGraph_adj, oldVertex, Node.Adjacent, Finset.insert_subset_iff]⟩ :
      {r : FineVertex K | (fineGraph K).Adj (oldVertex a) r ∧
        (fineGraph K).Adj ⟨.mid {a, c}, h⟩ r})) ⟨?_, ?_⟩)).symm
  · rintro ⟨d, hd⟩ ⟨d', hd'⟩ e
    have e' : ({a, c, d} : Finset V) = {a, c, d'} :=
      ((Node.inner.injEq _ _ _ _).mp (congrArg (fun z => z.1.1) e)).1
    have : d ∈ ({a, c, d'} : Finset V) := e' ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact Subtype.ext (this.resolve_left hd.1 |>.resolve_left hd.2.1)
  · rintro ⟨⟨r, hr⟩, h₁, h₂⟩
    cases r <;> simp only [fineGraph_adj, oldVertex, Node.Adjacent] at h₁ h₂
    rename_i t a'
    subst h₁
    obtain ⟨d, hd, rfl⟩ := mem_trianglesAt ⟨hr.1, hr.2.1⟩ hne hr.2.2 (h₂.1 (by simp))
    exact ⟨⟨d, hd⟩, rfl⟩

/-- Every edge of the subdivision other than the halves of edges lies in two triangles. -/
theorem encard_common_of_inner (hc : IsClosedComplex K) {p q : FineVertex K} {t : Finset V}
    {a : V} (hq : q.1 = .inner t a) (h : (fineGraph K).Adj p q) :
    {r | (fineGraph K).Adj p r ∧ (fineGraph K).Adj q r}.encard = 2 := by
  obtain ⟨q, hq'⟩ := q
  obtain ⟨p, hp⟩ := p
  simp only at hq
  subst hq
  obtain ⟨ht, ht3, ha⟩ := hq'
  have two : ∀ {x y : FineVertex K}, x ≠ y →
      (∀ r, (fineGraph K).Adj ⟨p, hp⟩ r ∧ (fineGraph K).Adj ⟨.inner t a, ht, ht3, ha⟩ r ↔
        r = x ∨ r = y) →
      {r | (fineGraph K).Adj ⟨p, hp⟩ r ∧
        (fineGraph K).Adj ⟨.inner t a, ht, ht3, ha⟩ r}.encard = 2 := fun {x y} hne hiff => by
    rw [show {r | _} = ({x, y} : Set (FineVertex K)) from Set.ext fun r => by simpa using hiff r,
      Set.encard_pair hne]
  cases p <;> simp only [fineGraph_adj, Node.Adjacent] at h
  · obtain rfl := h.symm
    obtain ⟨c, d, hac, had, hcd, rfl⟩ : ∃ c d, a ≠ c ∧ a ≠ d ∧ c ≠ d ∧ t = {a, c, d} := by
      obtain ⟨c, hc', hne⟩ := t.exists_mem_ne (by omega) a
      obtain ⟨d, hd, rfl⟩ := mem_trianglesAt ⟨ht, ht3⟩ hne.symm ha hc'
      exact ⟨c, d, hne.symm, hd.1.symm, hd.2.1.symm, rfl⟩
    refine two
      (x := ⟨.mid {a, c}, hc _ ht ht3 _ (by simp [Finset.insert_subset_iff]) (Finset.card_pair hac),
        Finset.card_pair hac⟩)
      (y := ⟨.mid {a, d}, hc _ ht ht3 _ (by simp [Finset.insert_subset_iff]) (Finset.card_pair had),
        Finset.card_pair had⟩) ?_ fun r => ⟨?_, ?_⟩
    · intro e
      have e' : ({a, c} : Finset V) = {a, d} :=
        (Node.mid.injEq _ _).mp (congrArg Subtype.val e)
      have : c ∈ ({a, d} : Finset V) := e' ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact hcd (this.resolve_left hac.symm)
    · obtain ⟨r, hr⟩ := r
      cases r <;> simp only [fineGraph_adj, Node.Adjacent, Subtype.ext_iff, Node.mid.injEq,
        reduceCtorEq, or_false, and_imp, imp_false]
      · simp
      · intro he hsub _
        obtain ⟨x, hx, hxa⟩ := Finset.exists_mem_ne (by rw [hr.2]; omega) a
        have hex := (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset he (Finset.singleton_subset_iff.2 hx))
          (by rw [Finset.card_pair hxa.symm, hr.2])).symm
        have := hsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this.resolve_left hxa with rfl | rfl
        · exact .inl hex
        · exact .inr hex
      · exact fun e => e.2.2 e.1
    · rintro (rfl | rfl) <;> simp [fineGraph_adj, Node.Adjacent, Finset.insert_subset_iff]
  · obtain ⟨hsub, hae⟩ := h
    rename_i e
    obtain ⟨c, hce, hca⟩ := Finset.exists_mem_ne (by rw [hp.2]; omega) a
    obtain rfl : e = {a, c} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hae (Finset.singleton_subset_iff.2 hce))
      (by rw [Finset.card_pair hca.symm, hp.2])).symm
    refine two (x := ⟨.old a, trivial⟩) (y := ⟨.inner t c, ht, ht3, hsub hce⟩) (fun e => nomatch congrArg Subtype.val e)
      fun r => ⟨?_, ?_⟩
    · obtain ⟨r, hr⟩ := r
      cases r <;> simp only [fineGraph_adj, Node.Adjacent, Subtype.ext_iff, Node.old.injEq,
        Node.inner.injEq, reduceCtorEq, or_false, false_or, and_imp, imp_false]
      · exact fun _ h => h
      · simp
      · intro _ hx ht' hne
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        exact ⟨ht'.symm, hx.resolve_left hne.symm⟩
    · rintro (rfl | rfl) <;> simp [fineGraph_adj, Node.Adjacent, hsub, hca.symm]
  · obtain ⟨rfl, hba⟩ := h
    rename_i t c
    obtain ⟨d, hd, rfl⟩ := mem_trianglesAt ⟨ht, ht3⟩ hba.symm ha hp.2.2
    refine two
      (x := ⟨.mid {a, c}, hc _ ht ht3 _ (by simp [Finset.insert_subset_iff])
        (Finset.card_pair hba.symm), Finset.card_pair hba.symm⟩)
      (y := ⟨.inner {a, c, d} d, ht, ht3, by simp⟩) (fun e => nomatch congrArg Subtype.val e) fun r => ⟨?_, ?_⟩
    · obtain ⟨r, hr⟩ := r
      cases r <;> simp only [fineGraph_adj, Node.Adjacent, Subtype.ext_iff, Node.mid.injEq,
        Node.inner.injEq, reduceCtorEq, or_false, false_or, and_imp, imp_false]
      · exact fun e => hba (e.1.symm.trans e.2)
      · intro _ hce _ hae
        exact (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset hae (Finset.singleton_subset_iff.2 hce))
          (by rw [Finset.card_pair hba.symm, hr.2])).symm
      · intro ht' hx _ hx'
        have := ht'.symm ▸ hr.2.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        exact ⟨ht'.symm, (this.resolve_left hx'.symm).resolve_left hx.symm⟩
    · rintro (rfl | rfl) <;>
        simp [fineGraph_adj, Node.Adjacent, Finset.insert_subset_iff, hd.1.symm, hd.2.1.symm]

omit [DecidableEq V] in
private theorem adj_old_middle {a : V} {e : Finset V} {he : Node.IsValid K (.mid e)}
    (h : a ∈ e) : (fineGraph K).Adj (oldVertex a) ⟨.mid e, he⟩ := h

omit [DecidableEq V] in
private theorem adj_middle_inner {a : V} {e t : Finset V} {he : Node.IsValid K (.mid e)}
    {ht : Node.IsValid K (.inner t a)} (h : e ⊆ t) (h' : a ∈ e) :
    (fineGraph K).Adj ⟨.mid e, he⟩ ⟨.inner t a, ht⟩ := ⟨h, h'⟩

omit [DecidableEq V] in
private theorem adj_inner_inner {a c : V} {t : Finset V} {ha : Node.IsValid K (.inner t a)}
    {hc : Node.IsValid K (.inner t c)} (h : a ≠ c) :
    (fineGraph K).Adj ⟨.inner t a, ha⟩ ⟨.inner t c, hc⟩ := ⟨rfl, h⟩

omit [DecidableEq V] in
private theorem adj_old_inner {a : V} {t : Finset V} {ht : Node.IsValid K (.inner t a)} :
    (fineGraph K).Adj (oldVertex a) ⟨.inner t a, ht⟩ := rfl

/-- **The subdivision of a combinatorial surface is one.** -/
theorem isSurfaceComplex_fine (h : IsBoundary K b σ) (hK : IsSurfaceComplex K b σ) :
    IsSurfaceComplex (cliques (fineGraph K)) (fineBoundary h) (doublePerm σ) where
  closed := isClosedComplex_cliques _
  boundary := by
    rintro ⟨x, s⟩
    have hne : b x ≠ b (σ x) := fun e => h.apply_ne x (h.injective e).symm
    rw [trianglesAt_cliques ((isInducedBoundary_fine h).adj_iff _ _ |>.2 (.inl rfl))]
    cases s
    · exact (encard_common_old_mid hne _).trans (hK.boundary x)
    · simp only [doublePerm_true, fineBoundary]
      have hv : Node.IsValid K (.mid {b (σ x), b x}) :=
        Finset.pair_comm (b x) _ ▸ ⟨h.edge_mem x, Finset.card_pair hne⟩
      refine Eq.trans (congrArg Set.encard (Set.ext fun r => ?_))
        ((encard_common_old_mid hne.symm hv).trans ((trianglesAt_comm K _ _).symm ▸ hK.boundary x))
      simp [fineGraph_adj, oldVertex, Finset.pair_comm (b x), and_comm]
  interior p q hne hpq hbd := by
    have hadj := adj_of_pair_mem_cliques hpq hne
    rw [trianglesAt_cliques hadj]
    have base : ∀ a e (he : Node.IsValid K (.mid e)), a ∈ e →
        (∀ y, e ≠ {b y, b (σ y)}) →
        {r : FineVertex K | (fineGraph K).Adj (oldVertex a) r ∧
          (fineGraph K).Adj ⟨.mid e, he⟩ r}.encard = 2 := by
      intro a e he ha hy
      obtain ⟨c, hc, hca⟩ := Finset.exists_mem_ne (by rw [he.2]; omega) a
      obtain rfl : e = {a, c} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hc))
        (by rw [Finset.card_pair hca.symm, he.2])).symm
      exact (encard_common_old_mid hca.symm he).trans (hK.interior a c hca.symm he.1 hy)
    have free : ∀ a e (he : Node.IsValid K (.mid e)), a ∈ e →
        (oldVertex a = p ∧ (⟨.mid e, he⟩ : FineVertex K) = q ∨
          oldVertex a = q ∧ (⟨.mid e, he⟩ : FineVertex K) = p) →
        ∀ y, e ≠ {b y, b (σ y)} := by
      rintro a e he ha hpq' y rfl
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> rcases hpq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hbd (y, false) rfl
      · exact hbd (y, false) (Finset.pair_comm _ _)
      · exact hbd (y, true) (Finset.pair_comm _ _)
      · exact hbd (y, true) rfl
    obtain ⟨p, hp⟩ := p
    obtain ⟨q, hq⟩ := q
    cases q with
    | inner t a => exact encard_common_of_inner hK.closed rfl hadj
    | old a =>
      cases p with
      | old c => exact absurd hadj (by simp [fineGraph_adj, Node.Adjacent])
      | inner t c =>
        simp only [and_comm (a := (fineGraph K).Adj ⟨.inner t c, hp⟩ _)]
        exact encard_common_of_inner hK.closed rfl hadj.symm
      | mid e =>
        simp only [and_comm (a := (fineGraph K).Adj ⟨.mid e, hp⟩ _)]
        exact base a e hp hadj (free a e hp hadj (.inr ⟨rfl, rfl⟩))
    | mid e =>
      cases p with
      | mid f => exact absurd hadj (by simp [fineGraph_adj, Node.Adjacent])
      | inner t c =>
        simp only [and_comm (a := (fineGraph K).Adj ⟨.inner t c, hp⟩ _)]
        exact encard_common_of_inner hK.closed rfl hadj.symm
      | old a => exact base a e hq hadj (free a e hq hadj (.inl ⟨rfl, rfl⟩))
  link := by
    rintro p ⟨q, hq⟩ ⟨r, hr⟩
    let L := linkGraph (cliques (fineGraph K)) p
    have adjL : ∀ {q r : {c // p ≠ c ∧ ({p, c} : Finset _) ∈ cliques (fineGraph K)}},
        (fineGraph K).Adj q.1 r.1 → L.Reachable q r := fun {q r} hqr => by
      refine SimpleGraph.Adj.reachable ⟨fun e => hqr.ne (congrArg Subtype.val e), ?_⟩
      refine ⟨Finset.card_le_three, ?_⟩
      simp [SimpleGraph.isClique_insert, adj_of_pair_mem_cliques q.2.2 q.2.1,
        adj_of_pair_mem_cliques r.2.2 r.2.1, hqr]
    have mk : ∀ {c}, (fineGraph K).Adj p c →
        p ≠ c ∧ ({p, c} : Finset (FineVertex K)) ∈ cliques (fineGraph K) :=
      fun h => ⟨h.ne, pair_mem_cliques h⟩
    suffices ∀ x y (hx : (fineGraph K).Adj p x) (hy : (fineGraph K).Adj p y),
        L.Reachable ⟨x, mk hx⟩ ⟨y, mk hy⟩ from
      this q r (adj_of_pair_mem_cliques hq.2 hq.1) (adj_of_pair_mem_cliques hr.2 hr.1)
    obtain ⟨p, hp⟩ := p
    cases p with
    | old a =>
      have toMid : ∀ x (hx : (fineGraph K).Adj ⟨.old a, hp⟩ x), ∃ c, ∃ hc : a ≠ c ∧
          ({a, c} : Finset V) ∈ K, L.Reachable ⟨x, mk hx⟩
            ⟨⟨.mid {a, c}, hc.2, Finset.card_pair hc.1⟩,
              mk (adj_old_middle (Finset.mem_insert_self _ _))⟩ := by
        rintro ⟨x, hx'⟩ hx
        cases x with
        | old c => exact absurd hx (by simp [fineGraph_adj, Node.Adjacent])
        | mid e =>
          obtain ⟨c, hc, hca⟩ := Finset.exists_mem_ne (by rw [hx'.2]; omega) a
          obtain rfl : e = {a, c} := (Finset.eq_of_subset_of_card_le
            (Finset.insert_subset hx (Finset.singleton_subset_iff.2 hc))
            (by rw [Finset.card_pair hca.symm, hx'.2])).symm
          exact ⟨c, ⟨hca.symm, hx'.1⟩, .refl _⟩
        | inner t a' =>
          have e : a = a' := hx
          subst e
          obtain ⟨c, hc, hca⟩ := t.exists_mem_ne (by rw [hx'.2.1]; omega) a
          have hsub : ({a, c} : Finset V) ⊆ t :=
            Finset.insert_subset hx'.2.2 (Finset.singleton_subset_iff.2 hc)
          exact ⟨c, ⟨hca.symm, hK.closed t hx'.1 hx'.2.1 _ hsub (Finset.card_pair hca.symm)⟩,
            adjL (adj_middle_inner hsub (Finset.mem_insert_self _ _)).symm⟩
      intro x y hx hy
      obtain ⟨c, hc, hxc⟩ := toMid x hx
      obtain ⟨d, hd, hyd⟩ := toMid y hy
      refine hxc.trans (SimpleGraph.Reachable.trans ?_ hyd.symm)
      have key : ∀ {c d : {c // a ≠ c ∧ ({a, c} : Finset V) ∈ K}},
          (linkGraph K a).Adj c d →
          L.Reachable ⟨⟨.mid {a, c.1}, c.2.2, Finset.card_pair c.2.1⟩,
              mk (adj_old_middle (Finset.mem_insert_self _ _))⟩
            ⟨⟨.mid {a, d.1}, d.2.2, Finset.card_pair d.2.1⟩,
              mk (adj_old_middle (Finset.mem_insert_self _ _))⟩ := fun {c d} hcd => by
        have h3 : ({a, c.1, d.1} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [c.2.1, d.2.1]),
            Finset.card_pair fun e => hcd.1 (Subtype.ext e)]
        refine (adjL (r := ⟨⟨.inner {a, c.1, d.1} a, hcd.2, h3, by simp⟩,
          mk adj_old_inner⟩) ?_).trans (adjL ?_) <;>
          simp [fineGraph_adj, Node.Adjacent, Finset.insert_subset_iff]
      have walk : ∀ {c d : {c // a ≠ c ∧ ({a, c} : Finset V) ∈ K}},
          (linkGraph K a).Walk c d →
          L.Reachable ⟨⟨.mid {a, c.1}, c.2.2, Finset.card_pair c.2.1⟩,
              mk (adj_old_middle (Finset.mem_insert_self _ _))⟩
            ⟨⟨.mid {a, d.1}, d.2.2, Finset.card_pair d.2.1⟩,
              mk (adj_old_middle (Finset.mem_insert_self _ _))⟩ := fun w => by
        induction w with
        | nil => rfl
        | cons h _ ih => exact (key h).trans ih
      obtain ⟨w⟩ := hK.link a ⟨c, hc⟩ ⟨d, hd⟩
      exact walk w
    | mid e =>
      obtain ⟨a, c, hac, rfl⟩ := Finset.card_eq_two.1 hp.2
      obtain ⟨d, hd⟩ : (trianglesAt K a c).Nonempty := by
        rw [← Set.one_le_encard_iff_nonempty]
        by_cases hb : ∀ y, ({a, c} : Finset V) ≠ {b y, b (σ y)}
        · rw [hK.interior a c hac hp.1 hb]; norm_num
        · simp only [not_forall, not_not] at hb
          obtain ⟨y, hy⟩ := hb
          rcases (Sym2.ext fun z => by simpa using congrArg (z ∈ ·) hy :
            s(a, c) = s(b y, b (σ y))) |> Sym2.eq_iff.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hK.boundary y]
          · rw [trianglesAt_comm, hK.boundary y]
      have h3 : ({a, c, d} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hac, hd.1.symm]),
          Finset.card_pair hd.2.1.symm]
      suffices ∀ x (hx : (fineGraph K).Adj ⟨.mid {a, c}, hp⟩ x), L.Reachable ⟨x, mk hx⟩
          ⟨oldVertex a, mk (adj_old_middle (Finset.mem_insert_self a {c})).symm⟩ from
        fun x y hx hy => (this x hx).trans (this y hy).symm
      rintro ⟨x, hx'⟩ hx
      cases x with
      | mid f => exact absurd hx (by simp [fineGraph_adj, Node.Adjacent])
      | inner t z =>
        obtain ⟨hsub, hz⟩ : _ ∧ _ := hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        have ha : a ∈ t := hsub (by simp)
        rcases hz with rfl | rfl
        · exact adjL adj_old_inner.symm
        · exact (adjL (r := ⟨⟨.inner t a, hx'.1, hx'.2.1, ha⟩,
            mk (adj_middle_inner hsub (Finset.mem_insert_self _ _))⟩)
            (adj_inner_inner hac.symm)).trans (adjL adj_old_inner.symm)
      | old z =>
        have hz : z = a ∨ z = c := by simpa [fineGraph_adj, Node.Adjacent] using hx
        rcases hz with rfl | rfl
        · rfl
        · refine (adjL (r := ⟨⟨.inner {a, z, d} z, hd.2.2, h3, by simp⟩,
            mk (adj_middle_inner (by simp [Finset.insert_subset_iff]) (by simp))⟩)
            adj_old_inner).trans ?_
          exact (adjL (r := ⟨⟨.inner {a, z, d} a, hd.2.2, h3, by simp⟩,
            mk (adj_middle_inner (by simp [Finset.insert_subset_iff]) (by simp))⟩)
            (adj_inner_inner hac.symm)).trans (adjL adj_old_inner.symm)
    | inner t a =>
      obtain ⟨ht, ht3, ha⟩ := hp
      suffices ∀ x (hx : (fineGraph K).Adj ⟨.inner t a, ht, ht3, ha⟩ x),
          L.Reachable ⟨x, mk hx⟩ ⟨oldVertex a, mk adj_old_inner.symm⟩ from
        fun x y hx hy => (this x hx).trans (this y hy).symm
      rintro ⟨x, hx'⟩ hx
      cases x with
      | old z =>
        obtain rfl : z = a := hx
        rfl
      | mid f => exact adjL (adj_old_middle hx.2).symm
      | inner t' z =>
        obtain ⟨rfl, hza⟩ : _ ∧ _ := hx
        have hsub : ({a, z} : Finset V) ⊆ t :=
          Finset.insert_subset ha (Finset.singleton_subset_iff.2 hx'.2.2)
        refine (adjL (r := ⟨⟨.mid {a, z}, hK.closed t ht ht3 _ hsub (Finset.card_pair hza),
          Finset.card_pair hza⟩, mk (adj_middle_inner hsub (by simp)).symm⟩)
          (adj_middle_inner hsub (by simp)).symm).trans
          (adjL (adj_old_middle (Finset.mem_insert_self _ _)).symm)

end FinePattern
