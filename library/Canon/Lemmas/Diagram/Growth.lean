/-
Growing a part of a prime diagram code crossing by crossing.
-/
import Canon.Diagram.Prime
import Canon.Lemmas.Diagram.ArcPairCut
import Canon.Lemmas.Diagram.PrimeAlternating
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The next crossing

Let `S` be a set of crossings of a prime diagram code such that the other crossings hang together.
Then one of them is joined to `S` by an arc and can be taken away from the others without cutting
them apart.  So a disc that holds a part of the diagram, with a connected part outside, grows by
one crossing at a time, and all the discs on the way have a connected part outside.

A crossing outside `S` whose removal cuts the others apart leaves at least two parts.  Take such a
crossing `v` and such a part `K` with as few crossings as possible: then no crossing of `K` cuts
the others apart.  If no arc joined `K` to `S`, all arcs that leave `K` would lead to `v`.  They are
an even number, and not all four arcs at `v`; so there are two of them, and the diagram would not
be prime.

## Main results

* `SimpleGraph.preconnected_iff_closed`: connectedness of a set of vertices by its closed parts.
* `Diagram.PD.IsPrime.not_forall_eq_or_eq`: no part of a prime code is joined to the rest by two
  arcs.
* `Diagram.PD.IsPrime.exists_next_crossing`: the next crossing.
* `Diagram.PD.IsPrime.isDiscPart_induction`: what holds for single crossings and is kept by every
  step of this kind holds for every part that a disc cuts out.
-/

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {T : Set V}

/-- A set of vertices is connected exactly when no part of it, but for the empty one and the whole,
is closed under the edges between its vertices. -/
theorem preconnected_iff_closed :
    (G.induce T).Preconnected ↔
      ∀ K ⊆ T, K.Nonempty → (∀ x ∈ K, ∀ y ∈ T, G.Adj x y → y ∈ K) → K = T := by
  constructor
  · rintro h K hK ⟨x, hx⟩ hcl
    refine hK.antisymm fun y hy => ?_
    have key : ∀ a : T, Relation.ReflTransGen (G.induce T).Adj ⟨x, hK hx⟩ a → (a : V) ∈ K := by
      intro a ha
      induction ha with
      | refl => exact hx
      | @tail b c _ hbc ih => exact hcl b ih c c.2 hbc
    exact key ⟨y, hy⟩ ((reachable_iff_reflTransGen _ _).1 (h _ _))
  · rintro h ⟨x, hx⟩ ⟨y, hy⟩
    have hy' : y ∈ {z | ∃ hz : z ∈ T, (G.induce T).Reachable ⟨x, hx⟩ ⟨z, hz⟩} := by
      rw [h {z | ∃ hz : z ∈ T, (G.induce T).Reachable ⟨x, hx⟩ ⟨z, hz⟩} (fun z hz => hz.1)
        ⟨x, hx, Reachable.refl _⟩]
      · exact hy
      · rintro a ⟨ha, hxa⟩ b hb hab
        exact ⟨hb, hxa.trans (Adj.reachable (G := G.induce T) (u := ⟨a, ha⟩) (v := ⟨b, hb⟩) hab)⟩
    exact hy'.2

/-- Let `T` be a connected set of vertices, and let every part of `T` that a single vertex of `T`
cuts off contain a marked vertex.  Then there is a marked vertex of `T` whose removal leaves `T`
connected. -/
theorem exists_preconnected_induce_diff [Finite V] (hT : (G.induce T).Preconnected) {P : V → Prop}
    (h0 : ∃ x ∈ T, P x)
    (hP : ∀ v ∈ T, ∀ K ⊆ T \ {v}, K.Nonempty → K ≠ T \ {v} →
      (∀ x ∈ K, ∀ y ∈ T \ {v}, G.Adj x y → y ∈ K) → ∃ x ∈ K, P x) :
    ∃ c ∈ T, P c ∧ (G.induce (T \ {c})).Preconnected := by
  by_contra! hcon
  -- the parts that single vertices cut off
  let Q : V × Set V → Prop := fun p => p.1 ∈ T ∧ p.2 ⊆ T \ {p.1} ∧ p.2.Nonempty ∧
    p.2 ≠ T \ {p.1} ∧ ∀ x ∈ p.2, ∀ y ∈ T \ {p.1}, G.Adj x y → y ∈ p.2
  have hQ : ∀ c ∈ T, P c → ∃ K, Q (c, K) := by
    intro c hc hPc
    have h := hcon c hc hPc
    rw [preconnected_iff_closed] at h
    push Not at h
    obtain ⟨K, h1, h2, h3, h4⟩ := h
    exact ⟨K, hc, h1, h2, h4, h3⟩
  obtain ⟨x₀, hx₀, hPx₀⟩ := h0
  obtain ⟨K₀, hK₀⟩ := hQ x₀ hx₀ hPx₀
  obtain ⟨⟨v, K⟩, ⟨hv, hK, hKne, hKT, hKcl⟩, hmin⟩ :=
    Set.exists_min_image {p | Q p} (fun p => p.2.ncard) (Set.toFinite _) ⟨_, hK₀⟩
  obtain ⟨x, hxK, hPx⟩ := hP v hv K hK hKne hKT hKcl
  have hxT : x ∈ T := (hK hxK).1
  obtain ⟨K', -, hK', hK'ne, hK'T, hK'cl⟩ := hQ x hxT hPx
  have hvx : v ≠ x := fun e => (hK hxK).2 e.symm
  -- a part that `x` cuts off and that does not contain `v` is smaller
  have key : ∀ L ⊆ T \ {x}, L.Nonempty → L ≠ T \ {x} →
      (∀ a ∈ L, ∀ b ∈ T \ {x}, G.Adj a b → b ∈ L) → v ∈ L := by
    intro L hL hLne hLT hLcl
    by_contra hvL
    have h1 : L ⊆ K := by
      intro y hy
      by_contra hyK
      have h2 := preconnected_iff_closed.1 hT (L \ K) (fun a ha => (hL ha.1).1) ⟨y, hy, hyK⟩ ?_
      · exact ((h2 ▸ hxT : x ∈ L \ K)).2 hxK
      · rintro a ⟨haL, haK⟩ b hb hab
        have hav : a ≠ v := fun e => hvL (e ▸ haL)
        have hbx : b ≠ x := by
          rintro rfl
          exact haK (hKcl b hxK a ⟨(hL haL).1, hav⟩ hab.symm)
        have hbL := hLcl a haL b ⟨hb, hbx⟩ hab
        exact ⟨hbL, fun hbK => haK (hKcl b hbK a ⟨(hL haL).1, hav⟩ hab.symm)⟩
    have h2 := hmin (x, L) ⟨hxT, hL, hLne, hLT, hLcl⟩
    have h3 : L.ncard < K.ncard := Set.ncard_lt_ncard
      ⟨h1, fun h => (hL (h hxK)).2 rfl⟩ (Set.toFinite _)
    exact absurd h2 (not_le.2 h3)
  have hvK' := key K' hK' hK'ne hK'T hK'cl
  refine (key ((T \ {x}) \ K') Set.sdiff_subset ?_ ?_ ?_).2 hvK'
  · rw [Set.sdiff_nonempty]
    exact fun h => hK'T (hK'.antisymm h)
  · intro h
    obtain ⟨y, hy⟩ := hK'ne
    exact (h.ge (hK' hy)).2 hy
  · rintro a ⟨haT, haK'⟩ b hb hab
    exact ⟨hb, fun hbK' => haK' (hK'cl b hbK' a haT hab.symm)⟩

end SimpleGraph

namespace Diagram

namespace PD

variable {D : PD}

/-- The walk round a region that leaves a set of crossings comes back into it. -/
theorem exists_sameCycle_nextCorner_mem {K : Set D.Crossing} {u : D.Dart} (hu : u.1 ∈ K)
    (hu' : (D.edge u).1 ∉ K) :
    ∃ z, D.nextCorner.SameCycle u z ∧ z.1 ∉ K ∧ (D.edge z).1 ∈ K := by
  by_contra! hcon
  have key : ∀ n : ℕ, ((D.nextCorner ^ (n + 1)) u).1 ∉ K := by
    intro n
    induction n with
    | zero => exact hu'
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hcon _ (Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _)) ih
  obtain ⟨n, hn, hn'⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite D.nextCorner)
  refine key (n - 1) ?_
  rw [Nat.sub_add_cancel hn, hn']
  exact hu

/-- In a prime code no set of crossings is joined to the others by at most two arcs. -/
theorem IsPrime.not_forall_eq_or_eq (hP : D.IsPrime) {K : Set D.Crossing} {x : D.Dart}
    (hx : x.1 ∈ K) (hx' : (D.edge x).1 ∉ K) (y : D.Dart) :
    ¬ ∀ d : D.Dart, d.1 ∈ K → (D.edge d).1 ∉ K → d = x ∨ d = y := by
  intro h
  have key : ∀ {u v : D.Dart}, u.1 ∈ K → (D.edge u).1 ∉ K →
      (∀ d : D.Dart, d.1 ∈ K → (D.edge d).1 ∉ K → d = u ∨ d = v) →
      v.1 ∈ K ∧ (D.edge v).1 ∉ K ∧ D.nextCorner.SameCycle u (D.edge v) := by
    intro u v hu hu' huv
    obtain ⟨z, hz, hzK, hzK'⟩ := exists_sameCycle_nextCorner_mem hu hu'
    rcases huv (D.edge z) hzK' (by rwa [D.edge_edge]) with e | e
    · refine absurd hz ?_
      rw [← D.edge_edge z, e]
      exact D.not_sameCycle_nextCorner_edge u
    · rw [← e, D.edge_edge]
      exact ⟨hzK', hzK, hz⟩
  obtain ⟨hy, hy', hxy⟩ := key hx hx' h
  obtain ⟨-, -, hyx⟩ := key hy hy' fun d hd hd' => (h d hd hd').symm
  have := hP.2 x (D.edge y) hxy (by rw [D.edge_edge]; exact hyx.symm)
  exact hy' (this ▸ hx)

/-- The number of arcs that lead out of a set of crossings is even. -/
theorem even_card_filter_edge (K : Set D.Crossing) [DecidablePred (· ∈ K)] :
    Even (Finset.univ.filter fun d : D.Dart => d.1 ∈ K ∧ (D.edge d).1 ∉ K).card := by
  have key : ∀ (s : Finset D.Dart) (g : D.Dart → D.Dart), (∀ d ∈ s, g d ∈ s) →
      (∀ d, g (g d) = d) → (∀ d, g d ≠ d) → Even s.card := by
    intro s g hg hgg hne
    have h := Finset.sum_involution (s := s) (f := fun _ => (1 : ZMod 2)) (fun a _ => g a)
      (fun a ha => by decide) (fun a ha _ => hne a) hg (fun a _ => hgg a)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact (ZMod.natCast_eq_zero_iff_even).1 h
  have h1 := key (Finset.univ.filter fun d : D.Dart => d.1 ∈ K) D.opp (by simp [opp])
    (fun d => Prod.ext rfl ((by decide : ∀ i : ZMod 4, i + 2 + 2 = i) d.2))
    (fun d h => (by decide : ∀ i : ZMod 4, i + 2 ≠ i) d.2 (congrArg Prod.snd h))
  have h2 := key (Finset.univ.filter fun d : D.Dart => d.1 ∈ K ∧ (D.edge d).1 ∈ K) D.edge
    (by simp +contextual [D.edge_edge]) D.edge_edge D.edge_ne
  have h3 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun d : D.Dart => d.1 ∈ K) (fun d => (D.edge d).1 ∈ K)
  rw [Finset.filter_filter, Finset.filter_filter] at h3
  rw [← h3] at h1
  exact (Nat.even_add.1 h1).1 h2

/-- In a prime code, let the crossings outside `S` hang together, and let the crossing `v` among
them cut off the part `K` of the others.  Then an arc joins `K` to `S`. -/
theorem IsPrime.exists_edge_mem_of_cut (hP : D.IsPrime) {S K : Set D.Crossing} {v : D.Crossing}
    (hS : ((SimpleGraph.fromRel D.Adj).induce Sᶜ).Preconnected) (hv : v ∉ S) (hK : K ⊆ Sᶜ \ {v})
    (hne : K.Nonempty) (hKT : K ≠ Sᶜ \ {v})
    (hcl : ∀ x ∈ K, ∀ y ∈ Sᶜ \ {v}, (SimpleGraph.fromRel D.Adj).Adj x y → y ∈ K) :
    ∃ x ∈ K, ∃ i, (D.edge (x, i)).1 ∈ S := by
  classical
  by_contra! hcon
  have hvK : v ∉ K := fun h => (hK h).2 rfl
  -- an arc that leaves `K` leads to `v`
  have hout : ∀ d : D.Dart, d.1 ∈ K → (D.edge d).1 ∉ K → (D.edge d).1 = v := by
    intro d hd hd'
    by_contra hne'
    exact hd' (hcl d.1 hd _ ⟨hcon d.1 hd d.2, hne'⟩
      ((SimpleGraph.fromRel_adj _ _ _).2 ⟨fun e => hd' (e ▸ hd), Or.inl ⟨d.2, rfl⟩⟩))
  let W : Finset (ZMod 4) := Finset.univ.filter fun i => (D.edge (v, i)).1 ∈ K
  have hW0 : W.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    obtain ⟨x, hx⟩ := hne
    refine hvK (mem_of_closed_of_numPieces_le_one hP.1 (fun c hc i => ?_) hx v)
    by_contra hi
    have h1 := hout (c, i) hc hi
    have h2 : (D.edge (c, i)).2 ∈ W := by
      rw [Finset.mem_filter, ← h1]
      exact ⟨Finset.mem_univ _, by rwa [Prod.mk.eta, D.edge_edge]⟩
    simp [h0] at h2
  have hW4 : W ≠ Finset.univ := by
    intro h4
    have hmem : ∀ i, (D.edge (v, i)).1 ∈ K := fun i =>
      (Finset.mem_filter.1 (h4 ▸ Finset.mem_univ i : i ∈ W)).2
    have h1 := SimpleGraph.preconnected_iff_closed.1 hS ((Sᶜ \ {v}) \ K) (fun a ha => ha.1.1)
      (Set.sdiff_nonempty.2 fun h => hKT (hK.antisymm h)) ?_
    · exact (h1.ge hv).1.2 rfl
    · rintro a ⟨ha, haK⟩ b hb hab
      refine ⟨⟨hb, ?_⟩, fun hbK => haK (hcl b hbK a ha hab.symm)⟩
      rintro rfl
      rcases ((SimpleGraph.fromRel_adj _ _ _).1 hab).2 with h | ⟨i, rfl⟩
      · obtain ⟨i, rfl⟩ := D.adj_symm h
        exact haK (hmem i)
      · exact haK (hmem i)
  have hW : Even W.card := by
    have h1 := D.even_card_filter_edge K
    have h2 : (Finset.univ.filter fun d : D.Dart => d.1 ∈ K ∧ (D.edge d).1 ∉ K) =
        W.image fun i => D.edge (v, i) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, W]
      constructor
      · rintro ⟨hd, hd'⟩
        have h3 : (v, (D.edge d).2) = D.edge d := Prod.ext (hout d hd hd').symm rfl
        exact ⟨(D.edge d).2, by rwa [h3, D.edge_edge], by rw [h3, D.edge_edge]⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨hi, by rwa [D.edge_edge]⟩
    rw [h2, Finset.card_image_of_injective] at h1
    · exact h1
    · intro i j hij
      have h3 := congrArg D.edge hij
      simpa [D.edge_edge] using h3
  have h2 : W.card = 2 := by
    have h3 := (Finset.card_lt_iff_ne_univ W).2 hW4
    have h4 := hW0.card_pos
    rw [ZMod.card] at h3
    obtain ⟨k, hk⟩ := hW
    omega
  obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.1 h2
  have hmem : ∀ i, (D.edge (v, i)).1 ∈ K ↔ i = a ∨ i = b := fun i => by
    rw [← Finset.mem_singleton (a := b), ← Finset.mem_insert, ← hab, Finset.mem_filter]
    simp
  refine hP.not_forall_eq_or_eq (K := K) (x := D.edge (v, a)) ((hmem a).2 (Or.inl rfl))
    (by rwa [D.edge_edge]) (D.edge (v, b)) fun d hd hd' => ?_
  have h3 : (v, (D.edge d).2) = D.edge d := Prod.ext (hout d hd hd').symm rfl
  have h4 := (hmem (D.edge d).2).1 (by rwa [h3, D.edge_edge])
  refine h4.imp (fun e => ?_) fun e => ?_ <;> rw [← e, h3, D.edge_edge]

/-- A part of a diagram that a disc cuts out: it has a crossing, it is connected, and so is the rest
of the diagram. -/
structure IsDiscPart (D : PD) (S : Set D.Crossing) : Prop where
  /-- The part has a crossing. -/
  nonempty : S.Nonempty
  /-- The part is connected. -/
  inside : ((SimpleGraph.fromRel D.Adj).induce S).Preconnected
  /-- The rest is connected. -/
  outside : ((SimpleGraph.fromRel D.Adj).induce Sᶜ).Preconnected

/-- A connected set of crossings stays connected when a crossing joined to it is added. -/
theorem preconnected_induce_insert {S : Set D.Crossing} {c : D.Crossing}
    (hS : ((SimpleGraph.fromRel D.Adj).induce S).Preconnected) (hc : c ∉ S)
    (h : ∃ i, (D.edge (c, i)).1 ∈ S) :
    ((SimpleGraph.fromRel D.Adj).induce (insert c S)).Preconnected := by
  obtain ⟨i, hi⟩ := h
  have hadj : (SimpleGraph.fromRel D.Adj).Adj c (D.edge (c, i)).1 :=
    (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun e => hc (e ▸ hi), Or.inl ⟨i, rfl⟩⟩
  rw [SimpleGraph.preconnected_iff_closed] at hS ⊢
  intro K hK hne hcl
  have key : (D.edge (c, i)).1 ∈ K → K = insert c S := fun h => by
    have h1 := hS (K ∩ S) Set.inter_subset_right ⟨_, h, hi⟩ fun x hx y hy hxy =>
      ⟨hcl x hx.1 y (Or.inr hy) hxy, hy⟩
    refine hK.antisymm (Set.insert_subset (hcl _ h c (Or.inl rfl) hadj.symm) ?_)
    exact fun x hx => (h1.ge hx).1
  obtain ⟨x, hx⟩ := hne
  rcases hK hx with rfl | hxS
  · exact key (hcl x hx _ (Or.inr hi) hadj)
  · have h1 := hS (K ∩ S) Set.inter_subset_right ⟨x, hx, hxS⟩ fun x hx y hy hxy =>
      ⟨hcl x hx.1 y (Or.inr hy) hxy, hy⟩
    exact key (h1.ge hi).1

/-- **The next crossing.**  Let a part of a prime code and the rest of it be connected and not
empty.  Then some crossing of the rest is joined to the part by an arc and can be added to it, and
the part that arises and the rest are connected again. -/
theorem IsPrime.exists_next_crossing (hP : D.IsPrime) {S : Set D.Crossing} (hS : D.IsDiscPart S)
    (hS' : Sᶜ.Nonempty) :
    ∃ c ∉ S, (∃ i, (D.edge (c, i)).1 ∈ S) ∧ D.IsDiscPart (insert c S) := by
  have h0 : ∃ x ∈ Sᶜ, ∃ i, (D.edge (x, i)).1 ∈ S := by
    by_contra! hcon
    obtain ⟨x, hx⟩ := hS'
    obtain ⟨y, hy⟩ := hS.nonempty
    exact mem_of_closed_of_numPieces_le_one hP.1 hcon hx y hy
  obtain ⟨c, hc, hi, h⟩ := SimpleGraph.exists_preconnected_induce_diff hS.outside h0
    fun v hv K hK hne hKT hcl => hP.exists_edge_mem_of_cut hS.outside hv hK hne hKT hcl
  refine ⟨c, hc, hi, Set.insert_nonempty _ _, preconnected_induce_insert hS.inside hc hi, ?_⟩
  rwa [← Set.union_singleton, Set.compl_union]

/-- The rest of a part that a disc cuts out is such a part too, unless it is empty. -/
theorem IsDiscPart.compl {S : Set D.Crossing} (hS : D.IsDiscPart S) (h : Sᶜ.Nonempty) :
    D.IsDiscPart Sᶜ :=
  ⟨h, hS.outside, by rw [compl_compl]; exact hS.inside⟩

/-- A prime code stays connected when one of its crossings is taken away. -/
theorem IsPrime.isDiscPart_singleton (hP : D.IsPrime) (c : D.Crossing) : D.IsDiscPart {c} := by
  have huniv : ((SimpleGraph.fromRel D.Adj).induce (∅ : Set D.Crossing)ᶜ).Preconnected := by
    rw [SimpleGraph.preconnected_iff_closed]
    rintro K hK ⟨x, hx⟩ hcl
    refine hK.antisymm fun y _ => mem_of_closed_of_numPieces_le_one hP.1 (fun a ha i => ?_) hx y
    by_contra hi
    exact hi (hcl a ha _ (Set.notMem_empty _)
      ((SimpleGraph.fromRel_adj _ _ _).2 ⟨fun e => hi (e ▸ ha), Or.inl ⟨i, rfl⟩⟩))
  refine ⟨Set.singleton_nonempty c, SimpleGraph.preconnected_iff_closed.2 fun K hK hne _ =>
    hne.subset_singleton_iff.1 hK, SimpleGraph.preconnected_iff_closed.2 fun K hK hne hcl => ?_⟩
  have h : (∅ : Set D.Crossing)ᶜ \ {c} = {c}ᶜ := by simp [Set.compl_eq_univ_sdiff]
  by_contra hKc
  rw [← h] at hK hcl hKc
  obtain ⟨x, -, i, hi⟩ := hP.exists_edge_mem_of_cut huniv (Set.notMem_empty c) hK hne hKc hcl
  exact hi

/-- **Growth of discs.**  What holds for the single crossings of a prime code, and is kept when a
crossing is added to a part that a disc cuts out so that a disc cuts out the new part too, holds for
all parts that a disc cuts out. -/
theorem IsPrime.isDiscPart_induction (hP : D.IsPrime) {p : Set D.Crossing → Prop}
    (h0 : ∀ c, p {c})
    (h1 : ∀ S c, D.IsDiscPart S → c ∉ S → (∃ i, (D.edge (c, i)).1 ∈ S) →
      D.IsDiscPart (insert c S) → p S → p (insert c S))
    {S : Set D.Crossing} (hS : D.IsDiscPart S) : p S := by
  obtain ⟨n, hn⟩ : ∃ n, S.ncard = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    obtain ⟨c, hc, hcS⟩ : ∃ c ∈ S, D.IsDiscPart (insert c Sᶜ) := by
      rcases Sᶜ.eq_empty_or_nonempty with h | h
      · obtain ⟨c, hc⟩ := hS.nonempty
        refine ⟨c, hc, ?_⟩
        rw [h, insert_empty_eq]
        exact hP.isDiscPart_singleton c
      · obtain ⟨c, hc, -, h'⟩ := hP.exists_next_crossing (hS.compl h)
          (by rw [compl_compl]; exact hS.nonempty)
        exact ⟨c, Set.notMem_compl_iff.1 hc, h'⟩
    have hdiff : (insert c Sᶜ)ᶜ = S \ {c} := by
      rw [← Set.union_singleton, Set.compl_union, compl_compl]
      rfl
    rcases (S \ {c}).eq_empty_or_nonempty with h | h
    · rw [hS.nonempty.subset_singleton_iff.1 (Set.sdiff_eq_empty.1 h)]
      exact h0 c
    · have h2 := hcS.compl (hdiff ▸ h)
      rw [hdiff] at h2
      have h3 : insert c (S \ {c}) = S := by
        rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hc]
      rw [← h3]
      refine h1 _ c h2 (fun h => h.2 rfl) ?_ (h3.symm ▸ hS) (ih _ ?_ h2 rfl)
      · by_contra! hcon
        have h4 := SimpleGraph.preconnected_iff_closed.1 hS.inside {c}
          (Set.singleton_subset_iff.2 hc) (Set.singleton_nonempty c) ?_
        · rw [← h4, sdiff_self] at h
          exact h.ne_empty rfl
        · rintro x rfl y hy hxy
          obtain ⟨hne, h5⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hxy
          rcases h5 with h5 | h5
          · obtain ⟨i, rfl⟩ := h5
            exact absurd ⟨hy, hne.symm⟩ (hcon i)
          · obtain ⟨i, rfl⟩ := D.adj_symm h5
            exact absurd ⟨hy, hne.symm⟩ (hcon i)
      · rw [← hn]
        exact Set.ncard_sdiff_singleton_lt_of_mem hc (Set.toFinite _)

end PD

end Diagram
