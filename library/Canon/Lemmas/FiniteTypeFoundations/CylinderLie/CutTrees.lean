/-
Cutting a connected graph to a tree.
-/
import Canon.Lemmas.Jacobi.TreeWord
import Canon.Lemmas.Jacobi.Connected
import Canon.Jacobi.Connected

/-!
# Cutting a connected graph to a tree

A graph with legs `L` is cut at edges by giving it, for each cut edge, two more legs, one on each
half. A connected graph can be cut to a tree: while it has a cycle it has an edge whose ends stay
linked without it, since otherwise the part seen through a half-edge would shrink at every step
of a walk that does not turn back.

## Main definitions

* `CutTree.glued`, `CutTree.IsCut`: a graph is a cut of another.

## Main results

* `CutTree.exists_linkedOff_of_hasCycle`: a graph with a cycle has an edge that is no bridge.
* `CutTree.exists_isCut_tree`: every connected graph can be cut to a tree.
-/

noncomputable section

namespace FiniteTypeFoundations.CutTree

open Jacobi Jacobi.Diagram

variable {V L M : Type}

/-- Two vertices are adjacent by an edge other than that of `e`. -/
def AdjOff (D : Diagram V L) (e : HalfEdge V L) (a b : V ⊕ L) : Prop :=
  ∃ z, z ≠ e ∧ z ≠ D.pair e ∧ vertexOf z = a ∧ vertexOf (D.pair z) = b

/-- Two vertices are linked without the edge of `e`. -/
def LinkedOff (D : Diagram V L) (e : HalfEdge V L) : V ⊕ L → V ⊕ L → Prop :=
  Relation.ReflTransGen (AdjOff D e)

/-- A chain that avoids the edge of `x` avoids also that of `y`, or leads to an end of it. -/
theorem LinkedOff.avoid {D : Diagram V L} {x y : HalfEdge V L} {a b : V ⊕ L}
    (h : LinkedOff D y a b) :
    LinkedOff D x a b ∨ LinkedOff D y a (vertexOf x) ∨ LinkedOff D y a (vertexOf (D.pair x)) := by
  induction h with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail b c hab hbc ih =>
    obtain ⟨z, hz, hz', rfl, rfl⟩ := hbc
    rcases ih with ih | ih
    · by_cases h1 : z = x
      · subst h1
        exact Or.inr (Or.inl hab)
      by_cases h2 : z = D.pair x
      · subst h2
        exact Or.inr (Or.inr hab)
      exact Or.inl (ih.tail ⟨z, h1, h2, rfl, rfl⟩)
    · exact Or.inr ih

/-- The same edge named by its other half. -/
theorem linkedOff_pair {D : Diagram V L} {x : HalfEdge V L} {a b : V ⊕ L}
    (h : LinkedOff D (D.pair x) a b) : LinkedOff D x a b :=
  Relation.ReflTransGen.mono (fun _ _ ⟨z, h1, h2, h3, h4⟩ =>
    ⟨z, by rwa [D.pair_pair] at h2, h1, h3, h4⟩) _ _ h

/-- Linking without an edge is symmetric. -/
theorem LinkedOff.symm {D : Diagram V L} {x : HalfEdge V L} {a b : V ⊕ L}
    (h : LinkedOff D x a b) : LinkedOff D x b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    obtain ⟨z, h1, h2, rfl, rfl⟩ := hbc
    refine Relation.ReflTransGen.head ⟨D.pair z, fun e => h2 ?_, fun e => h1 ?_, rfl, ?_⟩ ih
    · rw [← e, D.pair_pair]
    · exact D.pair.injective e
    · rw [D.pair_pair]

/-- What a half-edge sees: the vertices linked to the other end of its edge without that edge. -/
def seen (D : Diagram V L) (x : HalfEdge V L) : Set (V ⊕ L) :=
  {a | LinkedOff D x (vertexOf (D.pair x)) a}

/-- Where every edge is a bridge a step makes strictly smaller what is seen. -/
theorem seen_ssubset {D : Diagram V L}
    (hb : ∀ x, ¬ LinkedOff D x (vertexOf (D.pair x)) (vertexOf x)) {x y : HalfEdge V L}
    (h : D.Step x y) : seen D y ⊂ seen D x := by
  obtain ⟨hv, hne⟩ := h
  have hxy : y ≠ x := fun e => hb x (by rw [← hv, e]; exact Relation.ReflTransGen.refl)
  have hmem : LinkedOff D x (vertexOf (D.pair x)) (vertexOf (D.pair y)) :=
    Relation.ReflTransGen.single ⟨y, hxy, hne, hv, rfl⟩
  refine ⟨fun a ha => ?_, fun hsub => hb y (hsub (show LinkedOff D x _ _ from
    hv ▸ Relation.ReflTransGen.refl))⟩
  rcases LinkedOff.avoid (x := x) ha with h1 | h1 | h1
  · exact hmem.trans h1
  · -- the end of the edge of `x` and its other end are linked off the edge of `y`
    refine absurd (h1.trans (Relation.ReflTransGen.single
      ⟨x, fun e => hxy e.symm, fun e => hne ?_, rfl, rfl⟩)) (hv ▸ hb y)
    rw [e, D.pair_pair]
  · exact absurd h1 (hv ▸ hb y)

/-- **A graph with a cycle has an edge that is no bridge.** -/
theorem exists_linkedOff_of_hasCycle {D : Diagram V L} (h : D.HasCycle) :
    ∃ x, LinkedOff D x (vertexOf (D.pair x)) (vertexOf x) := by
  by_contra hb
  obtain ⟨x, hx⟩ := h
  have key : ∀ y, Relation.TransGen D.Step x y → seen D y ⊂ seen D x := fun y hy => by
    induction hy with
    | single h => exact seen_ssubset (not_exists.mp hb) h
    | tail _ h ih => exact (seen_ssubset (not_exists.mp hb) h).trans ih
  exact (key x hx).ne rfl

/-- An edge that is no bridge joins two trivalent vertices. -/
theorem exists_inl_of_linkedOff {D : Diagram V L} {x : HalfEdge V L}
    (h : LinkedOff D x (vertexOf (D.pair x)) (vertexOf x)) :
    ∃ p q, x = Sum.inl p ∧ D.pair x = Sum.inl q := by
  have key : ∀ y : HalfEdge V L, LinkedOff D y (vertexOf (D.pair y)) (vertexOf y) →
      ∃ q, D.pair y = Sum.inl q := by
    intro y hy
    rcases hp : D.pair y with q | l
    · exact ⟨q, rfl⟩
    rw [hp] at hy
    rcases Relation.ReflTransGen.cases_head hy with h0 | ⟨b, ⟨z, hz1, hz2, hz3, -⟩, -⟩
    · rcases y with q | l'
      · simp [vertexOf] at h0
      · exact absurd hp (by
          rw [show l = l' by simpa [vertexOf] using h0]
          exact D.pair_ne _)
    · rcases z with q | l'
      · simp [vertexOf] at hz3
      · exact absurd (by rw [hp]; simpa [vertexOf] using hz3) hz2
  obtain ⟨q, hq⟩ := key x h
  have h' : LinkedOff D (D.pair x) (vertexOf (D.pair (D.pair x))) (vertexOf (D.pair x)) := by
    rw [D.pair_pair]
    exact linkedOff_pair (x := D.pair x) (by rw [D.pair_pair]; exact h.symm)
  obtain ⟨p, hp⟩ := key (D.pair x) h'
  rw [D.pair_pair] at hp
  exact ⟨p, q, hp, hq⟩

/-- The half-edges of a graph among those of the graph with more legs. -/
abbrev keep (N : Type) : HalfEdge V M → HalfEdge V (M ⊕ N) :=
  Sum.map id Sum.inl

open Classical in
/-- The partner function of the graph cut at the edge of `x`. -/
def cutPair (D : Diagram V M) (x : HalfEdge V M) : HalfEdge V (M ⊕ Bool) → HalfEdge V (M ⊕ Bool)
  | Sum.inr (Sum.inr false) => keep Bool x
  | Sum.inr (Sum.inr true) => keep Bool (D.pair x)
  | Sum.inl p =>
    if Sum.inl p = x then Sum.inr (Sum.inr false)
    else if Sum.inl p = D.pair x then Sum.inr (Sum.inr true) else keep Bool (D.pair (Sum.inl p))
  | Sum.inr (Sum.inl m) =>
    if Sum.inr m = x then Sum.inr (Sum.inr false)
    else if Sum.inr m = D.pair x then Sum.inr (Sum.inr true) else keep Bool (D.pair (Sum.inr m))

open Classical in
theorem cutPair_keep (D : Diagram V M) (x y : HalfEdge V M) :
    cutPair D x (keep Bool y) =
      if y = x then Sum.inr (Sum.inr false)
      else if y = D.pair x then Sum.inr (Sum.inr true) else keep Bool (D.pair y) := by
  rcases y with p | m <;> rfl

theorem cutPair_involutive (D : Diagram V M) (x : HalfEdge V M) :
    Function.Involutive (cutPair D x) := by
  classical
  intro z
  have hkeep : ∀ y : HalfEdge V M, cutPair D x (cutPair D x (keep Bool y)) = keep Bool y := by
    intro y
    rw [cutPair_keep]
    by_cases h1 : y = x
    · rw [if_pos h1, h1]
      rfl
    by_cases h2 : y = D.pair x
    · rw [if_neg h1, if_pos h2, h2]
      rfl
    rw [if_neg h1, if_neg h2, cutPair_keep, if_neg fun e => h2 (by rw [← e, D.pair_pair]),
      if_neg fun e => h1 (D.pair.injective e), D.pair_pair]
  rcases z with p | m | b
  · exact hkeep (Sum.inl p)
  · exact hkeep (Sum.inr m)
  · cases b
    · exact (cutPair_keep D x x).trans (if_pos rfl)
    · exact (cutPair_keep D x (D.pair x)).trans (by rw [if_neg (D.pair_ne x), if_pos rfl])

theorem cutPair_ne (D : Diagram V M) (x : HalfEdge V M) (z : HalfEdge V (M ⊕ Bool)) :
    cutPair D x z ≠ z := by
  classical
  have hkeep : ∀ y : HalfEdge V M, cutPair D x (keep Bool y) ≠ keep Bool y := by
    intro y
    rw [cutPair_keep]
    split_ifs
    · rcases y with p | m <;> simp
    · rcases y with p | m <;> simp
    · intro e
      exact D.pair_ne y ((Function.Injective.sumMap Function.injective_id Sum.inl_injective) e)
  rcases z with p | m | b
  · exact hkeep (Sum.inl p)
  · exact hkeep (Sum.inr m)
  · cases b
    · change keep Bool x ≠ _
      rcases x with p | m <;> simp
    · change keep Bool (D.pair x) ≠ _
      rcases D.pair x with p | m <;> simp

/-- The graph cut at the edge of `x`: its halves end at two new legs. -/
def cutAt (D : Diagram V M) (x : HalfEdge V M) : Diagram V (M ⊕ Bool) where
  pair := Function.Involutive.toPerm _ (cutPair_involutive D x)
  pair_pair := cutPair_involutive D x
  pair_ne := cutPair_ne D x
  finite_vertices := D.finite_vertices
  finite_legs := by
    have := D.finite_legs
    infer_instance

open Classical in
theorem cutAt_pair_keep (D : Diagram V M) (x y : HalfEdge V M) :
    (cutAt D x).pair (keep Bool y) =
      if y = x then Sum.inr (Sum.inr false)
      else if y = D.pair x then Sum.inr (Sum.inr true) else keep Bool (D.pair y) :=
  cutPair_keep D x y

/-- Cutting an edge that is no bridge keeps a graph connected. -/
theorem connected_cutAt {D : Diagram V M} (hc : D.Connected) {x : HalfEdge V M}
    (h : LinkedOff D x (vertexOf (D.pair x)) (vertexOf x)) : (cutAt D x).Connected := by
  classical
  have hvert : ∀ y : HalfEdge V M, vertexOf (keep Bool y) = Sum.map id Sum.inl (vertexOf y) := by
    rintro (⟨v, i⟩ | m) <;> rfl
  have hoff : ∀ a b, LinkedOff D x a b →
      (cutAt D x).Linked (Sum.map id Sum.inl a) (Sum.map id Sum.inl b) := by
    intro a b hab
    induction hab with
    | refl => exact Linked.refl _ _
    | tail _ hbc ih =>
      obtain ⟨z, h1, h2, rfl, rfl⟩ := hbc
      refine ih.trans ?_
      have := (cutAt D x).linked_pair (keep Bool z)
      rwa [cutAt_pair_keep, if_neg h1, if_neg h2, hvert, hvert] at this
  have hall : ∀ a b, D.Linked a b →
      (cutAt D x).Linked (Sum.map id Sum.inl a) (Sum.map id Sum.inl b) := by
    intro a b hab
    induction hab with
    | refl => exact Linked.refl _ _
    | tail _ hbc ih =>
      obtain ⟨z, rfl, rfl⟩ := hbc
      refine ih.trans ?_
      by_cases h1 : z = x
      · subst h1
        exact (hoff _ _ h).symm
      by_cases h2 : z = D.pair x
      · subst h2
        rw [D.pair_pair]
        exact hoff _ _ h
      exact hoff _ _ (Relation.ReflTransGen.single ⟨z, h1, h2, rfl, rfl⟩)
  obtain ⟨⟨a₀⟩, hlink⟩ := hc
  have hroot : ∀ a, (cutAt D x).Linked a (Sum.map id Sum.inl a₀) := by
    have hnew : ∀ b : Bool, ∃ y : HalfEdge V M,
        (cutAt D x).Linked (Sum.inr (Sum.inr b)) (Sum.map id Sum.inl (vertexOf y)) := by
      intro b
      have := (cutAt D x).linked_pair (Sum.inr (Sum.inr b))
      cases b
      · exact ⟨x, (hvert x) ▸ this⟩
      · exact ⟨D.pair x, (hvert (D.pair x)) ▸ this⟩
    rintro (v | m | b)
    · exact hall (Sum.inl v) a₀ (hlink _ _)
    · exact hall (Sum.inr m) a₀ (hlink _ _)
    · obtain ⟨y, hy⟩ := hnew b
      exact hy.trans (hall _ a₀ (hlink _ _))
  exact ⟨⟨Sum.map id Sum.inl a₀⟩, fun a b => (hroot a).trans (hroot b).symm⟩

/-- The edges of a half-edge that is glued back: across a leg of a cut to the edge of the other
leg of that cut. -/
def glued {C : Type} (D : Diagram V (L ⊕ C × Bool)) :
    HalfEdge V (L ⊕ C × Bool) → HalfEdge V (L ⊕ C × Bool)
  | Sum.inr (Sum.inr (c, b)) => D.pair (Sum.inr (Sum.inr (c, !b)))
  | Sum.inl p => Sum.inl p
  | Sum.inr (Sum.inl l) => Sum.inr (Sum.inl l)

/-- `D` is `G` cut at the edges indexed by `C`. -/
def IsCut {C : Type} (G : Diagram V L) (D : Diagram V (L ⊕ C × Bool)) : Prop :=
  ∀ x : HalfEdge V L, keep (C × Bool) (G.pair x) = glued D (D.pair (keep (C × Bool) x))

/-- A graph is itself cut at no edge. -/
theorem exists_isCut_self (G : Diagram V L) (hc : G.Connected) :
    ∃ D : Diagram V (L ⊕ Empty × Bool), D.Connected ∧ IsCut G D := by
  refine ⟨G.relabelLegs (Equiv.sumEmpty L (Empty × Bool)).symm,
    hc.relabelLegs _, fun x => ?_⟩
  have h : (keep (Empty × Bool) : HalfEdge V L → _) =
      Equiv.sumCongr (Equiv.prodCongr (Equiv.refl V) (Equiv.refl (Fin 3)))
        (Equiv.sumEmpty L (Empty × Bool)).symm := by
    funext y
    rcases y with p | l <;> rfl
  have hp : (G.relabelLegs (Equiv.sumEmpty L (Empty × Bool)).symm).pair (keep (Empty × Bool) x) =
      keep (Empty × Bool) (G.pair x) := by
    rcases x with p | l
    · rw [show (keep (Empty × Bool) (Sum.inl p : HalfEdge V L)) = Sum.inl p from rfl,
        relabelLegs_pair_inl]
      rcases G.pair (Sum.inl p) with q | l <;> rfl
    · rw [show (keep (Empty × Bool) (Sum.inr l : HalfEdge V L)) =
        Sum.inr ((Equiv.sumEmpty L (Empty × Bool)).symm l) from rfl, relabelLegs_pair_inr]
      rcases G.pair (Sum.inr l) with q | l' <;> rfl
  rw [hp]
  rcases G.pair x with p | l <;> rfl

/-- The edges between trivalent vertices, by their half-edges. -/
def innerEdges [Fintype V] (D : Diagram V L) : Finset (V × Fin 3) :=
  letI := Classical.decPred fun p : V × Fin 3 => ∃ q, D.pair (Sum.inl p) = Sum.inl q
  Finset.univ.filter fun p => ∃ q, D.pair (Sum.inl p) = Sum.inl q

theorem mem_innerEdges [Fintype V] {D : Diagram V L} {p : V × Fin 3} :
    p ∈ innerEdges D ↔ ∃ q, D.pair (Sum.inl p) = Sum.inl q := by
  simp [innerEdges]

/-- The cut at an edge that is no bridge: one cut more, the other edges between trivalent
vertices kept. -/
theorem exists_cut_at [Fintype V] {C : Type} {G : Diagram V L} {D : Diagram V (L ⊕ C × Bool)}
    (hc : D.Connected) (hG : IsCut G D) {x : HalfEdge V (L ⊕ C × Bool)}
    (hx : LinkedOff D x (vertexOf (D.pair x)) (vertexOf x)) :
    ∃ D' : Diagram V (L ⊕ Option C × Bool), D'.Connected ∧ IsCut G D' ∧
      (∀ r s : V × Fin 3, Sum.inl r ≠ x → Sum.inl r ≠ D.pair x →
        D.pair (Sum.inl r) = Sum.inl s → D'.pair (Sum.inl r) = Sum.inl s) ∧
      (innerEdges D').card < (innerEdges D).card := by
  classical
  obtain ⟨p, q, rfl, hq⟩ := exists_inl_of_linkedOff hx
  let e : (L ⊕ C × Bool) ⊕ Bool ≃ L ⊕ Option C × Bool :=
    (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl L)
      (((Equiv.sumCongr (Equiv.refl (C × Bool)) (Equiv.punitProd.{0} Bool).symm).trans
        (Equiv.sumProdDistrib C PUnit.{1} Bool).symm).trans
        (Equiv.prodCongr (Equiv.optionEquivSumPUnit.{0} C).symm (Equiv.refl Bool))))
  let D' := (cutAt D (Sum.inl p)).relabelLegs e
  have hinl : ∀ r : V × Fin 3, D'.pair (Sum.inl r) =
      legEquiv V e ((cutAt D (Sum.inl p)).pair (keep Bool (Sum.inl r))) := fun r =>
    relabelLegs_pair_inl e _ r
  have hinr : ∀ m, D'.pair (Sum.inr (e m)) =
      legEquiv V e ((cutAt D (Sum.inl p)).pair (Sum.inr m)) :=
    fun m => relabelLegs_pair_inr e _ m
  refine ⟨D', (connected_cutAt hc hx).relabelLegs e, fun y => ?_, fun r s h1 h2 hs => ?_, ?_⟩
  · -- the half-edge in the graph with more legs
    have hk : D'.pair (keep (Option C × Bool) y) =
        legEquiv V e ((cutAt D (Sum.inl p)).pair (keep Bool (keep (C × Bool) y))) := by
      rcases y with r | l
      · exact hinl r
      · exact hinr (Sum.inl (Sum.inl l))
    have hout : ∀ z : HalfEdge V L,
        keep (Option C × Bool) z = legEquiv V e (keep Bool (keep (C × Bool) z)) := by
      rintro (r | l) <;> rfl
    rw [hk, cutAt_pair_keep, hout]
    have hy := hG y
    by_cases h1 : keep (C × Bool) y = Sum.inl p
    · rw [if_pos h1, show legEquiv V e (Sum.inr (Sum.inr false)) =
        Sum.inr (Sum.inr (none, false)) from rfl]
      change _ = D'.pair (Sum.inr (e (Sum.inr true)))
      rw [hinr, show (cutAt D (Sum.inl p)).pair (Sum.inr (Sum.inr true)) =
        keep Bool (D.pair (Sum.inl p)) from rfl, hy, h1, hq]
      rfl
    by_cases h2 : keep (C × Bool) y = D.pair (Sum.inl p)
    · rw [if_neg h1, if_pos h2, show legEquiv V e (Sum.inr (Sum.inr true)) =
        Sum.inr (Sum.inr (none, true)) from rfl]
      change _ = D'.pair (Sum.inr (e (Sum.inr false)))
      rw [hinr, show (cutAt D (Sum.inl p)).pair (Sum.inr (Sum.inr false)) =
        keep Bool (Sum.inl p) from rfl, hy, h2, D.pair_pair]
      rfl
    rw [if_neg h1, if_neg h2, hy]
    rcases hz : D.pair (keep (C × Bool) y) with r | l | ⟨c, b⟩
    · rfl
    · rfl
    · change _ = D'.pair (Sum.inr (e (Sum.inl (Sum.inr (c, !b)))))
      rw [hinr, show (Sum.inr (Sum.inl (Sum.inr (c, !b))) : HalfEdge V ((L ⊕ C × Bool) ⊕ Bool)) =
        keep Bool (Sum.inr (Sum.inr (c, !b))) from rfl, cutAt_pair_keep,
        if_neg Sum.inr_ne_inl, if_neg (hq ▸ Sum.inr_ne_inl)]
      rfl
  · rw [hinl, cutAt_pair_keep,
      if_neg (show (Sum.inl r : HalfEdge V (L ⊕ C × Bool)) ≠ Sum.inl p from h1), if_neg h2, hs]
    rfl
  · refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun r hr => ?_).mpr ⟨p, ?_, ?_⟩)
    · rw [mem_innerEdges] at hr ⊢
      obtain ⟨s, hs⟩ := hr
      rw [hinl, cutAt_pair_keep] at hs
      split_ifs at hs with h1 h2
      · simp [legEquiv] at hs
      · simp [legEquiv] at hs
      · rcases hr' : D.pair (Sum.inl r) with t | t
        · exact ⟨t, rfl⟩
        · rw [hr'] at hs
          simp [legEquiv] at hs
    · exact mem_innerEdges.mpr ⟨q, hq⟩
    · rw [mem_innerEdges]
      rintro ⟨s, hs⟩
      rw [hinl, cutAt_pair_keep, if_pos rfl] at hs
      simp [legEquiv] at hs

/-- One more cut. -/
theorem exists_cut_step [Fintype V] {C : Type} {G : Diagram V L} {D : Diagram V (L ⊕ C × Bool)}
    (hc : D.Connected) (hG : IsCut G D) (hD : D.HasCycle) :
    ∃ D' : Diagram V (L ⊕ Option C × Bool), D'.Connected ∧ IsCut G D' ∧
      (innerEdges D').card < (innerEdges D).card := by
  obtain ⟨x, hx⟩ := exists_linkedOff_of_hasCycle hD
  obtain ⟨D', h1, h2, -, h3⟩ := exists_cut_at hc hG hx
  exact ⟨D', h1, h2, h3⟩

/-- **Every connected graph can be cut to a tree.** -/
theorem exists_isCut_tree [Fintype V] (G : Diagram V L) (hc : G.Connected) :
    ∃ (C : Type) (D : Diagram V (L ⊕ C × Bool)), D.Connected ∧ ¬ D.HasCycle ∧ IsCut G D := by
  have key : ∀ (N : ℕ) (C : Type) (D : Diagram V (L ⊕ C × Bool)), (innerEdges D).card ≤ N →
      D.Connected → IsCut G D →
      ∃ (C : Type) (D : Diagram V (L ⊕ C × Bool)), D.Connected ∧ ¬ D.HasCycle ∧ IsCut G D := by
    intro N
    induction N with
    | zero =>
      intro C D hN hc hG
      refine ⟨C, D, hc, fun h => ?_, hG⟩
      obtain ⟨D', -, -, hlt⟩ := exists_cut_step hc hG h
      omega
    | succ N ih =>
      intro C D hN hc hG
      by_cases h : D.HasCycle
      · obtain ⟨D', hc', hG', hlt⟩ := exists_cut_step hc hG h
        exact ih _ D' (by omega) hc' hG'
      · exact ⟨C, D, hc, h, hG⟩
  obtain ⟨D, hcD, hGD⟩ := exists_isCut_self G hc
  exact key _ _ D le_rfl hcD hGD

end FiniteTypeFoundations.CutTree
