/-
Fundamental shadow links from graphs whose edges carry permutations of three strands.
-/
import Canon.Topology.Knot.FundamentalShadowLink.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The graph of a fundamental shadow link

A fundamental shadow link is drawn from a connected 4-valent graph with a 3-braid on each edge and
a circle around each braid off a maximal subtree.

## Main results

* `existsUnique_gluing`: a connected 4-valent graph with a bijection of the three strands along
  each edge is a fundamental shadow link in exactly one way.
* `card_gluing`: so a graph with `g` vertices carries `6 ^ (2 * g)` of them.
* `exists_tree`, `ncard_compl_tree`: the graph has a maximal subtree, and `g + 1` edges lie off
  it, as many as the manifold has summands `S² × S¹`.
-/

namespace Checks.ShadowLinkGraph

open Finset

variable {g : ℕ}

section Pairing

variable {p : Fin g × Fin 4 → Fin g × Fin 4}

/-- Of the two ends `e` and `p e` of an edge, exactly one comes before its partner in the
lexicographic order. -/
theorem partner_lt_iff (hp : ∀ e, p (p e) = e) (hne : ∀ e, p e ≠ e) (e) :
    toLex (p e) < toLex (p (p e)) ↔ ¬toLex e < toLex (p e) := by
  rw [hp, not_lt]
  exact ⟨le_of_lt, fun h => h.lt_of_ne fun h => hne e (toLex.injective h)⟩

/-- A graph with `g` vertices of valence four has `2 * g` edges. -/
theorem card_edge (hp : ∀ e, p (p e) = e) (hne : ∀ e, p e ≠ e) :
    Nat.card {e // toLex e < toLex (p e)} = 2 * g := by
  have h : Nat.card {e // ¬toLex e < toLex (p e)} = Nat.card {e // toLex e < toLex (p e)} :=
    Nat.card_congr <| (Function.Involutive.toPerm p hp).subtypeEquiv fun e =>
      (partner_lt_iff hp hne e).symm
  have := Nat.card_congr (Equiv.sumCompl fun e : Fin g × Fin 4 => toLex e < toLex (p e))
  rw [Nat.card_sum, h, Nat.card_prod, Nat.card_fin, Nat.card_fin] at this
  omega

/-- **A permutation of three strands on each edge**: for a connected 4-valent graph, given by the
pairing `p` of its ends, and a bijection of the three strands at one end of each edge with those at
the other, there is exactly one fundamental shadow link. -/
theorem existsUnique_gluing (hp : ∀ e, p (p e) = e) (hne : ∀ e, p e ≠ e)
    (hc : ∀ v w, Relation.ReflTransGen (fun x y => ∃ i, (p (x, i)).1 = y) v w) (hg : 0 < g)
    (σ : ∀ e : {e // toLex e < toLex (p e)}, {k // k ≠ e.1.2} ≃ {k // k ≠ (p e).2}) :
    ∃! D : FundamentalShadowLink g,
      D.partner = p ∧ ∀ e (k : {k // k ≠ e.1.2}), D.gluing e.1 k = σ e k := by
  classical
  let G (e : Fin g × Fin 4) : Equiv.Perm (Fin 4) :=
    if h : toLex e < toLex (p e) then (σ ⟨e, h⟩).extendSubtype else 1
  have hG (e) (h : toLex e < toLex (p e)) : G e = (σ ⟨e, h⟩).extendSubtype := dif_pos h
  have hG' (e) (h : toLex e < toLex (p e)) : G e e.2 = (p e).2 := by
    rw [hG e h]
    exact not_not.1 ((σ ⟨e, h⟩).extendSubtype_not_mem e.2 (not_not.2 rfl))
  have hlt := partner_lt_iff hp hne
  refine ⟨⟨p, fun e => if toLex e < toLex (p e) then G e else (G (p e))⁻¹, hp, hne, fun e => ?_,
    fun e => ?_, hc, hg⟩, ⟨rfl, fun e k => ?_⟩, ?_⟩
  · by_cases h : toLex e < toLex (p e)
    · rw [if_pos h, hG' e h]
    · rw [if_neg h, Equiv.Perm.inv_eq_iff_eq, hG' _ ((hlt e).2 h), hp]
  · by_cases h : toLex e < toLex (p e)
    · rw [if_pos h, if_neg (fun h' => (hlt e).1 h' h), hp]
    · rw [if_neg h, if_pos ((hlt e).2 h), inv_inv]
  · dsimp only
    rw [if_pos e.2, hG e.1 e.2]
    exact (σ e).extendSubtype_apply_of_mem _ k.2
  · rintro ⟨p', γ, hp', hne', ha, hi, hc', hg'⟩ ⟨rfl, hσ⟩
    have key (e) (h : toLex e < toLex (p' e)) : γ e = G e := by
      refine Equiv.ext fun k => ?_
      by_cases hk : k = e.2
      · rw [hk, hG' e h, ha]
      · rw [hG e h, Equiv.extendSubtype_apply_of_mem _ k hk]
        exact hσ ⟨e, h⟩ ⟨k, hk⟩
    congr
    funext e
    by_cases h : toLex e < toLex (p' e)
    · rw [if_pos h, key e h]
    · rw [if_neg h, ← key _ ((hlt e).2 h), hi, inv_inv]

/-- A connected 4-valent graph with `g` vertices carries `6 ^ (2 * g)` fundamental shadow links. -/
theorem card_gluing (hp : ∀ e, p (p e) = e) (hne : ∀ e, p e ≠ e)
    (hc : ∀ v w, Relation.ReflTransGen (fun x y => ∃ i, (p (x, i)).1 = y) v w) (hg : 0 < g) :
    Nat.card {D : FundamentalShadowLink g // D.partner = p} = 6 ^ (2 * g) := by
  let F (D : {D : FundamentalShadowLink g // D.partner = p})
      (e : {e // toLex e < toLex (p e)}) : {k // k ≠ e.1.2} ≃ {k // k ≠ (p e).2} :=
    (D.1.gluing e).subtypeEquiv fun k => by
      rw [← congrFun D.2 e.1, ← D.1.gluing_apply, (D.1.gluing e).injective.ne_iff]
  have hF : Function.Bijective F := by
    refine ⟨fun D D' h => ?_, fun σ => ?_⟩
    · exact Subtype.ext ((existsUnique_gluing hp hne hc hg (F D)).unique ⟨D.2, fun e k => rfl⟩
        ⟨D'.2, fun e k => by rw [h]; rfl⟩)
    · obtain ⟨D, ⟨hD, hσ⟩, -⟩ := existsUnique_gluing hp hne hc hg σ
      exact ⟨⟨D, hD⟩, funext fun e => Equiv.ext fun k => Subtype.ext (hσ e k)⟩
  have h6 (a b : Fin 4) : Nat.card ({k // k ≠ a} ≃ {k // k ≠ b}) = 6 := by
    have ha (a : Fin 4) : Fintype.card {k // k ≠ a} = 3 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
    rw [Nat.card_eq_fintype_card,
      Fintype.card_equiv (Fintype.equivOfCardEq ((ha a).trans (ha b).symm)), ha]
    rfl
  rw [Nat.card_eq_of_bijective F hF, Nat.card_pi]
  simp_rw [h6]
  rw [prod_const, card_univ, ← Nat.card_eq_fintype_card, card_edge hp hne]

end Pairing

section Tree

variable (D : FundamentalShadowLink g)

/-- The vertices that an edge of the graph joins. -/
def ends (e : D.ShadowEdge) : Sym2 (Fin g) :=
  s(e.1.1, (D.partner e.1).1)

/-- Every end `(v, i)` belongs to an edge: some edge joins `v` to the vertex of the partner of
`(v, i)`. -/
theorem exists_ends (v : Fin g) (i : Fin 4) : ∃ e, ends D e = s(v, (D.partner (v, i)).1) := by
  by_cases h : toLex (v, i) < toLex (D.partner (v, i))
  · exact ⟨⟨_, h⟩, rfl⟩
  · refine ⟨⟨_, (partner_lt_iff D.partner_partner D.partner_ne _).2 h⟩, ?_⟩
    change s((D.partner (v, i)).1, (D.partner (D.partner (v, i))).1) = _
    rw [D.partner_partner, Sym2.eq_swap]

/-- **A maximal subtree**: some edges of the graph form a tree with all its vertices. -/
theorem exists_tree : ∃ T : Set D.ShadowEdge, Set.InjOn (ends D) T ∧
    (∀ e ∈ T, ¬(ends D e).IsDiag) ∧ (SimpleGraph.fromEdgeSet (ends D '' T)).IsTree := by
  have : Nonempty (Fin g) := ⟨⟨0, D.pos⟩⟩
  have hG : (SimpleGraph.fromEdgeSet (Set.range (ends D))).Connected := by
    refine ⟨fun v w => ?_⟩
    induction D.connected v w with
    | refl => exact .rfl
    | @tail x y _ h ih =>
      obtain ⟨i, rfl⟩ := h
      refine ih.trans ?_
      by_cases h : x = (D.partner (x, i)).1
      · rw [← h]
      · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).2 ⟨exists_ends D x i, h⟩)
  obtain ⟨T, hT, h⟩ := hG.exists_isTree_le
  have hs : Set.SurjOn (ends D) Set.univ T.edgeSet := fun e he => by
    have := SimpleGraph.edgeSet_mono hT he
    rw [SimpleGraph.edgeSet_fromEdgeSet] at this
    simpa using this.1
  obtain ⟨S, -, hS⟩ := hs.exists_bijOn_subset
  refine ⟨S, hS.injOn, fun e he => T.not_isDiag_of_mem_edgeSet (hS.mapsTo he), ?_⟩
  rwa [hS.image_eq, SimpleGraph.fromEdgeSet_edgeSet]

/-- **The circles of the surgery diagram**: `g + 1` edges lie off a maximal subtree. -/
theorem ncard_compl_tree {T : Set D.ShadowEdge} (hi : Set.InjOn (ends D) T)
    (hd : ∀ e ∈ T, ¬(ends D e).IsDiag)
    (hT : (SimpleGraph.fromEdgeSet (ends D '' T)).IsTree) : Tᶜ.ncard = g + 1 := by
  classical
  have h1 := hT.card_edgeFinset
  have h2 : (SimpleGraph.fromEdgeSet (ends D '' T)).edgeSet = ends D '' T := by
    rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
    rintro _ ⟨e, he, rfl⟩
    exact hd e he
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, h2, hi.ncard_image, Fintype.card_fin]
    at h1
  have h3 := Set.ncard_add_ncard_compl T
  have h4 : Nat.card D.ShadowEdge = 2 * g := card_edge D.partner_partner D.partner_ne
  omega

end Tree

end Checks.ShadowLinkGraph
