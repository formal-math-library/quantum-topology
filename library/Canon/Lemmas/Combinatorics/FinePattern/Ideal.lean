/-
Chosen ideal vertices in fine patterns.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Relax

/-!
# Ideal vertices inside a new surface

Deleting the edge between the inner vertices at two corners of one triangle turns the two small
triangles on it into one square, an ideal vertex with four faces. Such edges are off every
boundary and trace, as these only pass through old vertices and middles. After deleting any set of
them the squares are exactly the new ideal vertices, also after attaching.

## Main results

* `FinePattern.IsInnerEdge`, `FinePattern.common_neighbour_inner`.
* `FinePattern.deleteEdges_square`, `FinePattern.attach_deleteEdges_square`.
-/

universe u v w

namespace FinePattern

variable {V : Type u} {K : Set (Finset V)}

/-- An edge between the inner vertices at two corners of one triangle. -/
def IsInnerEdge (e : Sym2 (FineVertex K)) : Prop :=
  ∃ (p q : FineVertex K) (t : Finset V) (a c : V),
    e = s(p, q) ∧ p.1 = .inner t a ∧ q.1 = .inner t c ∧ a ≠ c

/-- The common neighbours of two inner vertices of one triangle: the third one and the middle
of the edge between their corners. -/
theorem common_neighbour_inner {p q z : FineVertex K} {t : Finset V} {a c : V}
    (hp : p.1 = .inner t a) (hq : q.1 = .inner t c) (hac : a ≠ c)
    (hzp : (fineGraph K).Adj p z) (hzq : (fineGraph K).Adj q z) :
    (∃ d, z.1 = .inner t d ∧ d ≠ a ∧ d ≠ c) ∨ ∃ e, z.1 = .mid e ∧ a ∈ e ∧ c ∈ e := by
  obtain ⟨z, hz⟩ := z
  simp only [fineGraph_adj, hp, hq] at hzp hzq
  cases z <;> simp only [Node.Adjacent] at hzp hzq
  · exact absurd (hzp.symm.trans hzq) hac
  · exact .inr ⟨_, rfl, hzp.2, hzq.2⟩
  · obtain ⟨rfl, ha⟩ := hzp
    exact .inl ⟨_, rfl, Ne.symm ha, Ne.symm hzq.2⟩

/-- The squares left by deleting inner edges have an opposite pair on a deleted edge. -/
theorem deleteEdges_square {E : Set (Sym2 (FineVertex K))} {a b c d : FineVertex K}
    (h₁ : ((fineGraph K).deleteEdges E).Adj a b) (h₂ : ((fineGraph K).deleteEdges E).Adj b c)
    (h₃ : ((fineGraph K).deleteEdges E).Adj c d) (h₄ : ((fineGraph K).deleteEdges E).Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) (n₁ : ¬((fineGraph K).deleteEdges E).Adj a c)
    (n₂ : ¬((fineGraph K).deleteEdges E).Adj b d) :
    s(a, c) ∈ E ∨ s(b, d) ∈ E := by
  simp only [SimpleGraph.deleteEdges_adj, not_and, not_not] at h₁ h₂ h₃ h₄ n₁ n₂
  exact (fineGraph_squareFree h₁.1 h₂.1 h₃.1 h₄.1 hac hbd).imp n₁ n₂

variable {T : Type v} {X : Type w} {G R : SimpleGraph T} {b : X → FineVertex K}
  {σ : Equiv.Perm X} {l : X → T}

/-- After attaching, a square is old, crosses a cusp, or is a chosen ideal vertex: two opposite
faces on a deleted edge, the other two their common neighbours, both new. -/
theorem attach_deleteEdges_square (hH : IsConvexBoundary (fineGraph K) b σ)
    (hb : ∀ x t a, (b x).1 ≠ .inner t a) (hGR : G ≤ R) (hl : IsLabelling R σ l)
    {E : Set (Sym2 (FineVertex K))} (hE : ∀ e ∈ E, IsInnerEdge e)
    {a c d e : T ⊕ FineVertex K}
    (h₁ : (attach G ((fineGraph K).deleteEdges E) b σ l).Adj a c)
    (h₂ : (attach G ((fineGraph K).deleteEdges E) b σ l).Adj c d)
    (h₃ : (attach G ((fineGraph K).deleteEdges E) b σ l).Adj d e)
    (h₄ : (attach G ((fineGraph K).deleteEdges E) b σ l).Adj e a) (had : a ≠ d) (hce : c ≠ e)
    (n₁ : ¬(attach G ((fineGraph K).deleteEdges E) b σ l).Adj a d)
    (n₂ : ¬(attach G ((fineGraph K).deleteEdges E) b σ l).Adj c e) :
    (∃ s t r q : T, a = .inl s ∧ c = .inl t ∧ d = .inl r ∧ e = .inl q) ∨
      (∃ s t : T, R.Adj s t ∧ ¬G.Adj s t ∧
        ((a = .inl s ∧ d = .inl t) ∨ (c = .inl s ∧ e = .inl t))) ∨
      ∃ p q r r' : FineVertex K, s(p, q) ∈ E ∧
        ((a = .inr p ∧ d = .inr q ∧ c = .inr r ∧ e = .inr r') ∨
          (c = .inr p ∧ e = .inr q ∧ a = .inr r ∧ d = .inr r')) := by
  have hle : attach G ((fineGraph K).deleteEdges E) b σ l ≤ attach G (fineGraph K) b σ l :=
    attach_mono le_rfl (SimpleGraph.deleteEdges_le _)
  have key : ∀ {p q : FineVertex K}, s(p, q) ∈ E → ∀ t : T, ¬Touches b σ l p t := by
    intro p q hpq t ht
    obtain ⟨x, rfl⟩ := ht.mem_range
    obtain ⟨p', q', t', a', c', he, hp, hq, -⟩ := hE _ hpq
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hb x _ _ hp
    · exact hb x _ _ hq
  rcases SimpleGraph.square_or_diagonal hle h₁ h₂ h₃ h₄ with h | h | h
  · rcases attach_square_relaxed hH fineGraph_squareFree hGR hl h.1 h.2.1 h.2.2.1 h.2.2.2.1 had
      hce h.2.2.2.2.1 h.2.2.2.2.2 with h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
  · right; right
    rcases a with s | p <;> rcases d with t | q
    · exact absurd h n₁
    · exact absurd h n₁
    · exact absurd h n₁
    · have hpq : s(p, q) ∈ E := by
        by_contra hn
        exact n₁ (SimpleGraph.deleteEdges_adj.2 ⟨h, hn⟩)
      rcases c with s | r
      · exact absurd h₁ (key hpq s)
      rcases e with s | r'
      · exact absurd h₄ (key hpq s)
      exact ⟨p, q, r, r', hpq, .inl ⟨rfl, rfl, rfl, rfl⟩⟩
  · right; right
    rcases c with s | p <;> rcases e with t | q
    · exact absurd h n₂
    · exact absurd h n₂
    · exact absurd h n₂
    · have hpq : s(p, q) ∈ E := by
        by_contra hn
        exact n₂ (SimpleGraph.deleteEdges_adj.2 ⟨h, hn⟩)
      rcases a with s | r
      · exact absurd h₁ (key hpq s)
      rcases d with s | r'
      · exact absurd h₂ (key hpq s)
      exact ⟨p, q, r, r', hpq, .inr ⟨rfl, rfl, rfl, rfl⟩⟩

end FinePattern
