/-
Cutting a connected graph to a tree without cutting a given edge.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.CutTrees

/-!
# Cutting a connected graph to a tree without cutting a given edge

An edge between two different vertices can be kept: if it is no bridge, the first edge of a
shortest chain round it is no bridge either. So every IHX relation of a connected graph is the
cut of one of trees.

## Main results

* `CutTree.exists_linkedOff_ne`: another edge that is no bridge.
* `CutTree.exists_isCut_tree_keep`: a cut to a tree that keeps a given edge.
-/

noncomputable section

namespace FiniteTypeFoundations.CutTree

open Jacobi Jacobi.Diagram

variable {V L M : Type}

/-- The vertices `a`, `b` are joined by a chain of `n` edges other than that of `e`. -/
inductive LinkedBy (D : Diagram V L) (e : HalfEdge V L) : ℕ → V ⊕ L → V ⊕ L → Prop
  | zero (a : V ⊕ L) : LinkedBy D e 0 a a
  | succ {n : ℕ} {a c b : V ⊕ L} : AdjOff D e a c → LinkedBy D e n c b →
      LinkedBy D e (n + 1) a b

/-- A chain has a length. -/
theorem exists_linkedBy {D : Diagram V L} {e : HalfEdge V L} {a b : V ⊕ L}
    (h : LinkedOff D e a b) : ∃ n, LinkedBy D e n a b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .zero _⟩
  | head hac _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .succ hac hn⟩

/-- A chain is empty or has a first edge. -/
theorem LinkedBy.eq_or_head {D : Diagram V L} {e : HalfEdge V L} {n : ℕ} {a b : V ⊕ L}
    (h : LinkedBy D e n a b) :
    a = b ∨ ∃ m c, n = m + 1 ∧ AdjOff D e a c ∧ LinkedBy D e m c b := by
  cases h with
  | zero => exact Or.inl rfl
  | succ hac hcb => exact Or.inr ⟨_, _, rfl, hac, hcb⟩

/-- A chain avoids the edge of `z` or has a shorter end from one of its vertices. -/
theorem LinkedBy.avoid {D : Diagram V L} {e : HalfEdge V L} (z : HalfEdge V L) {n : ℕ}
    {a b : V ⊕ L} (h : LinkedBy D e n a b) :
    LinkedOff D z a b ∨
      ∃ m < n, LinkedBy D e m (vertexOf z) b ∨ LinkedBy D e m (vertexOf (D.pair z)) b := by
  induction h with
  | zero => exact Or.inl Relation.ReflTransGen.refl
  | @succ n a c b hac hcb ih =>
    rcases ih with ih | ⟨m, hm, ih⟩
    · obtain ⟨x, hx1, hx2, rfl, rfl⟩ := hac
      by_cases h1 : x = z
      · subst h1
        exact Or.inr ⟨n, n.lt_succ_self, Or.inr hcb⟩
      by_cases h2 : x = D.pair z
      · subst h2
        rw [D.pair_pair] at hcb
        exact Or.inr ⟨n, n.lt_succ_self, Or.inl hcb⟩
      exact Or.inl (Relation.ReflTransGen.head ⟨x, h1, h2, rfl, rfl⟩ ih)
    · exact Or.inr ⟨m, by omega, ih⟩

/-- **An edge between two different vertices that is no bridge leaves another one.** -/
theorem exists_linkedOff_ne {D : Diagram V L} {e : HalfEdge V L}
    (he : vertexOf e ≠ vertexOf (D.pair e))
    (h : LinkedOff D e (vertexOf (D.pair e)) (vertexOf e)) :
    ∃ x, x ≠ e ∧ x ≠ D.pair e ∧ LinkedOff D x (vertexOf (D.pair x)) (vertexOf x) := by
  classical
  have hex := exists_linkedBy h
  obtain ⟨hn, hmin⟩ : LinkedBy D e (Nat.find hex) (vertexOf (D.pair e)) (vertexOf e) ∧
      ∀ m, LinkedBy D e m (vertexOf (D.pair e)) (vertexOf e) → Nat.find hex ≤ m :=
    ⟨Nat.find_spec hex, fun m hm => Nat.find_le hm⟩
  generalize Nat.find hex = N at hn hmin
  rcases hn.eq_or_head with h0 | ⟨n, c, rfl, hac, hcb⟩
  · exact absurd h0.symm he
  · obtain ⟨x, hx1, hx2, hxa, rfl⟩ := hac
    refine ⟨x, hx1, hx2, ?_⟩
    -- back to the start round `e`, without the edge of `x`
    have hback : LinkedOff D x (vertexOf e) (vertexOf (D.pair e)) :=
      Relation.ReflTransGen.single ⟨e, fun h' => hx1 h'.symm,
        fun h' => hx2 (by rw [h', D.pair_pair]), rfl, rfl⟩
    rcases hcb.avoid x with hrest | ⟨m, hm, hrest⟩
    · exact hxa ▸ (hrest.trans hback : LinkedOff D x (vertexOf (D.pair x)) (vertexOf (D.pair e)))
    rcases hrest with hrest | hrest
    · have := hmin m (hxa ▸ hrest)
      omega
    · have := hmin (m + 1) (.succ ⟨x, hx1, hx2, hxa, rfl⟩ hrest)
      omega

/-- One more cut, away from a given edge between trivalent vertices. -/
theorem exists_cut_step_keep [Fintype V] {C : Type} {G : Diagram V L}
    {D : Diagram V (L ⊕ C × Bool)} {p q : V × Fin 3} (hpq : p.1 ≠ q.1)
    (he : D.pair (Sum.inl p) = Sum.inl q) (hc : D.Connected) (hG : IsCut G D) (hD : D.HasCycle) :
    ∃ D' : Diagram V (L ⊕ Option C × Bool), D'.Connected ∧ IsCut G D' ∧
      D'.pair (Sum.inl p) = Sum.inl q ∧ (innerEdges D').card < (innerEdges D).card := by
  obtain ⟨x, hx⟩ := exists_linkedOff_of_hasCycle hD
  obtain ⟨y, hy1, hy2, hy⟩ : ∃ y, y ≠ Sum.inl p ∧ y ≠ D.pair (Sum.inl p) ∧
      LinkedOff D y (vertexOf (D.pair y)) (vertexOf y) := by
    by_cases h : x = Sum.inl p ∨ x = D.pair (Sum.inl p)
    · refine exists_linkedOff_ne (e := Sum.inl p) (by rw [he]; simpa [vertexOf] using hpq) ?_
      rcases h with rfl | rfl
      · exact hx
      · rw [D.pair_pair] at hx
        exact linkedOff_pair hx.symm
    · exact ⟨x, fun h' => h (Or.inl h'), fun h' => h (Or.inr h'), hx⟩
  obtain ⟨D', h1, h2, h3, h4⟩ := exists_cut_at hc hG hy
  exact ⟨D', h1, h2, h3 p q hy1.symm (fun h' => hy2 (by rw [h', D.pair_pair])) he, h4⟩

/-- **Cutting to a tree that keeps an edge between two different vertices.** -/
theorem exists_isCut_tree_keep [Fintype V] (G : Diagram V L) (hc : G.Connected)
    {p q : V × Fin 3} (hpq : p.1 ≠ q.1) (he : G.pair (Sum.inl p) = Sum.inl q) :
    ∃ (C : Type) (D : Diagram V (L ⊕ C × Bool)), D.Connected ∧ ¬ D.HasCycle ∧ IsCut G D ∧
      D.pair (Sum.inl p) = Sum.inl q := by
  have key : ∀ (N : ℕ) (C : Type) (D : Diagram V (L ⊕ C × Bool)), (innerEdges D).card ≤ N →
      D.Connected → IsCut G D → D.pair (Sum.inl p) = Sum.inl q →
      ∃ (C : Type) (D : Diagram V (L ⊕ C × Bool)), D.Connected ∧ ¬ D.HasCycle ∧ IsCut G D ∧
        D.pair (Sum.inl p) = Sum.inl q := by
    intro N
    induction N with
    | zero =>
      intro C D hN hc hG hk
      refine ⟨C, D, hc, fun h => ?_, hG, hk⟩
      obtain ⟨D', -, -, -, hlt⟩ := exists_cut_step_keep hpq hk hc hG h
      omega
    | succ N ih =>
      intro C D hN hc hG hk
      by_cases h : D.HasCycle
      · obtain ⟨D', hc', hG', hk', hlt⟩ := exists_cut_step_keep hpq hk hc hG h
        exact ih _ D' (by omega) hc' hG' hk'
      · exact ⟨C, D, hc, h, hG, hk⟩
  obtain ⟨D, hcD, hGD⟩ := exists_isCut_self G hc
  refine key _ _ D le_rfl hcD hGD ?_
  have h := hGD (Sum.inl p)
  rw [he] at h
  simp only [Sum.map_inl, id_eq] at h
  rcases hp : D.pair (Sum.inl p) with r | l | ⟨x, b⟩
  · rw [hp] at h; exact h.symm
  · rw [hp] at h; exact h.symm
  · exact x.elim

end FiniteTypeFoundations.CutTree
