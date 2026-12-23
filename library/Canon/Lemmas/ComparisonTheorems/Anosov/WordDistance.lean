/-
Word lengths and distances in Cayley graphs.
-/
import Canon.FockGoncharov.HigherTeichmuller.Anosov
import Canon.Lemmas.GroupTheory.CayleyGraph

/-!
# Word lengths and distances in Cayley graphs

For a generating set the word length of `a⁻¹ b` is the distance of `a` and `b` in the Cayley graph.
-/

open SimpleGraph FockGoncharov

namespace ComparisonTheorems.Anosov

variable {G : Type*} [Group G] {S : Set G}

/-- A walk in the Cayley graph spells a word in the generators and their inverses. -/
theorem exists_word_of_walk {a b : G} (p : (mulCayley S).Walk a b) :
    ∃ l : List G, l.length = p.length ∧ (∀ x ∈ l, x ∈ S ∨ x⁻¹ ∈ S) ∧ l.prod = a⁻¹ * b := by
  induction p with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | @cons u v w h p ih =>
    obtain ⟨l, hl, hlS, hlp⟩ := ih
    refine ⟨(u⁻¹ * v) :: l, by simp [hl], ?_, by simp [hlp, mul_assoc]⟩
    rintro x (_ | ⟨_, hx⟩)
    · rcases ((mulCayley_adj S u v).1 h).2 with h' | h'
      · exact Or.inl h'
      · exact Or.inr (by simpa using h')
    · exact hlS x hx

/-- The distance from an element to its product with a word is at most the length of the word. -/
theorem dist_mul_prod_le (hS : Subgroup.closure S = ⊤) (l : List G)
    (hl : ∀ x ∈ l, x ∈ S ∨ x⁻¹ ∈ S) (a : G) : (mulCayley S).dist a (a * l.prod) ≤ l.length := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    have h1 := ih (fun y hy => hl y (List.mem_cons_of_mem x hy)) (a * x)
    have h2 : (mulCayley S).dist a (a * x) ≤ 1 := by
      by_cases h : a = a * x
      · rw [← h, SimpleGraph.dist_self]
        exact Nat.zero_le 1
      · refine (dist_eq_one_iff_adj.2 ((mulCayley_adj S _ _).2 ⟨h, ?_⟩)).le
        refine (hl x List.mem_cons_self).imp (fun h => ?_) fun h => ?_
        · simpa using h
        · simpa using h
    have h3 := (connected_mulCayley hS).dist_triangle (u := a) (v := a * x) (w := a * x * l.prod)
    rw [List.prod_cons, List.length_cons, ← mul_assoc]
    omega

/-- The word length of the quotient of two elements is their distance in the Cayley graph. -/
theorem wordLength_inv_mul (hS : Subgroup.closure S = ⊤) (a b : G) :
    wordLength S (a⁻¹ * b) = (mulCayley S).dist a b := by
  obtain ⟨p, hp⟩ := (connected_mulCayley hS).exists_walk_length_eq_dist a b
  have hp' := exists_word_of_walk p
  refine le_antisymm (hp ▸ Nat.sInf_le hp') ?_
  obtain ⟨l, hl, hlS, hlp⟩ := Nat.sInf_mem (s := {k | ∃ l : List G, l.length = k ∧
    (∀ x ∈ l, x ∈ S ∨ x⁻¹ ∈ S) ∧ l.prod = a⁻¹ * b}) ⟨_, hp'⟩
  have h := dist_mul_prod_le hS l hlS a
  rw [hlp, mul_inv_cancel_left] at h
  exact h.trans hl.le

end ComparisonTheorems.Anosov
