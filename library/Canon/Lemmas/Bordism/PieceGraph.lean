/-
Counting in the graph of a gluing in which all pieces of one side but one are leaves.
-/
import Canon.Lemmas.Bordism.GenusZero

/-!
# The graph of a gluing with one piece that is not a leaf

The pieces of a gluing of two bordisms are the vertices of a bipartite graph whose edges are the
circles of the middle manifold.  This file treats, with abstract finite sets, the graphs that
occur when an elementary bordism is glued to a bordism: every vertex of the first side other
than one distinguished vertex `u₀` is a leaf (it is the source of exactly one edge), and `u₀` is
the source of no edge, of one edge or of two edges.  In each case the classes of the graph are
described, and the genus of a class is computed from the genus formula of a gluing.

Throughout, `s e` and `t e` are the two ends of the edge `e`, `κ` sends a vertex to its class,
`g₂` is the genus of the vertices of the second side (those of the first side have genus zero)
and `gX` is the genus of the classes.

The proofs rest on two tools.  A function on the vertices that takes the same value at the two
ends of every edge is constant on the classes (`BordismB.exists_const_on_class` builds such a
function from a function on the vertices of the second side).  The genus formula of a class,
with the leaves and their edges cancelled, relates the genus of the class to the vertices of the
second side in it and to the edges at `u₀` (`BordismB.genus_add_card_eq`).
-/

open Function

namespace BordismB

variable {V₁ V₂ Ed P : Type*} [Fintype V₁] [Fintype V₂] [Fintype Ed] [DecidableEq P]

omit [Fintype V₁] [Fintype V₂] [Fintype Ed] [DecidableEq P] in
/-- A function on the vertices of a bipartite graph that takes the same value at the two ends of
every edge is constant on the classes of a class map whose classes are connected. -/
theorem eq_of_class_eq {X : Type*} (s : Ed → V₁) (t : Ed → V₂) (κ : V₁ ⊕ V₂ → P)
    (hrel : ∀ a b, κ a = κ b → Relation.EqvGen
      (fun a b => ∃ e, a = Sum.inl (s e) ∧ b = Sum.inr (t e)) a b)
    (φ : V₁ ⊕ V₂ → X) (hφ : ∀ e, φ (Sum.inl (s e)) = φ (Sum.inr (t e))) {a b : V₁ ⊕ V₂}
    (h : κ a = κ b) : φ a = φ b := by
  have key := hrel a b h
  clear h
  induction key with
  | rel x y hxy =>
    obtain ⟨e, rfl, rfl⟩ := hxy
    exact hφ e
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit [Fintype V₁] [Fintype V₂] [Fintype Ed] [DecidableEq P] in
/-- A function `ρ` on the vertices of the second side that takes one value `x₀` at the targets
of all edges at `u₀` extends to a function on all vertices, with the value `x₀` at `u₀` and the
value of `ρ` at the target of its edge at every leaf, which is constant on the classes. -/
theorem exists_const_on_class {X : Type*} (s : Ed → V₁) (t : Ed → V₂) (κ : V₁ ⊕ V₂ → P)
    (hrel : ∀ a b, κ a = κ b → Relation.EqvGen
      (fun a b => ∃ e, a = Sum.inl (s e) ∧ b = Sum.inr (t e)) a b)
    (u₀ : V₁) (hleaf : ∀ u, u ≠ u₀ → ∃! e, s e = u) (ρ : V₂ → X) (x₀ : X)
    (h₀ : ∀ e, s e = u₀ → ρ (t e) = x₀) :
    ∃ φ : V₁ ⊕ V₂ → X, (∀ v, φ (Sum.inr v) = ρ v) ∧ φ (Sum.inl u₀) = x₀ ∧
      ∀ a b, κ a = κ b → φ a = φ b := by
  classical
  let φ : V₁ ⊕ V₂ → X := Sum.elim
    (fun u => if h : u = u₀ then x₀ else ρ (t (Classical.choose (hleaf u h).exists))) ρ
  have hφ : ∀ e, φ (Sum.inl (s e)) = φ (Sum.inr (t e)) := by
    intro e
    show (if h : s e = u₀ then x₀ else ρ (t (Classical.choose (hleaf (s e) h).exists))) = ρ (t e)
    by_cases h : s e = u₀
    · rw [dif_pos h, h₀ e h]
    · rw [dif_neg h]
      have h1 := Classical.choose_spec (hleaf (s e) h).exists
      rw [(hleaf (s e) h).unique h1 rfl]
  refine ⟨φ, fun v => rfl, ?_, fun a b h => eq_of_class_eq s t κ hrel φ hφ h⟩
  show (if h : u₀ = u₀ then x₀ else _) = x₀
  rw [dif_pos rfl]

omit [Fintype V₁] [Fintype V₂] [Fintype Ed] [DecidableEq P] in
/-- Every class other than the class of `u₀` contains a vertex of the second side. -/
theorem exists_inr_of_ne (s : Ed → V₁) (t : Ed → V₂) (κ : V₁ ⊕ V₂ → P)
    (hedge : ∀ e, κ (Sum.inl (s e)) = κ (Sum.inr (t e))) (hsurj : Surjective κ)
    (u₀ : V₁) (hleaf : ∀ u, u ≠ u₀ → ∃! e, s e = u) {c : P} (hc : κ (Sum.inl u₀) ≠ c) :
    ∃ v, κ (Sum.inr v) = c := by
  obtain ⟨x, rfl⟩ := hsurj c
  rcases x with u | v
  · have hu : u ≠ u₀ := fun h => hc (by rw [h])
    obtain ⟨e, he, -⟩ := hleaf u hu
    exact ⟨t e, by rw [← hedge e, he]⟩
  · exact ⟨v, rfl⟩

/-- The genus formula of a class with the leaves and their edges cancelled: the genus of the
class `c`, plus one if `u₀` lies in `c`, plus the number of vertices of the second side in `c`,
is the sum of the genera of these vertices, plus the number of edges at `u₀` if `u₀` lies in
`c`, plus one. -/
theorem genus_add_card_eq [DecidableEq V₁] (s : Ed → V₁) (κ : V₁ ⊕ V₂ → P)
    (g₂ : V₂ → ℕ) (gX : P → ℕ)
    (hgen : ∀ c, gX c + Fintype.card {x // κ x = c} =
      ∑ x with κ x = c, Sum.elim (fun _ => 0) g₂ x + Fintype.card {e // κ (Sum.inl (s e)) = c} + 1)
    (u₀ : V₁) (hleaf : ∀ u, u ≠ u₀ → ∃! e, s e = u) (c : P) :
    gX c + (if κ (Sum.inl u₀) = c then 1 else 0) +
        (Finset.univ.filter fun v => κ (Sum.inr v) = c).card =
      ∑ v ∈ Finset.univ.filter (fun v => κ (Sum.inr v) = c), g₂ v +
        (if κ (Sum.inl u₀) = c then (Finset.univ.filter fun e => s e = u₀).card else 0) + 1 := by
  have h := hgen c
  -- the vertices of the class
  have hV : Fintype.card {x // κ x = c} =
      (Finset.univ.filter fun u => κ (Sum.inl u) = c).card +
        (Finset.univ.filter fun v => κ (Sum.inr v) = c).card := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sum_type, Finset.card_filter,
      Finset.card_filter]
  -- the genera of the vertices of the class
  have hS : ∑ x with κ x = c, Sum.elim (fun _ => 0) g₂ x =
      ∑ v ∈ Finset.univ.filter (fun v => κ (Sum.inr v) = c), g₂ v := by
    rw [Finset.sum_filter, Fintype.sum_sum_type, Finset.sum_filter]
    simp
  -- the vertices of the first side in the class
  have hV₁ : (Finset.univ.filter fun u => κ (Sum.inl u) = c).card =
      (Finset.univ.filter fun u => u ≠ u₀ ∧ κ (Sum.inl u) = c).card +
        (if κ (Sum.inl u₀) = c then 1 else 0) := by
    rw [← Finset.card_filter_add_card_filter_not (fun u => u = u₀)
      (s := Finset.univ.filter fun u => κ (Sum.inl u) = c), add_comm]
    congr 1
    · congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_comm
    · by_cases hc : κ (Sum.inl u₀) = c
      · rw [if_pos hc]
        have : ((Finset.univ.filter fun u => κ (Sum.inl u) = c).filter fun u => u = u₀) =
            {u₀} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hc, h⟩⟩
        rw [this, Finset.card_singleton]
      · rw [if_neg hc]
        have : ((Finset.univ.filter fun u => κ (Sum.inl u) = c).filter fun u => u = u₀) =
            ∅ := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          intro h1 h2
          exact hc (by rw [← h2]; exact h1)
        rw [this, Finset.card_empty]
  -- the edges of the class
  have hE : Fintype.card {e // κ (Sum.inl (s e)) = c} =
      (Finset.univ.filter fun u => u ≠ u₀ ∧ κ (Sum.inl u) = c).card +
        (if κ (Sum.inl u₀) = c then (Finset.univ.filter fun e => s e = u₀).card else 0) := by
    rw [Fintype.card_subtype, ← Finset.card_filter_add_card_filter_not
      (fun e => s e = u₀) (s := Finset.univ.filter fun e => κ (Sum.inl (s e)) = c), add_comm]
    congr 1
    · refine Finset.card_bij (fun e _ => s e) (fun e he => ?_) (fun e he e' he' hee' => ?_)
        fun u hu => ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        exact ⟨he.2, he.1⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he he'
        exact (hleaf (s e) he.2).unique rfl hee'.symm
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        obtain ⟨e, he, -⟩ := hleaf u hu.1
        refine ⟨e, ?_, he⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by rw [he]; exact hu.2, by rw [he]; exact hu.1⟩
    · by_cases hc : κ (Sum.inl u₀) = c
      · rw [if_pos hc]
        congr 1
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hc, h⟩⟩
      · rw [if_neg hc, Finset.card_eq_zero]
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro h1 h2
        exact hc (by rw [← h2]; exact h1)
  rw [hV, hS, hE, hV₁] at h
  omega

/-- The genus of a class that contains exactly one vertex `v` of the second side, in terms of
the number `n₀` of edges at `u₀`: it is the genus of `v` if `u₀` is not in the class, and the
genus of `v` plus `n₀ - 1` if it is. -/
theorem genus_of_unique_inr [DecidableEq V₁] (s : Ed → V₁) (κ : V₁ ⊕ V₂ → P)
    (g₂ : V₂ → ℕ) (gX : P → ℕ)
    (hgen : ∀ c, gX c + Fintype.card {x // κ x = c} =
      ∑ x with κ x = c, Sum.elim (fun _ => 0) g₂ x + Fintype.card {e // κ (Sum.inl (s e)) = c} + 1)
    (u₀ : V₁) (hleaf : ∀ u, u ≠ u₀ → ∃! e, s e = u) (c : P) (v : V₂)
    (hv : ∀ v', κ (Sum.inr v') = c ↔ v' = v) :
    gX c + (if κ (Sum.inl u₀) = c then 1 else 0) =
      g₂ v + (if κ (Sum.inl u₀) = c then (Finset.univ.filter fun e => s e = u₀).card else 0) := by
  classical
  have h := genus_add_card_eq s κ g₂ gX hgen u₀ hleaf c
  have hT : (Finset.univ.filter fun v' => κ (Sum.inr v') = c) = {v} := by
    ext v'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact hv v'
  rw [hT, Finset.card_singleton, Finset.sum_singleton] at h
  omega

/-- The graph of a gluing in which the distinguished vertex `u₀` of the first side is the source
of no edge: the class of `u₀` contains no vertex of the second side and has genus zero; every
other class contains exactly one vertex of the second side and has its genus. -/
theorem graph_of_no_edge (s : Ed → V₁) (t : Ed → V₂) (κ : V₁ ⊕ V₂ → P) (g₂ : V₂ → ℕ)
    (gX : P → ℕ) (hedge : ∀ e, κ (Sum.inl (s e)) = κ (Sum.inr (t e)))
    (hrel : ∀ a b, κ a = κ b → Relation.EqvGen
      (fun a b => ∃ e, a = Sum.inl (s e) ∧ b = Sum.inr (t e)) a b)
    (hsurj : Surjective κ)
    (hgen : ∀ c, gX c + Fintype.card {x // κ x = c} =
      ∑ x with κ x = c, Sum.elim (fun _ => 0) g₂ x + Fintype.card {e // κ (Sum.inl (s e)) = c} + 1)
    (u₀ : V₁) (hleaf : ∀ u, u ≠ u₀ → ∃! e, s e = u) (h₀ : ∀ e, s e ≠ u₀) (c : P) :
    (κ (Sum.inl u₀) = c ∧ (∀ v, κ (Sum.inr v) ≠ c) ∧ gX c = 0) ∨
      (κ (Sum.inl u₀) ≠ c ∧ ∃ v, (∀ v', κ (Sum.inr v') = c ↔ v' = v) ∧ gX c = g₂ v) := by
  classical
  obtain ⟨φ, hφr, hφ₀, hφ⟩ := exists_const_on_class s t κ hrel u₀ hleaf
    (fun v => (some v : Option V₂)) none (fun e he => absurd he (h₀ e))
  have hn₀ : (Finset.univ.filter fun e => s e = u₀).card = 0 := by
    rw [Finset.card_eq_zero]
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact h₀ e
  by_cases hc : κ (Sum.inl u₀) = c
  · have hnone : ∀ v, κ (Sum.inr v) ≠ c := by
      intro v hv
      have h1 := hφ (Sum.inr v) (Sum.inl u₀) (hv.trans hc.symm)
      rw [hφr, hφ₀] at h1
      exact Option.some_ne_none v h1
    refine Or.inl ⟨hc, hnone, ?_⟩
    have h := genus_add_card_eq s κ g₂ gX hgen u₀ hleaf c
    have hT : (Finset.univ.filter fun v' => κ (Sum.inr v') = c) = ∅ := by
      ext v'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact hnone v'
    rw [hT, Finset.card_empty, Finset.sum_empty, if_pos hc, if_pos hc, hn₀] at h
    omega
  · obtain ⟨v, hv⟩ := exists_inr_of_ne s t κ hedge hsurj u₀ hleaf hc
    have hv' : ∀ v', κ (Sum.inr v') = c ↔ v' = v := by
      intro v'
      refine ⟨fun h => ?_, fun h => by rw [h]; exact hv⟩
      have h1 := hφ (Sum.inr v') (Sum.inr v) (h.trans hv.symm)
      rw [hφr, hφr] at h1
      exact Option.some.inj h1
    refine Or.inr ⟨hc, v, hv', ?_⟩
    have h := genus_of_unique_inr s κ g₂ gX hgen u₀ hleaf c v hv'
    rw [if_neg hc, if_neg hc] at h
    omega

/-- The graph of a gluing in which the distinguished vertex `u₀` of the first side is the source
of exactly one edge `e₀`, so that every vertex of the first side is a leaf: every class contains
exactly one vertex of the second side and has its genus. -/
theorem graph_of_one_edge (s : Ed → V₁) (t : Ed → V₂) (κ : V₁ ⊕ V₂ → P) (g₂ : V₂ → ℕ)
    (gX : P → ℕ) (hedge : ∀ e, κ (Sum.inl (s e)) = κ (Sum.inr (t e)))
    (hrel : ∀ a b, κ a = κ b → Relation.EqvGen
      (fun a b => ∃ e, a = Sum.inl (s e) ∧ b = Sum.inr (t e)) a b)
    (hsurj : Surjective κ)
    (hgen : ∀ c, gX c + Fintype.card {x // κ x = c} =
      ∑ x with κ x = c, Sum.elim (fun _ => 0) g₂ x + Fintype.card {e // κ (Sum.inl (s e)) = c} + 1)
    (u₀ : V₁) (hleaf : ∀ u, u ≠ u₀ → ∃! e, s e = u) (e₀ : Ed) (h₀ : ∀ e, s e = u₀ ↔ e = e₀)
    (c : P) :
    ∃ v, (∀ v', κ (Sum.inr v') = c ↔ v' = v) ∧ gX c = g₂ v := by
  classical
  obtain ⟨φ, hφr, -, hφ⟩ := exists_const_on_class s t κ hrel u₀ hleaf
    (fun v => v) (t e₀) (fun e he => by rw [(h₀ e).1 he])
  have hn₀ : (Finset.univ.filter fun e => s e = u₀).card = 1 := by
    have : (Finset.univ.filter fun e => s e = u₀) = {e₀} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact h₀ e
    rw [this, Finset.card_singleton]
  have hex : ∃ v, κ (Sum.inr v) = c := by
    by_cases hc : κ (Sum.inl u₀) = c
    · exact ⟨t e₀, by rw [← hedge e₀, (h₀ e₀).2 rfl, hc]⟩
    · exact exists_inr_of_ne s t κ hedge hsurj u₀ hleaf hc
  obtain ⟨v, hv⟩ := hex
  have hv' : ∀ v', κ (Sum.inr v') = c ↔ v' = v := by
    intro v'
    refine ⟨fun h => ?_, fun h => by rw [h]; exact hv⟩
    have h1 := hφ (Sum.inr v') (Sum.inr v) (h.trans hv.symm)
    rwa [hφr, hφr] at h1
  refine ⟨v, hv', ?_⟩
  have h := genus_of_unique_inr s κ g₂ gX hgen u₀ hleaf c v hv'
  rw [hn₀] at h
  split_ifs at h <;> omega

/-- The graph of a gluing in which the distinguished vertex `u₀` of the first side is the source
of exactly two edges, with the same target: every class contains exactly one vertex of the
second side; the class of `u₀` is the class of the common target and its genus is one more than
the genus of the target, and every other class has the genus of its vertex. -/
theorem graph_of_two_edges_eq (s : Ed → V₁) (t : Ed → V₂) (κ : V₁ ⊕ V₂ → P) (g₂ : V₂ → ℕ)
    (gX : P → ℕ) (hedge : ∀ e, κ (Sum.inl (s e)) = κ (Sum.inr (t e)))
    (hrel : ∀ a b, κ a = κ b → Relation.EqvGen
      (fun a b => ∃ e, a = Sum.inl (s e) ∧ b = Sum.inr (t e)) a b)
    (hsurj : Surjective κ)
    (hgen : ∀ c, gX c + Fintype.card {x // κ x = c} =
      ∑ x with κ x = c, Sum.elim (fun _ => 0) g₂ x + Fintype.card {e // κ (Sum.inl (s e)) = c} + 1)
    (u₀ : V₁) (hleaf : ∀ u, u ≠ u₀ → ∃! e, s e = u) (e₁ e₂ : Ed) (hne : e₁ ≠ e₂)
    (h₀ : ∀ e, s e = u₀ ↔ e = e₁ ∨ e = e₂) (ht : t e₁ = t e₂) (c : P) :
    ∃ v, (∀ v', κ (Sum.inr v') = c ↔ v' = v) ∧
      ((κ (Sum.inl u₀) = c ∧ v = t e₁ ∧ gX c = g₂ v + 1) ∨
        (κ (Sum.inl u₀) ≠ c ∧ gX c = g₂ v)) := by
  classical
  obtain ⟨φ, hφr, -, hφ⟩ := exists_const_on_class s t κ hrel u₀ hleaf
    (fun v => v) (t e₁) (fun e he => by
      rcases (h₀ e).1 he with rfl | rfl
      · rfl
      · exact ht.symm)
  have hn₀ : (Finset.univ.filter fun e => s e = u₀).card = 2 := by
    have : (Finset.univ.filter fun e => s e = u₀) = {e₁, e₂} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact h₀ e
    rw [this, Finset.card_pair hne]
  have huniq : ∀ v, κ (Sum.inr v) = c → ∀ v', κ (Sum.inr v') = c ↔ v' = v := by
    intro v hv v'
    refine ⟨fun h => ?_, fun h => by rw [h]; exact hv⟩
    have h1 := hφ (Sum.inr v') (Sum.inr v) (h.trans hv.symm)
    rwa [hφr, hφr] at h1
  by_cases hc : κ (Sum.inl u₀) = c
  · have hv : κ (Sum.inr (t e₁)) = c := by rw [← hedge e₁, (h₀ e₁).2 (Or.inl rfl), hc]
    refine ⟨t e₁, huniq _ hv, Or.inl ⟨hc, rfl, ?_⟩⟩
    have h := genus_of_unique_inr s κ g₂ gX hgen u₀ hleaf c (t e₁) (huniq _ hv)
    rw [if_pos hc, if_pos hc, hn₀] at h
    omega
  · obtain ⟨v, hv⟩ := exists_inr_of_ne s t κ hedge hsurj u₀ hleaf hc
    refine ⟨v, huniq v hv, Or.inr ⟨hc, ?_⟩⟩
    have h := genus_of_unique_inr s κ g₂ gX hgen u₀ hleaf c v (huniq v hv)
    rw [if_neg hc, if_neg hc] at h
    omega

/-- The graph of a gluing in which the distinguished vertex `u₀` of the first side is the source
of exactly two edges, with different targets: the class of `u₀` contains exactly the two targets
among the vertices of the second side, and its genus is the sum of their genera; every other
class contains exactly one vertex of the second side and has its genus. -/
theorem graph_of_two_edges_ne (s : Ed → V₁) (t : Ed → V₂) (κ : V₁ ⊕ V₂ → P) (g₂ : V₂ → ℕ)
    (gX : P → ℕ) (hedge : ∀ e, κ (Sum.inl (s e)) = κ (Sum.inr (t e)))
    (hrel : ∀ a b, κ a = κ b → Relation.EqvGen
      (fun a b => ∃ e, a = Sum.inl (s e) ∧ b = Sum.inr (t e)) a b)
    (hsurj : Surjective κ)
    (hgen : ∀ c, gX c + Fintype.card {x // κ x = c} =
      ∑ x with κ x = c, Sum.elim (fun _ => 0) g₂ x + Fintype.card {e // κ (Sum.inl (s e)) = c} + 1)
    (u₀ : V₁) (hleaf : ∀ u, u ≠ u₀ → ∃! e, s e = u) (e₁ e₂ : Ed) (hne : e₁ ≠ e₂)
    (h₀ : ∀ e, s e = u₀ ↔ e = e₁ ∨ e = e₂) (ht : t e₁ ≠ t e₂) (c : P) :
    (κ (Sum.inl u₀) = c ∧ (∀ v', κ (Sum.inr v') = c ↔ v' = t e₁ ∨ v' = t e₂) ∧
        gX c = g₂ (t e₁) + g₂ (t e₂)) ∨
      (κ (Sum.inl u₀) ≠ c ∧ ∃ v, (∀ v', κ (Sum.inr v') = c ↔ v' = v) ∧ gX c = g₂ v) := by
  classical
  -- the two targets are identified
  obtain ⟨φ, hφr, hφ₀, hφ⟩ := exists_const_on_class s t κ hrel u₀ hleaf
    (fun v => if v = t e₂ then t e₁ else v) (t e₁) (fun e he => by
      rcases (h₀ e).1 he with rfl | rfl
      · exact if_neg ht
      · exact if_pos rfl)
  have hn₀ : (Finset.univ.filter fun e => s e = u₀).card = 2 := by
    have : (Finset.univ.filter fun e => s e = u₀) = {e₁, e₂} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact h₀ e
    rw [this, Finset.card_pair hne]
  have h1 : κ (Sum.inr (t e₁)) = κ (Sum.inl u₀) := by rw [← hedge e₁, (h₀ e₁).2 (Or.inl rfl)]
  have h2 : κ (Sum.inr (t e₂)) = κ (Sum.inl u₀) := by rw [← hedge e₂, (h₀ e₂).2 (Or.inr rfl)]
  by_cases hc : κ (Sum.inl u₀) = c
  · have hT : ∀ v', κ (Sum.inr v') = c ↔ v' = t e₁ ∨ v' = t e₂ := by
      intro v'
      constructor
      · intro h
        have h3 := hφ (Sum.inr v') (Sum.inl u₀) (h.trans hc.symm)
        rw [hφr, hφ₀] at h3
        by_cases hv' : v' = t e₂
        · exact Or.inr hv'
        · rw [if_neg hv'] at h3
          exact Or.inl h3
      · rintro (rfl | rfl)
        · rw [h1, hc]
        · rw [h2, hc]
    refine Or.inl ⟨hc, hT, ?_⟩
    have h := genus_add_card_eq s κ g₂ gX hgen u₀ hleaf c
    have hF : (Finset.univ.filter fun v' => κ (Sum.inr v') = c) = {t e₁, t e₂} := by
      ext v'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact hT v'
    rw [hF, Finset.card_pair ht, Finset.sum_pair ht, if_pos hc, if_pos hc, hn₀] at h
    omega
  · obtain ⟨v, hv⟩ := exists_inr_of_ne s t κ hedge hsurj u₀ hleaf hc
    have hv1 : v ≠ t e₁ := fun h => hc (by rw [← h1, ← h, hv])
    have hv2 : v ≠ t e₂ := fun h => hc (by rw [← h2, ← h, hv])
    have hv' : ∀ v', κ (Sum.inr v') = c ↔ v' = v := by
      intro v'
      refine ⟨fun h => ?_, fun h => by rw [h]; exact hv⟩
      have h3 := hφ (Sum.inr v') (Sum.inr v) (h.trans hv.symm)
      rw [hφr, hφr, if_neg hv2] at h3
      by_cases hv'2 : v' = t e₂
      · exact absurd (by rw [← h2, ← hv'2, h]) hc
      · rwa [if_neg hv'2] at h3
    refine Or.inr ⟨hc, v, hv', ?_⟩
    have h := genus_of_unique_inr s κ g₂ gX hgen u₀ hleaf c v hv'
    rw [if_neg hc, if_neg hc] at h
    omega

end BordismB
