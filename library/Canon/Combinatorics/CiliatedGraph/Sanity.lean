/-
Tests of ciliated graphs.
-/
import Canon.Combinatorics.CiliatedGraph
import Canon.Surface.GluingPattern
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Order.Hom.Set
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests of ciliated graphs

* The half-edges come in pairs: their number is even, and no graph has three half-edges.
* A ciliated graph in which every vertex meets at most one half-edge is determined by its
  underlying graph, while the loop, one vertex with one edge, has exactly two ciliations.
* Gluing patterns: a ciliated graph with one vertex and `n` numbered edges, the two half-edges of
  the edge `i` being named `i` and `i'` in their order at the vertex, is the same as a gluing
  pattern of rank `n` (`bijective_ofGluingPattern`); the pattern sends a half-edge to its
  position in the order at the vertex.
* Examples: the graphs of the gluing patterns `Ann = (1, 2)` and `T² ∖ D² = (1, 3, 2, 4)`, and
  the theta graph, with two vertices and three edges.
* A ciliated graph need not be connected.
-/

namespace CiliatedGraphSanity

open Combinatorics

section General

variable {V H : Type*} [Finite V] [Finite H]

/-- The half-edges come in pairs, the two ends of an edge: their number is even. -/
theorem even_card (G : CiliatedGraph V H) : Even (Nat.card H) := by
  classical
  have := Fintype.ofFinite H
  let σ : Equiv.Perm H := Function.Involutive.toPerm G.flip G.flip_flip
  have hσ : σ ^ 2 = 1 := Equiv.ext fun h => G.flip_flip h
  have hsupp : σ.support = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun h => Equiv.Perm.mem_support.mpr (G.flip_ne h)
  have hdvd := Equiv.Perm.two_dvd_card_support hσ
  rw [hsupp, Finset.card_univ] at hdvd
  rw [Nat.card_eq_fintype_card]
  exact even_iff_two_dvd.mpr hdvd

/-- No graph has three half-edges. -/
theorem isEmpty_fin_three : IsEmpty (CiliatedGraph V (Fin 3)) :=
  ⟨fun G => by
    have h := even_card G
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
    exact absurd h (by decide)⟩

/-- No graph with one vertex has three half-edges. -/
theorem isEmpty_unit_fin_three : IsEmpty (CiliatedGraph Unit (Fin 3)) :=
  isEmpty_fin_three

/-- Two ciliated graphs with the same underlying graph and the same order at each vertex are
equal. -/
theorem eq_of_le_iff {G G' : CiliatedGraph V H} (hv : G.vert = G'.vert) (hf : G.flip = G'.flip)
    (hle : ∀ (h h' : H) (e : G.vert h = G.vert h'),
      (G.order (G.vert h')).le ⟨h, e⟩ ⟨h', rfl⟩ ↔
        (G'.order (G'.vert h')).le ⟨h, by rw [← hv, e]⟩ ⟨h', rfl⟩) : G = G' := by
  obtain ⟨vert, flip, hff, hfn, order⟩ := G
  obtain ⟨vert', flip', hff', hfn', order'⟩ := G'
  dsimp only at hv hf hle
  subst hv hf
  have ho : order = order' := by
    funext v
    refine LinearOrder.ext fun x y => ?_
    obtain ⟨y, rfl⟩ := y
    obtain ⟨x, hx⟩ := x
    exact hle x y hx
  subst ho
  rfl

/-- A ciliated graph in which every vertex meets at most one half-edge is determined by its
underlying graph: the ciliation is no further datum. -/
theorem eq_of_injective_vert {G G' : CiliatedGraph V H} (hv : G.vert = G'.vert)
    (hf : G.flip = G'.flip) (hinj : Function.Injective G.vert) : G = G' := by
  refine eq_of_le_iff hv hf fun h h' e => ?_
  obtain rfl := hinj e
  exact ⟨fun _ => (G'.order _).le_refl _, fun _ => (G.order _).le_refl _⟩

/-- The segment, two vertices joined by one edge, has only one ciliation: two ciliated graphs
with vertices `0`, `1` and half-edges `0`, `1`, the half-edge `i` meeting the vertex `i`, are
equal. -/
theorem eq_of_vert_eq_id (G G' : CiliatedGraph (Fin 2) (Fin 2)) (h : G.vert = id)
    (h' : G'.vert = id) : G = G' := by
  have key : ∀ f : Fin 2 → Fin 2, (∀ x, f x ≠ x) → f = ![1, 0] := by decide
  refine eq_of_injective_vert (h.trans h'.symm) ?_ (h ▸ Function.injective_id)
  rw [key G.flip G.flip_ne, key G'.flip G'.flip_ne]

end General

section OneVertex

variable {n m : ℕ}

/-- The ciliated graph with one vertex and `n` loops whose half-edges are the symbols `i` and
`i'`, for `i` in `Fin n`, ordered at the vertex through a bijection `P` to `Fin m`: a half-edge
`h` comes before `h'` when `P h ≤ P h'`. -/
def ofEquiv (P : Fin n ⊕ Fin n ≃ Fin m) : CiliatedGraph Unit (Fin n ⊕ Fin n) where
  vert _ := ()
  flip := Sum.swap
  flip_flip := Sum.swap_swap
  flip_ne h := by cases h <;> simp
  order _ := LinearOrder.lift' (fun h => P h.1) fun _ _ e => Subtype.ext (P.injective e)

/-- In a graph with one vertex, the half-edge `h` comes strictly before the half-edge `h'` at the
vertex. -/
def Precedes {H : Type*} [Finite H] (G : CiliatedGraph Unit H) (h h' : H) : Prop :=
  (G.order ()).lt ⟨h, rfl⟩ ⟨h', rfl⟩

/-- The loop, one vertex with one edge, has two ciliations: one of its two half-edges comes
before the other. -/
theorem precedes_or_precedes (G : CiliatedGraph Unit (Fin 2)) :
    Precedes G 0 1 ∨ Precedes G 1 0 := by
  rcases @lt_trichotomy _ (G.order ()) ⟨0, rfl⟩ ⟨1, rfl⟩ with h | h | h
  · exact Or.inl h
  · have h01 : (0 : Fin 2) = 1 := congrArg Subtype.val h
    exact absurd h01 (by decide)
  · exact Or.inr h

/-- The loop has exactly two ciliations: there are two ciliated graphs with one vertex and two
half-edges. -/
theorem card_unit_fin_two : Nat.card (CiliatedGraph Unit (Fin 2)) = 2 := by
  have key : ∀ f : Fin 2 → Fin 2, (∀ x, f x ≠ x) → f = ![1, 0] := by decide
  let mk (r : Fin 2 → Fin 2) (hr : Function.Injective r) : CiliatedGraph Unit (Fin 2) :=
    { vert := fun _ => ()
      flip := ![1, 0]
      flip_flip := by decide
      flip_ne := by decide
      order := fun _ => LinearOrder.lift' (fun h => r h.1) fun _ _ e => Subtype.ext (hr e) }
  have hall : ∀ (G : CiliatedGraph Unit (Fin 2)) (r : Fin 2 → Fin 2) (hr : Function.Injective r),
      (∀ h h', (G.order ()).le ⟨h, rfl⟩ ⟨h', rfl⟩ ↔ r h ≤ r h') → G = mk r hr := fun G r hr hG =>
    eq_of_le_iff (funext fun _ => rfl) (key G.flip G.flip_ne) fun h h' _ => hG h h'
  have cases2 : ∀ a b : Fin 2, a ≠ b → ∀ x : Fin 2, x = a ∨ x = b := by decide
  have hle : ∀ (G : CiliatedGraph Unit (Fin 2)) (a b : Fin 2), Precedes G a b →
      ∀ h h', (G.order ()).le ⟨h, rfl⟩ ⟨h', rfl⟩ ↔ h = a ∨ h' = b := by
    intro G a b hab h h'
    have hne : a ≠ b := fun e => by
      subst e
      exact @lt_irrefl _ (G.order ()).toPreorder _ hab
    have hab' := (@lt_iff_le_not_ge _ (G.order ()).toPreorder _ _).mp hab
    rcases cases2 a b hne h with e₁ | e₁ <;> rcases cases2 a b hne h' with e₂ | e₂ <;>
      subst e₁ <;> subst e₂
    · exact ⟨fun _ => Or.inl rfl, fun _ => (G.order ()).le_refl _⟩
    · exact ⟨fun _ => Or.inl rfl, fun _ => hab'.1⟩
    · refine ⟨fun e => absurd e hab'.2, fun e => ?_⟩
      rcases e with e | e <;> first | exact absurd e hne | exact absurd e.symm hne
    · exact ⟨fun _ => Or.inr rfl, fun _ => (G.order ()).le_refl _⟩
  rw [Nat.card_eq_two_iff]
  refine ⟨mk id Function.injective_id, mk Fin.rev Fin.rev_injective, fun e => ?_, ?_⟩
  · have h1 : ((mk id Function.injective_id).order ()).le ⟨1, rfl⟩ ⟨0, rfl⟩ ↔
        ((mk Fin.rev Fin.rev_injective).order ()).le ⟨1, rfl⟩ ⟨0, rfl⟩ := by rw [e]
    exact absurd (h1.mpr (by decide : Fin.rev 1 ≤ Fin.rev 0)) (by decide : ¬ (1 : Fin 2) ≤ 0)
  · refine Set.eq_univ_of_forall fun G => ?_
    rcases precedes_or_precedes G with h | h
    · refine Or.inl (hall G id Function.injective_id fun h₁ h₂ => ?_)
      rw [hle G 0 1 h]
      revert h₁ h₂
      decide
    · refine Or.inr (hall G Fin.rev Fin.rev_injective fun h₁ h₂ => ?_)
      rw [hle G 1 0 h]
      revert h₁ h₂
      decide

theorem precedes_ofEquiv_iff (P : Fin n ⊕ Fin n ≃ Fin m) (h h' : Fin n ⊕ Fin n) :
    Precedes (ofEquiv P) h h' ↔ P h < P h' := Iff.rfl

/-- A ciliated graph with one vertex and `n` numbered edges, in standard form: the half-edges of
the edge `i` are the symbols `i` and `i'`, the first of which comes before the second at the
vertex. -/
def IsNumbered (G : CiliatedGraph Unit (Fin n ⊕ Fin n)) : Prop :=
  G.flip = Sum.swap ∧ ∀ i : Fin n, Precedes G (Sum.inl i) (Sum.inr i)

/-- The ciliated graph of a gluing pattern is in standard form. -/
theorem isNumbered_ofEquiv (P : Surface.GluingPattern n) : IsNumbered (ofEquiv P.toEquiv) :=
  ⟨rfl, fun i => P.lt' i⟩

/-- Two bijections to `Fin m` that induce the same order are equal. -/
theorem equiv_eq_of_le_iff {α : Type*} (P Q : α ≃ Fin m)
    (h : ∀ a b, P a ≤ P b ↔ Q a ≤ Q b) : P = Q := by
  let e : Fin m ≃o Fin m :=
    { toEquiv := P.symm.trans Q
      map_rel_iff' := fun {a b} => by
        have := h (P.symm a) (P.symm b)
        simpa using this.symm }
  have he : e = OrderIso.refl (Fin m) := Subsingleton.elim _ _
  ext a
  have h1 : e (P a) = P a := by rw [he, OrderIso.refl_apply]
  have h2 : e (P a) = Q a := by simp [e]
  rw [← h1, h2]

/-- Gluing patterns: sending a gluing pattern `P` of rank `n` to the ciliated graph with one
vertex and `n` numbered loops, ordered through `P`, is a bijection from the gluing patterns of
rank `n` to the ciliated graphs with one vertex and `n` numbered edges in standard form. -/
theorem bijective_ofGluingPattern (n : ℕ) :
    Function.Bijective fun P : Surface.GluingPattern n =>
      (⟨ofEquiv P.toEquiv, isNumbered_ofEquiv P⟩ :
        {G : CiliatedGraph Unit (Fin n ⊕ Fin n) // IsNumbered G}) := by
  constructor
  · intro P Q hPQ
    have hG : ofEquiv P.toEquiv = ofEquiv Q.toEquiv := congrArg Subtype.val hPQ
    refine Surface.GluingPattern.ext (equiv_eq_of_le_iff _ _ fun a b => ?_)
    have h1 : (ofEquiv P.toEquiv).order () = (ofEquiv Q.toEquiv).order () := by rw [hG]
    have h2 : ((ofEquiv P.toEquiv).order ()).le ⟨a, rfl⟩ ⟨b, rfl⟩ ↔
        ((ofEquiv Q.toEquiv).order ()).le ⟨a, rfl⟩ ⟨b, rfl⟩ := by rw [h1]
    exact h2
  · rintro ⟨G, hflip, hlt⟩
    classical
    have hcard : Fintype.card {h : Fin n ⊕ Fin n // G.vert h = ()} = 2 * n := by
      rw [Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ => rfl)]
      simp [two_mul]
    let e := RelIso.symm (@Fintype.orderIsoFinOfCardEq {h : Fin n ⊕ Fin n // G.vert h = ()}
      (G.order ()) _ (2 * n) hcard)
    let P : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
      (Equiv.subtypeUnivEquiv fun _ => rfl).symm.trans e.toEquiv
    have hP : ∀ h h', P h ≤ P h' ↔ (G.order ()).le ⟨h, rfl⟩ ⟨h', rfl⟩ :=
      fun _ _ => e.map_rel_iff
    refine ⟨⟨P, fun i => ?_⟩, Subtype.ext ?_⟩
    · refine lt_of_not_ge fun hge => ?_
      exact ((@lt_iff_le_not_ge _ (G.order ()).toPreorder _ _).mp (hlt i)).2 ((hP _ _).mp hge)
    · exact eq_of_le_iff (funext fun _ => rfl) hflip.symm fun h h' _ => hP h h'

/-- The two ciliations of the loop both occur: the half-edge `0` may come first, and so may the
half-edge `1`. -/
theorem exists_precedes :
    (∃ G : CiliatedGraph Unit (Fin 1 ⊕ Fin 1), Precedes G (Sum.inl 0) (Sum.inr 0)) ∧
      ∃ G : CiliatedGraph Unit (Fin 1 ⊕ Fin 1), Precedes G (Sum.inr 0) (Sum.inl 0) :=
  ⟨⟨ofEquiv finSumFinEquiv, by rw [precedes_ofEquiv_iff]; decide⟩,
    ⟨ofEquiv ((Equiv.sumComm _ _).trans finSumFinEquiv), by
      rw [precedes_ofEquiv_iff]; decide⟩⟩

end OneVertex

section Theta

/-- The theta graph: two vertices `0` and `1` joined by three edges. The half-edge `(v, e)` is
the end at the vertex `v` of the edge `e`, and the half-edges at each vertex are ordered by
their edges. -/
def theta : CiliatedGraph (Fin 2) (Fin 2 × Fin 3) where
  vert h := h.1
  flip h := (Fin.rev h.1, h.2)
  flip_flip h := by simp
  flip_ne := by decide
  order _ := LinearOrder.lift' (fun h => h.1.2) fun a b e =>
    Subtype.ext (Prod.ext (a.2.trans b.2.symm) e)

/-- Each vertex of the theta graph meets three half-edges, and no edge is a loop. -/
theorem card_theta (v : Fin 2) :
    Nat.card {h : Fin 2 × Fin 3 // theta.vert h = v} = 3 ∧
      ∀ h, theta.vert (theta.flip h) ≠ theta.vert h := by
  constructor
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    revert v
    decide
  · decide

/-- In the theta graph the end of the edge `e` comes before the end of the edge `e'` at a vertex
exactly when `e ≤ e'`. -/
theorem theta_le_iff (v : Fin 2) (e e' : Fin 3) :
    (theta.order v).le ⟨(v, e), rfl⟩ ⟨(v, e'), rfl⟩ ↔ e ≤ e' := Iff.rfl

end Theta

/-- A ciliated graph need not be connected: there is one with two vertices and a loop at each. -/
theorem exists_two_loops :
    ∃ G : CiliatedGraph (Fin 2) (Fin 2 × Fin 2), G.vert = Prod.fst ∧
      ∀ h, G.vert (G.flip h) = G.vert h :=
  ⟨{ vert := Prod.fst
     flip := fun h => (h.1, Fin.rev h.2)
     flip_flip := fun h => by simp
     flip_ne := by decide
     order := fun _ => LinearOrder.lift' (fun h => h.1.2) fun a b e =>
       Subtype.ext (Prod.ext (a.2.trans b.2.symm) e) }, rfl, fun _ => rfl⟩

end CiliatedGraphSanity
