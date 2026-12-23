import Canon.Jacobi.Diagram

/-!
# Disjoint unions of uni-trivalent graphs

The graph on the disjoint unions of the vertices and of the legs of two graphs, and a general way
of building a graph from a matching of any set in bijection with its half-edges.
-/

namespace Jacobi

namespace Diagram

variable {V L W M : Type*}

/-- The graph whose pairing of half-edges is carried over from an involution without fixed points
on another set `α`, along a bijection of `α` with the half-edges. -/
def ofPerm {α : Type*} [Finite W] [Finite M] (e : α ≃ HalfEdge W M) (p : Equiv.Perm α)
    (hp : ∀ a, p (p a) = a) (hp' : ∀ a, p a ≠ a) : Diagram W M where
  pair := (e.symm.trans p).trans e
  pair_pair x := by simp [hp]
  pair_ne x h := hp' (e.symm x) (e.eq_symm_apply.mpr h)

/-- The bijection between the disjoint union of the half-edges of two graphs and the half-edges
of a graph on the disjoint unions of their vertices and of their legs. -/
def sumEquiv (V W L M : Type*) : HalfEdge V L ⊕ HalfEdge W M ≃ HalfEdge (V ⊕ W) (L ⊕ M) where
  toFun
    | Sum.inl (Sum.inl (v, i)) => Sum.inl (Sum.inl v, i)
    | Sum.inl (Sum.inr l) => Sum.inr (Sum.inl l)
    | Sum.inr (Sum.inl (w, i)) => Sum.inl (Sum.inr w, i)
    | Sum.inr (Sum.inr m) => Sum.inr (Sum.inr m)
  invFun
    | Sum.inl (Sum.inl v, i) => Sum.inl (Sum.inl (v, i))
    | Sum.inl (Sum.inr w, i) => Sum.inr (Sum.inl (w, i))
    | Sum.inr (Sum.inl l) => Sum.inl (Sum.inr l)
    | Sum.inr (Sum.inr m) => Sum.inr (Sum.inr m)
  left_inv x := by rcases x with (⟨v, i⟩ | l) | (⟨w, i⟩ | m) <;> rfl
  right_inv x := by rcases x with ⟨v | w, i⟩ | l | m <;> rfl

/-- The disjoint union of two graphs. -/
def sum (D : Diagram V L) (E : Diagram W M) : Diagram (V ⊕ W) (L ⊕ M) :=
  haveI := D.finite_vertices
  haveI := D.finite_legs
  haveI := E.finite_vertices
  haveI := E.finite_legs
  ofPerm (sumEquiv V W L M) (Equiv.sumCongr D.pair E.pair)
    (fun a => by rcases a with a | a <;> simp)
    (fun a => by rcases a with a | a <;> simp [D.pair_ne, E.pair_ne])

end Diagram

end Jacobi
