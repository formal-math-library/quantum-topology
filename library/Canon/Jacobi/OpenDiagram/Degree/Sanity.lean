import Canon.Jacobi.OpenDiagram.Degree
import Canon.Jacobi.OpenDiagram.Sanity

/-!
# Tests of `Jacobi.OpenDiagram.degree`

The number of vertices is twice the degree, the degrees of the smallest open diagrams, additivity
under disjoint union, the diagrams of degree zero, and the comparison with the degree of a diagram
on an interval.
-/

namespace Jacobi

namespace OpenDiagram

variable {V L W M : Type*}

/-- The degree is half the number of internal vertices and legs, whichever way the two finite
sets of vertices are counted. -/
theorem degree_eq_natCard (D : OpenDiagram V L) : D.degree = (Nat.card V + Nat.card L) / 2 := by
  simp only [degree, Fintype.card_eq_nat_card]

/-- The number of vertices of an open diagram, internal vertices and legs together, is twice its
degree: the half in the definition is exact. -/
theorem two_mul_degree (D : OpenDiagram V L) : 2 * D.degree = Nat.card V + Nat.card L := by
  rw [degree_eq_natCard]
  exact Nat.two_mul_div_two_of_even (even_natCard_vertices D)

/-- The empty diagram has degree zero, the strut and the lollipop have degree one, the tripod and
the diagram with a double edge have degree two. -/
theorem degree_values :
    empty.degree = 0 ∧ strut.degree = 1 ∧ lollipop.degree = 1 ∧ tripod.degree = 2 ∧
      doubleEdge.degree = 2 := by
  simp [degree_eq_natCard]

/-- Every open diagram with one internal vertex and three legs has degree two. -/
theorem degree_one_three (D : OpenDiagram (Fin 1) (Fin 3)) : D.degree = 2 := by
  simp [degree_eq_natCard]

/-- The degree of a disjoint union is the sum of the degrees. -/
theorem degree_sum (D : OpenDiagram V L) (E : OpenDiagram W M) :
    (D.sum E).degree = D.degree + E.degree := by
  have := D.finite_vertices
  have := D.finite_legs
  have := E.finite_vertices
  have := E.finite_legs
  have h := two_mul_degree (D.sum E)
  rw [Nat.card_sum, Nat.card_sum] at h
  have hD := two_mul_degree D
  have hE := two_mul_degree E
  omega

/-- An open diagram of degree zero is empty: it has no internal vertex and no leg. -/
theorem isEmpty_of_degree_eq_zero (D : OpenDiagram V L) (h : D.degree = 0) :
    IsEmpty V ∧ IsEmpty L := by
  have := D.finite_vertices
  have := D.finite_legs
  have h2 := two_mul_degree D
  rw [h] at h2
  exact ⟨(Nat.card_eq_zero.mp (by omega)).resolve_right (not_infinite_iff_finite.mpr ‹_›),
    (Nat.card_eq_zero.mp (by omega)).resolve_right (not_infinite_iff_finite.mpr ‹_›)⟩

/-- An open diagram with a vertex has positive degree. -/
theorem degree_pos (D : OpenDiagram V L) [Nonempty (V ⊕ L)] : 0 < D.degree := by
  rcases Nat.eq_zero_or_pos D.degree with h | h
  · obtain ⟨hV, hL⟩ := isEmpty_of_degree_eq_zero D h
    exact (isEmptyElim (Classical.arbitrary (V ⊕ L)) : False).elim
  · exact h

section Skeleton

variable {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]

/-- The degree of an open diagram is the degree of the diagram on an interval obtained by
listing its legs in some order. -/
theorem degree_toTangleDiagram (D : OpenDiagram V L) (legs : List L) (hnd : legs.Nodup)
    (hall : ∀ l, l ∈ legs) : (D.toTangleDiagram legs hnd hall).degree = D.degree := by
  rw [degree_eq_natCard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  rfl

end Skeleton

end OpenDiagram

end Jacobi
