/-
The Cartan datum of a finite graph without loops.
-/
import Canon.QuantumGroup.CartanDatum
import Mathlib.Data.Sym.Sym2
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The Cartan datum of a graph

A finite graph with an orientation is given by a set `I` of vertices, a set `Ω` of edges and the
two maps `out` and `inn` from `Ω` to `I` which send an edge to its first and to its second vertex.
Several edges may join the same two vertices. The graph has no loops if `out h ≠ inn h` for every
edge `h`.

## Main definitions

* `ComparisonTheorems.GeometricCanonicalBasis.graphCartanDatum out inn`: the symmetric Cartan datum of a
  graph without loops, with `i · i = 2` and `i · j` minus the number of edges that join `i` and `j`.
-/

universe u v

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- The **Cartan datum of a finite graph without loops**, with the set `I` of vertices and the set
`Ω` of edges, each edge `h` leading from `out h` to `inn h`: the symmetric Cartan datum with
`i · i = 2` for each vertex `i`, and with `i · j` minus the number of edges that join `i` and `j`,
in one direction or the other, for `i ≠ j`. It does not depend on the directions of the edges.

See more: kashiwara-saito-geometric-crystal p.9
Convention: the graph of the source is finite; infinitely many edges between two vertices would count as none. -/
noncomputable def graphCartanDatum {I : Type u} {Ω : Type v} (out inn : Ω → I)
    (hloop : ∀ h, out h ≠ inn h) : QuantumGroup.CartanDatum I where
  cartan := open Classical in
    Matrix.of fun i j => (if i = j then 2 else 0) - Nat.card {h // s(out h, inn h) = s(i, j)}
  d _ := 1
  cartan_diag i := by
    have : IsEmpty {h // s(out h, inn h) = s(i, i)} := ⟨fun h => hloop h.1 (by
      rcases Sym2.eq_iff.1 h.2 with h' | h' <;> exact h'.1.trans h'.2.symm)⟩
    rw [Matrix.of_apply, if_pos rfl, Nat.card_of_isEmpty, Nat.cast_zero, sub_zero]
  cartan_nonpos i j h := by simp [h]
  d_pos _ := Nat.one_pos
  symm i j := by
    rcases eq_or_ne i j with rfl | h
    · rfl
    · rw [Matrix.of_apply, Matrix.of_apply, if_neg h, if_neg h.symm, Sym2.eq_swap]

end ComparisonTheorems.GeometricCanonicalBasis
