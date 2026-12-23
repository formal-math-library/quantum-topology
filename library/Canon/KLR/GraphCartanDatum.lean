/-
The Cartan datum of a graph.
-/
import Canon.KLR.Algebra
import Canon.QuantumGroup.CartanDatum

/-!
# The Cartan datum of a graph

Khovanov and Lauda start from a graph `Γ` without loops and multiple edges, with vertex set `I`;
its Cartan matrix has the entries `i · i = 2`, `i · j = -1` for an edge and `i · j = 0`
otherwise, and it is the simply-laced Cartan datum for which Lusztig's algebra `f` and its
integral form are taken.

* `KLRAlgebra.graphCartanDatum G`: this Cartan datum, for a simple graph `G`.
-/

universe u

namespace KLRAlgebra

variable {I : Type u}

/-- The Cartan datum of a simple graph `G` on `I`: the Cartan matrix has the entries
`graphForm G i j`, that is `2` on the diagonal, `-1` for two vertices joined by an edge and `0`
for two distinct vertices that are not joined, and every symmetrizer is `1`. Its pairing is the
bilinear form `i · j = graphForm G i j` of the graph, and Lusztig's algebra `f` of the graph is
the one of this datum.

See more: khovanov-lauda-i p.6
See more: khovanov-lauda-i p.3 -/
noncomputable def graphCartanDatum (G : SimpleGraph I) : QuantumGroup.CartanDatum I where
  cartan := Matrix.of (graphForm G)
  d _ := 1
  cartan_diag i := by simp [graphForm]
  cartan_nonpos i j h := by
    simp only [Matrix.of_apply, graphForm, if_neg h]
    split_ifs <;> norm_num
  d_pos _ := Nat.one_pos
  symm i j := by
    have h : graphForm G i j = graphForm G j i := by
      unfold graphForm
      by_cases hij : i = j
      · subst hij; rfl
      · have hji : ¬ j = i := fun h => hij h.symm
        by_cases hadj : G.Adj i j
        · simp [hij, hji, hadj, hadj.symm]
        · have hadj' : ¬ G.Adj j i := fun h => hadj h.symm
          simp [hij, hji, hadj, hadj']
    simp only [Matrix.of_apply, h]

end KLRAlgebra
