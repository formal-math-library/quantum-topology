import Canon.Cluster.ExceptionalQuiver
import Canon.Lemmas.Cluster.MutationFinite.Rows

/-!
# Representatives of the eleven exceptional types

One standard quiver for each exceptional type, on the numbering of the edges of the type: the
trees are oriented from the first to the second vertex of each edge, a double edge points from
its first to its second vertex, and the triangles on a double edge are oriented cycles.
-/

namespace Cluster.Quiv

/-- The arrows of the representative quiver of an exceptional type, a double arrow listed
twice. -/
def repArrows : ExceptionalType → List (ℕ × ℕ)
  | .E₆ => [(0, 1), (1, 2), (2, 3), (3, 4), (2, 5)]
  | .E₇ => [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (2, 6)]
  | .E₈ => [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (2, 7)]
  | .affineE₆ => [(0, 1), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6)]
  | .affineE₇ => [(0, 1), (0, 2), (2, 3), (3, 4), (0, 5), (5, 6), (6, 7)]
  | .affineE₈ => [(0, 1), (0, 2), (2, 3), (0, 4), (4, 5), (5, 6), (6, 7), (7, 8)]
  | .ellipticE₆ => [(0, 1), (0, 1), (2, 0), (1, 2), (2, 3), (4, 0), (1, 4), (4, 5),
      (6, 0), (1, 6), (6, 7)]
  | .ellipticE₇ => [(0, 1), (0, 1), (2, 0), (1, 2), (3, 0), (1, 3), (3, 4), (4, 5),
      (6, 0), (1, 6), (6, 7), (7, 8)]
  | .ellipticE₈ => [(0, 1), (0, 1), (2, 0), (1, 2), (3, 0), (1, 3), (3, 4),
      (5, 0), (1, 5), (5, 6), (6, 7), (7, 8), (8, 9)]
  | .X₆ => [(1, 2), (1, 2), (3, 4), (3, 4), (0, 1), (2, 0), (0, 3), (4, 0), (0, 5)]
  | .X₇ => [(1, 2), (1, 2), (3, 4), (3, 4), (5, 6), (5, 6),
      (0, 1), (2, 0), (0, 3), (4, 0), (0, 5), (6, 0)]

/-- The rows of the matrix of the representative quiver of an exceptional type. -/
def repRows (t : ExceptionalType) : List (List ℤ) :=
  tabulate t.rank fun i j => ((repArrows t).count (i, j) : ℤ) - (repArrows t).count (j, i)

/-- The matrix of the representative quiver of an exceptional type. -/
def rep (t : ExceptionalType) : Matrix (Fin t.rank) (Fin t.rank) ℤ :=
  ofRows t.rank (repRows t)

/-- An entry of the representative is the number of its arrows, counted with sign. -/
theorem rep_apply (t : ExceptionalType) (i j : Fin t.rank) :
    rep t i j = ((repArrows t).count ((i : ℕ), (j : ℕ)) : ℤ) -
      (repArrows t).count ((j : ℕ), (i : ℕ)) :=
  entryAt_tabulate _ i.isLt j.isLt

/-- The representative of a type is skew-symmetric. -/
theorem rep_skew (t : ExceptionalType) : Skew (rep t) := fun i j => by
  simp [rep_apply]

/-- The entries of the representative have the multiplicities of the diagram and give no
transitive triangle. -/
theorem repRows_spec (t : ExceptionalType) :
    (∀ i < t.rank, ∀ j < t.rank,
        (entryAt (repRows t) i j).natAbs = t.edges.count (i, j) + t.edges.count (j, i)) ∧
      ∀ i < t.rank, ∀ j < t.rank, ∀ k < t.rank,
        ¬ (0 < entryAt (repRows t) i j ∧ 0 < entryAt (repRows t) j k ∧
          0 < entryAt (repRows t) i k) := by
  cases t <;> decide +kernel

/-- The representative of a type is one of the standard quivers of that type. -/
theorem isExceptionalQuiver_rep (t : ExceptionalType) : IsExceptionalQuiver t (rep t) := by
  refine ⟨Equiv.refl _, fun i j => ⟨rep_skew t i j, ?_⟩, fun i j k hij hjk hik => ?_⟩
  · rw [rep, ofRows_apply, ← Int.natCast_natAbs, (repRows_spec t).1 i i.isLt j j.isLt]
    rfl
  · exact (repRows_spec t).2 i i.isLt j j.isLt k k.isLt ⟨hij, hjk, hik⟩

/-- A relabelling of the representative is one of the standard quivers of that type. -/
theorem isExceptionalQuiver_reindex_rep {V : Type*} (t : ExceptionalType)
    (e : Fin t.rank ≃ V) : IsExceptionalQuiver t (Matrix.reindex e e (rep t)) := by
  obtain ⟨f, hf, hc⟩ := isExceptionalQuiver_rep t
  exact ⟨e.symm.trans f, fun i j => hf (e.symm i) (e.symm j),
    fun i j k => hc (e.symm i) (e.symm j) (e.symm k)⟩

end Cluster.Quiv
