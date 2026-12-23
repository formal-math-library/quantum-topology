import Canon.Export.Knot.NormalPattern

/-!
# Reduction of acyclic normal patterns

An acyclic normal pattern on the 2-skeleton of a pseudomanifold can be replaced by a reduced
acyclic normal one, lighter unless it was reduced, with the same parity and no more points on
every edge.
-/

namespace Export

/-- Let `K` be a pseudomanifold and `P` an acyclic normal pattern of arcs on its triangles. Then
there is a normal pattern `Q` on `K` that is reduced and acyclic, has weight at most that of `P`,
strictly less if `P` is not reduced, and on each edge has the number of points of `P` less a
nonnegative even number.

Catalogue: qt-thm-w-export-exists-isreduced
Convention: the two-dimensional triangulated complex carrying the patterns is the 2-skeleton of the pseudomanifold `K`, whose tetrahedra are what the words reduced and acyclic refer to; the vertices are linearly ordered to give places along the edges. -/
theorem exists_isReduced {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
    (hK : IsPseudomanifold K) (P : ArcPattern K) (hn : P.IsNormal) (hP : P.IsAcyclic) :
    ∃ Q : ArcPattern K, Q.IsNormal ∧ Q.IsReduced ∧ Q.IsAcyclic ∧ Q.weight ≤ P.weight ∧
      (¬ P.IsReduced → Q.weight < P.weight) ∧
        ∀ m : Finset V, ∃ j : ℕ, Q.count m + 2 * j = P.count m :=
  sorry

end Export
