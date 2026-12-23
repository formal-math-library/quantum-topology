/-
Finite type invariants of knots for surgery on null Y-graphs.
-/
import Canon.Clasper.NullMove

/-!
# Finite type invariants for surgery on null Y-graphs

A null Y-graph for a knot `K` in an oriented 3-manifold `M` is a Y-shaped clasper in the complement
of `K` whose three leaves are null-homologous there.  Surgery on it, the null move or loop move,
changes the knot together with the manifold.  These moves give rise to finite type invariants in the
usual way: an invariant of pairs `(M, K)` has null-type `N` when it vanishes on the alternating sums
of the results of surgery on `N + 1` disjoint null Y-graphs.  For `N = 0` these are the invariants
which no null move changes.

The pairs are given by a family: a knot `K x` in an oriented 3-manifold `M x` for every index `x`.
All pairs of an integral homology sphere and a knot form such a family, and so do the knots in the
3-sphere.

## Main definitions

* `FurtherNotions.IsNullYGraph K G`: the clasper `G` is a null Y-graph for the knot `K`.
* `FurtherNotions.IsLoopFiniteType o K N f`: the function `f` of the pairs `(M x, K x)` is a finite type
  invariant of null-type `N`.
-/

open scoped Manifold ContDiff

namespace FurtherNotions

/-- The clasper `G` in the complement of the knot `K` of the oriented 3-manifold `(M, o)` is a
**null Y-graph** for `K`: it is a Y-graph, one node joined by three edges to three leaves, and each
of its leaves is null-homologous in the complement of `K`.  In an integral homology sphere this says
that the leaves have linking number zero with `K` (`FurtherNotions.isNullYGraph_iff_isLinkingNumber`).
Surgery on it is a loop move, or null move.

See more: ohtsuki-problems-invariants p.44
Convention: linking number zero is read as null-homologous in the complement of the knot, the same in the source's integral homology spheres; `M` is any oriented 3-manifold. -/
def IsNullYGraph {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (K : Knot.Link (𝓡 3) M 1)
    (G : Clasper.GraphClasper o K.carrier) : Prop :=
  G.IsYGraph ∧ G.IsNullClasper K

/-- Let `K x` be a knot in the oriented 3-manifold `(M x, o x)`, for every index `x`.  The function
`f` of these pairs, with values in a commutative group, is a **finite type invariant of null-type
`N`**, also called of loop-degree `N`: it vanishes on the alternating sum
`∑ I, (-1) ^ |I| (M x, K x)_I` of every family `G` of `N + 1` disjoint null Y-graphs for a knot `K x`
of the family.  With values in a module this says, as in the source, that the linear extension of
`f` vanishes on the step `N + 1` of the filtration by null-surgery
(`FurtherNotions.isLoopFiniteType_iff_nullFiltration`).  Here `I` runs through the subsets of
`{0, …, N}`, and `(M x, K x)_I` is the pair obtained from `(M x, K x)` by simultaneous surgery on the
Y-graphs `G i` with `i` in `I`; it is the pair with the index `y I`.

See more: ohtsuki-problems-invariants p.44 ; ohtsuki-problems-invariants p.40
Convention: the pairs form any family, the source's being all knots in integral homology spheres; values lie in any commutative group; a set of Y-graphs counts if its surgeries all give pairs of the family, up to oriented diffeomorphism and isotopy. -/
def IsLoopFiniteType {ι V : Type*} [AddCommGroup V] {M : ι → Type*} [∀ x, TopologicalSpace (M x)]
    [∀ x, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M x)] [∀ x, IsManifold (𝓡 3) ∞ (M x)]
    (o : ∀ x, Manifold.Orientation (𝓡 3) (M x)) (K : ∀ x, Knot.Link (𝓡 3) (M x) 1) (N : ℕ)
    (f : ι → V) : Prop :=
  ∀ (x : ι) (G : Fin (N + 1) → Clasper.GraphClasper (o x) (K x).carrier)
    (y : Finset (Fin (N + 1)) → ι),
    (∀ i, IsNullYGraph (K x) (G i)) →
    Pairwise (fun i j => Disjoint (G i).carrier (G j).carrier) →
    (∀ I, Clasper.IsNullSurgeryResult (K x) G I (o (y I)) (K (y I))) →
    ∑ I : Finset (Fin (N + 1)), (-1 : ℤ) ^ I.card • f (y I) = 0

end FurtherNotions
