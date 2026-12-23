/-
Finite type invariants of null-type of knots in oriented 3-manifolds.
-/
import Canon.Clasper.NullMove

/-!
# Finite type invariants of null-type

A null clasper for a knot `K` in a 3-manifold `M` is a clasper in the complement of `K` whose leaves
are null-homologous there.  Each component of it has a node, so that the claspers without nodes, two
leaves joined by an edge, are excluded.  Surgery on it changes the knot together with the manifold.
These surgeries give rise to finite type invariants in the usual way: an invariant of pairs `(M, K)`
has null-type `N` when it vanishes on the alternating sums of the results of surgery on `N + 1`
disjoint null claspers.  For `N = 0` these are the invariants which no surgery on a null clasper
changes.

The pairs are given by a family: a knot `K x` in an oriented 3-manifold `M x` for every index `x`.
All pairs of an integral homology sphere and a knot form such a family, and so do the knots in the
3-sphere.

## Main definitions

* `StatementNotions.IsNullType o K N f`: the function `f` of the pairs `(M x, K x)` is a finite type
  invariant of null-type `N`.
-/

open scoped Manifold ContDiff

namespace StatementNotions

/-- Let `K x` be a knot in the oriented 3-manifold `(M x, o x)`, for every index `x`.  The function
`f` of these pairs, with values in a commutative group, is a **finite type invariant of null-type
`N`**: it vanishes on the alternating sum `∑ I, (-1) ^ |I| (M x, K x)_I` of every family `G` of
`N + 1` disjoint null claspers for a knot `K x` of the family.  Here `I` runs through the subsets of
`{0, …, N}`, and `(M x, K x)_I` is the pair obtained from `(M x, K x)` by simultaneous surgery on
the claspers `G i` with `i` in `I`; it is the pair with the index `y I`.  A null clasper has a node
in each of its components, as in the first source; the null Y-graphs, which the second one takes,
are those with one node and three leaves.

See more: garoufalidis-rozansky-loop-expansion-kontsevich p.5 ; ohtsuki-problems-invariants p.44 ; ohtsuki-problems-invariants p.40
Convention: the pairs form any family, the source's being all knots in integral homology spheres, where Y-graphs alone give the same notion; a clasper has a node in each component (no I-moves); a set of claspers counts if its surgeries all give pairs of the family, up to oriented diffeomorphism and isotopy. -/
def IsNullType {ι V : Type*} [AddCommGroup V] {M : ι → Type*} [∀ x, TopologicalSpace (M x)]
    [∀ x, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M x)] [∀ x, IsManifold (𝓡 3) ∞ (M x)]
    (o : ∀ x, Manifold.Orientation (𝓡 3) (M x)) (K : ∀ x, Knot.Link (𝓡 3) (M x) 1) (N : ℕ)
    (f : ι → V) : Prop :=
  ∀ (x : ι) (G : Fin (N + 1) → Clasper.GraphClasper (o x) (K x).carrier)
    (y : Finset (Fin (N + 1)) → ι),
    (∀ i, (G i).IsNullClasper (K x)) →
    Pairwise (fun i j => Disjoint (G i).carrier (G j).carrier) →
    (∀ I, Clasper.IsNullSurgeryResult (K x) G I (o (y I)) (K (y I))) →
    ∑ I : Finset (Fin (N + 1)), (-1 : ℤ) ^ I.card • f (y I) = 0

end StatementNotions
