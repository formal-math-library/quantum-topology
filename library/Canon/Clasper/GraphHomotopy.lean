/-
The free abelian group on the homotopy classes of simple strict graph claspers, after Habiro,
Claspers and finite type invariants of links, §8.2.
-/
import Canon.Clasper.GraphDegree
import Canon.Clasper.RelativeHomotopy
import Canon.Lemmas.Clasper.BoxExample

/-!
# The group of homotopy classes of simple strict graph claspers

For a link `γ` and a degree `k`, the simple strict graph claspers of degree `k` for `γ`, which
need not be connected, are taken up to homotopy with respect to `γ`.  The group `G̃_k^h(γ)` is
the free abelian group on the set of their classes.

## Main definitions

* `Clasper.GraphClasper.simpleStrictOfDegree o γ k`: the set of the simple strict graph claspers
  of degree `k` for `γ`.
* `Clasper.GraphClasper.HomotopyClassGroup o γ k`: the group `G̃_k^h(γ)`.
* `Clasper.GraphClasper.HomotopyClassGroup.of G`: the basis element `[G]_h` of a simple strict
  graph clasper `G` of degree `k`.
-/

open scoped Manifold

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

namespace GraphClasper

/-- The set of the simple strict graph claspers of degree `k` for `γ`: the graph claspers for
`γ` that are strict, each of whose disk-leaves meets `γ` in exactly one point, and whose degree,
the least of the degrees of the components, is `k`. -/
def simpleStrictOfDegree (o : Manifold.Orientation I M) (γ : Set M) (k : ℕ) :
    Set (GraphClasper o γ) :=
  {G | G.IsStrict ∧ G.IsSimple ∧ G.strictDegree = k}

/-- The group `G̃_k^h(γ)`: the free abelian group whose basis is the set of the homotopy classes
`[G]_h` of the simple strict graph claspers `G` of degree `k` for the set `γ` (in the source: a
link in a 3-manifold, and `k ≥ 1`).  Such a `G` need not be connected; its degree is the least
of the degrees of its components.  Two of them have the same class when they are homotopic with
respect to `γ` as claspers.  No relation between the basis elements is imposed: none for a
half-twist of an edge, and none for a union of two claspers.

See more: habiro-claspers p.68
See more: habiro-claspers p.67; habiro-claspers p.68
Convention: `M` is oriented, as the 3-manifolds of the source are; classes are those of the equivalence relation that homotopy generates; a clasper that is not connected is a basis element of its own, not the sum of its components; for `k = 0` the basis is the one class of the claspers without constituents. -/
def HomotopyClassGroup (o : Manifold.Orientation I M) (γ : Set M) (k : ℕ) : Type _ :=
  FreeAbelianGroup (Quot fun G G' : simpleStrictOfDegree o γ k =>
    G.1.toBoxedClasper.IsDeformationRel false G'.1.toBoxedClasper)
deriving AddCommGroup

/-- The basis element `[G]_h` of the group `G̃_k^h(γ)`: the class of the simple strict graph
clasper `G` of degree `k`. -/
def HomotopyClassGroup.of {o : Manifold.Orientation I M} {γ : Set M} {k : ℕ}
    (G : simpleStrictOfDegree o γ k) : HomotopyClassGroup o γ k :=
  FreeAbelianGroup.of (Quot.mk _ G)

end GraphClasper

end Clasper

end
