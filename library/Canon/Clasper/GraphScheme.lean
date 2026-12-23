/-
Graph schemes, after Habiro, Claspers and finite type invariants of links, §8.2.
-/
import Canon.Clasper.Graph

/-!
# Graph schemes

A scheme for a link `γ` in a 3-manifold is a finite family of pairwise disjoint claspers for
`γ`.  It is a graph scheme if every member is a connected graph clasper; a graph scheme is
strict, admissible or simple if every member is.

## Main definitions

* `Clasper.IsGraphScheme strict admissible simple S`: the family `S` of graph claspers is a
  graph scheme, and it is strict, admissible, simple according to which of the three flags
  are set.
-/

open scoped Manifold ContDiff

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- The family `S = {S₁, …, S_l}` of graph claspers for `γ` in the oriented manifold `(M, o)` is
a graph scheme, with the properties named by the flags that are set.  The surfaces of the
members are pairwise disjoint, so that `S` is a scheme, and every member is connected: this
makes `S` a graph scheme, and it is all that `IsGraphScheme false false false S` asks.  If the
flag `strict` is set, every member is moreover a strict graph clasper, and `S` is a strict graph
scheme; likewise every member is admissible if `admissible` is set, and simple if `simple` is
set, and `S` is an admissible, a simple graph scheme.  Several flags ask for several properties
at once.  As for graph claspers (`Clasper.GraphClasper`), `γ` is any subset of `M` and `M`
carries an orientation `o`; the source orients all its 3-manifolds.  A connected surface is
nonempty, so the empty clasper is no member of a graph scheme; the family with `l = 0` is a
graph scheme with all three properties.

See more: habiro-claspers p.67
See more: habiro-claspers p.68; habiro-claspers p.67 ; habiro-claspers p.6
Convention: Boolean flags choose the properties: `IsGraphScheme true false false` is strict graph scheme, `false true false` admissible, `false false true` simple; `γ` is any subset of the oriented manifold `M`; an empty clasper is no member; the empty family is a graph scheme. -/
def IsGraphScheme {o : Manifold.Orientation I M} {γ : Set M} {l : ℕ}
    (strict admissible simple : Bool) (S : Fin l → GraphClasper o γ) : Prop :=
  Pairwise (fun i j => Disjoint (S i).carrier (S j).carrier) ∧
    ∀ i, IsConnected (S i).carrier ∧ (strict → (S i).IsStrict) ∧
      (admissible → (S i).IsAdmissible) ∧ (simple → (S i).IsSimple)

end Clasper
