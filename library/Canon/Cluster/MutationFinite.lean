/-
Mutation classes of exchange matrices, finite mutation type and connected quivers.
-/
import Canon.Cluster.ExchangeMatrix
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Finite.Basic

/-!
# Finite mutation classes

A quiver without loops and oriented 2-cycles on the vertex set `V` is encoded by a skew-symmetric
integer matrix `B` indexed by `V`, with `B i j` arrows from `i` to `j` when this entry is positive.
This file defines its mutation class, mutation-finiteness and connectedness.

## Main definitions

* `Cluster.mutationClass B`: the matrices reached from `B` by finitely many mutations.
* `Cluster.IsMutationFinite B`: this class is finite.
* `Cluster.IsConnectedQuiver B`: the underlying graph of the quiver is connected.
-/

namespace Cluster

variable {V : Type*} [DecidableEq V]

/-- The *mutation class* of a square integer matrix `B`: all the matrices obtained from `B` by a
finite sequence, possibly empty, of mutations at indices of `B`.  The vertices keep their names.

See more: fst-skew-symmetric-cluster p.4
See more: fomin-shapiro-thurston-triangulated-surfaces p.19
Convention: mutations are not followed by relabellings; stated for every square integer matrix, the sources' matrices being skew-symmetrizable. -/
def mutationClass (B : Matrix V V ℤ) : Set (Matrix V V ℤ) :=
  {B' | Relation.ReflTransGen (fun X Y => ∃ k, Y = matrixMutation id X k) B B'}

/-- The square integer matrix `B`, or its quiver, is *mutation-finite*, of finite mutation type:
only finitely many matrices are reached from it by mutations.

See more: fst-skew-symmetric-cluster p.6
See more: fst-skew-symmetric-cluster p.5
Convention: the matrices of the class are counted with the names of their vertices; on a finite vertex set this is finite exactly when there are finitely many up to relabelling. -/
def IsMutationFinite (B : Matrix V V ℤ) : Prop :=
  (mutationClass B).Finite

omit [DecidableEq V] in
/-- The quiver of the matrix `B` is *connected*: the graph on `V` that joins two vertices when
there is an arrow between them, in either direction, is connected.  In particular there is a
vertex.

See more: standard textbooks
Convention: the quiver without vertices is not connected. -/
def IsConnectedQuiver (B : Matrix V V ℤ) : Prop :=
  (SimpleGraph.fromRel fun i j => B i j ≠ 0).Connected

end Cluster
