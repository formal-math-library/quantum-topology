import Canon.Jacobi.TangleDiagram
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Chinese character diagrams

A Chinese character diagram, also called a (closed) Jacobi diagram, is a connected graph made of
one oriented circle and of dashed lines, which meet at oriented trivalent vertices, the internal
vertices, and end on the circle, at the external vertices.

## Main definitions

* `Jacobi.ChineseCharacterDiagram.Drawing m n`: the drawings with `m` internal vertices and `n`
  external vertices, the latter numbered along the circle.
* `Jacobi.ChineseCharacterDiagram.Drawing.Same`: two drawings show the same diagram.
* `Jacobi.ChineseCharacterDiagram`: the set of all Chinese character diagrams.
-/

namespace Jacobi

namespace ChineseCharacterDiagram

/-- The drawings of Chinese character diagrams with `m` internal and `n` external vertices. The
external vertices are numbered `0, …, n - 1` in the order in which the oriented circle passes
through them, the first one following the last one; the circle is not recorded otherwise. The
dashed lines form a uni-trivalent graph `G`: its trivalent vertices are the internal vertices,
the three half-edges at `v` being `(v, 0)`, `(v, 1)`, `(v, 2)` in the cyclic order chosen at `v`,
and its univalent vertices are the external vertices, each the end of one dashed line. The graph
made of the circle and the dashed lines is connected: every internal vertex is joined to some
external vertex by a chain of dashed lines. -/
def Drawing (m n : ℕ) : Type :=
  {G : Diagram (Fin m) (Fin n) // ∀ v : Fin m, ∃ l : Fin n, G.Linked (Sum.inl v) (Sum.inr l)}

/-- Two drawings show the same diagram when the dashed lines of the first are carried to those of
the second by a bijection `f` of the internal vertices, a bijection `g` of the external vertices
and a turn `r v` of the three half-edges at each internal vertex `v`, where `g` keeps the cyclic
order along the circle: the external vertex that follows `l` goes to the one that follows
`g l`. -/
def Drawing.Same {m n m' n' : ℕ} (D : Drawing m n) (E : Drawing m' n') : Prop :=
  ∃ (f : Fin m ≃ Fin m') (g : Fin n ≃ Fin n') (r : Fin m → Fin 3),
    (∀ l : Fin n, g (finRotate n l) = finRotate n' (g l)) ∧
    ∀ x : HalfEdge (Fin m) (Fin n),
      E.1.pair (Sum.map (fun p : Fin m × Fin 3 => (f p.1, p.2 + r p.1)) g x)
        = Sum.map (fun p : Fin m × Fin 3 => (f p.1, p.2 + r p.1)) g (D.1.pair x)

end ChineseCharacterDiagram

/-- The set `D^t` of all Chinese character diagrams (Jacobi diagrams on a circle): the connected
graphs made of one oriented circle and of unoriented dashed lines that meet only at trivalent
vertices of two kinds, the internal vertices, where three dashed lines come together and one of
the two cyclic orders of the three arcs leaving the vertex is chosen, and the external vertices,
where a dashed line ends on the circle. A diagram is the class of its drawings
(`Jacobi.ChineseCharacterDiagram.Drawing`): two drawings give the same diagram when they differ
by the names of the internal vertices, by the external vertex from which the numbering along the
circle starts and by the half-edge from which the cyclic order at each internal vertex is listed
(`Jacobi.ChineseCharacterDiagram.Drawing.Same`). The circle without dashed lines is a diagram;
several dashed lines may join the same two vertices, and a dashed line may have both ends at one
internal vertex.

See more: bar-natan-vassiliev-invariants p.6
See more: cdm-vassiliev-book p.127
See more: cdm-vassiliev-book p.128
See more: bar-natan-vassiliev-invariants p.6 ; cdm-vassiliev-book p.127 ; cdm-vassiliev-book p.128
Convention: a diagram is given up to isomorphism, by a drawing with `m` internal vertices named `0, …, m - 1` and `n` external vertices numbered `0, …, n - 1` along the orientation of the circle from any starting point; the orientation of an internal vertex `v` is the cyclic order of its half-edges `(v, 0)`, `(v, 1)`, `(v, 2)`. The arcs of the circle are not edges of the recorded graph: connectedness is asked of the dashed lines together with the circle. -/
def ChineseCharacterDiagram : Type :=
  Quot fun D E : Σ m n : ℕ, ChineseCharacterDiagram.Drawing m n => D.2.2.Same E.2.2

end Jacobi
