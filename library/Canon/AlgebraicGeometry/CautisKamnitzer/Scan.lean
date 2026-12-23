/-
The decomposition of tangle diagrams into caps, cups and crossings.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Tangle

/-!
# The scan of a tangle diagram

Scanned from the top to the bottom, a tangle diagram is a composite of generators: caps, cups and
four types of crossings, each with its number of strands and its place.

## Main definitions

* `CautisKamnitzer.TangleDiagram.scan`: the generators of a diagram, listed from the top.
-/

namespace CautisKamnitzer

/-- The generator of a layer: `(.inl true, n, i)` for a cap, `(.inl false, n, i)` for a cup and
`(.inr l, n, i)` for a crossing of the type `l`.  Here `n` counts the two strands of the piece and
the straight ones, of which `i` stand before it. -/
def layerGenerator : TangleLayer → (Bool ⊕ Fin 4) × ℕ × ℕ
  | (_, .inl f, _) => f.elim
  | (p, .inr (.inl _), q) => (.inl true, p.length + 2 + q.length, p.length)
  | (p, .inr (.inr (.inl _)), q) => (.inl false, p.length + 2 + q.length, p.length)
  | (p, .inr (.inr (.inr (x, y, over))), q) =>
    (.inr (crossingType x y over), p.length + 2 + q.length, p.length)

/-- **The scan of a tangle diagram** from the top to the bottom, as the list of its generators.
A generator of the strands at the places `i` and `i + 1` among `n` strands is listed as
`(.inl true, n, i)` if it is a cap, as `(.inl false, n, i)` if it is a cup and as `(.inr l, n, i)`
if it is a crossing of the type `l`.  So a cap has `n` ends at the bottom and a cup has `n` ends at
the top.  Reversing all arrows of a generator changes nothing.

See more: cautis-kamnitzer-knot-homology-derived p.15
Convention: places and types count from zero, so these are the source's `g_n^{i+1}`, `f_n^{i+1}` and `t_n^{i+1}(l + 1)`, where `n` is the larger number of ends of the generator. -/
def TangleDiagram.scan {u v : List Bool} (D : TangleDiagram u v) :
    List ((Bool ⊕ Fin 4) × ℕ × ℕ) :=
  (D.1.map layerGenerator).reverse

end CautisKamnitzer
