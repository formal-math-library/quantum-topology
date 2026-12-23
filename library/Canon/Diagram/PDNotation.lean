/-
The planar diagram notation of an oriented link diagram.
-/
import Canon.Diagram.Circle
import Canon.Diagram.Component

/-!
# The planar diagram notation of a link diagram

A computer takes a link diagram as a list of symbols `X[i, j, k, l]`, one for each crossing.  The
edges of the diagram, the arcs between consecutive crossings, are numbered `1, …, n`, the numbers
going up along each component in its direction, and the symbol of a crossing lists the numbers of
the four edges that meet there, counterclockwise, beginning with the edge on which the lower
strand arrives.

## Main definitions

* `Diagram.PD.IsPDEncoding D o n X`: the number `n` and the list of symbols `X` are a planar
  diagram notation of the oriented diagram `(D, o)`.
-/

namespace Diagram

namespace PD

/-- The number `n` and the list `X` are a planar diagram notation ("PD") of the oriented link
diagram `(D, o)`.

The edges of the diagram are numbered by `ℓ` with the numbers `1, …, n`, each used once.  Along
every component, followed in its direction, the numbers go up by one from each edge to the next,
except once: from the edge with the greatest number of the component the traversal comes back to
the edge with the least.  So every component gets an interval of numbers of its own.  In the
code, a strand that leaves a crossing at the dart `d` runs along its edge to the dart `D.edge d`
and leaves the next crossing at the opposite dart, where the next edge begins.

Every crossing `c` gives the symbol `X[i, j, k, l]`: `i` is the number of the edge on which the
lower strand arrives at `c`, at the dart `(c, p c)`, and `j`, `k`, `l` are the numbers of the
edges at the next three darts counterclockwise.  The list `X` holds the symbols of the crossings,
in the order of the crossings of the code.

See more: bar-natan-khovanov-2002 p.16
See more: bar-natan-khovanov-2002 p.17
See more: bar-natan-khovanov-2002 p.16
Convention: `o.out d` holds where a strand leaves its crossing at the dart `d`, and `D.isOver` on the upper strand; the darts `(c, p)`, `(c, p + 1)`, … follow counterclockwise; `n` stands for the list `1, …, n`; a component without crossings is one edge, with a number that is in no symbol. -/
def IsPDEncoding (D : PD) (o : D.Orientation) (n : ℕ) (X : List (ℕ × ℕ × ℕ × ℕ)) : Prop :=
  ∃ ℓ : D.Edge → ℕ,
    Function.Injective ℓ ∧ Set.range ℓ = Set.Icc 1 n ∧
    (∀ d : D.Dart, o.out d = true →
      ℓ (D.edgeOf (D.opp (D.edge d))) = ℓ (D.edgeOf d) + 1 ∨
        ∀ d' : D.Dart, D.componentOf d' = D.componentOf d →
          ℓ (D.edgeOf (D.opp (D.edge d))) ≤ ℓ (D.edgeOf d') ∧
            ℓ (D.edgeOf d') ≤ ℓ (D.edgeOf d)) ∧
    ∃ p : D.Crossing → ZMod 4,
      (∀ c, D.isOver (c, p c) = false ∧ o.out (c, p c) = false) ∧
        X = List.ofFn fun c : D.Crossing =>
          (ℓ (D.edgeOf (c, p c)), ℓ (D.edgeOf (c, p c + 1)), ℓ (D.edgeOf (c, p c + 2)),
            ℓ (D.edgeOf (c, p c + 3)))

end PD

end Diagram
