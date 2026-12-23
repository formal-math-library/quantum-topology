/-
Isomorphisms of vertex-oriented trivalent graphs without legs.
-/
import Canon.Jacobi.Diagram
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Isomorphic vertex-oriented graphs

## Main definitions

* `Jacobi.Diagram.IsIsomorphicTo D D'`: an isomorphism of graphs carries `D` to `D'` and keeps the
  cyclic order at every vertex.
-/

namespace Jacobi.Diagram

variable {V W L : Type*}

/-- The graphs `D` and `D'`, with the same legs, are isomorphic as vertex-oriented graphs: a
bijection `f` of the trivalent vertices, together with a rotation `r v` of the three half-edges at
each vertex `v`, carries the edges of `D` to those of `D'`, the legs being fixed.  So the
half-edge in slot `i` of `v` goes to the one in slot `i + r v` of `f v`.

See more: kapranov-rozansky-witten-invariants p.27
Convention: an isomorphism fixes each leg; for graphs without legs this is every isomorphism that keeps the cyclic orders. -/
def IsIsomorphicTo (D : Diagram V L) (D' : Diagram W L) : Prop :=
  ∃ (f : V ≃ W) (r : V → Fin 3), ∀ x,
    D'.pair (Sum.map (fun p : V × Fin 3 => (f p.1, p.2 + r p.1)) id x) =
      Sum.map (fun p : V × Fin 3 => (f p.1, p.2 + r p.1)) id (D.pair x)

end Jacobi.Diagram
