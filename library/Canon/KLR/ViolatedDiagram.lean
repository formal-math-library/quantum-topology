/-
Violated Stendhal diagrams, after Webster, Knot invariants and higher representation theory, §4.
-/
import Canon.KLR.TensorProductAlgebra

/-!
# Violated Stendhal diagrams

A Stendhal diagram is violated when, at some height, its leftmost strand is black; that black
strand is then called violating. Webster's tensor product algebra `T^λ` is the quotient of the
algebra `T̃^λ` of Stendhal diagrams by the violated ones.

A Stendhal diagram is given here, as for `KLR.StendhalAlgebra.diagramDegree`, by the list of its
pieces from top to bottom, each a generating diagram of `KLR.StendhalAlgebra`: a diagram with
straight strands, a single dot or a single crossing. Each piece has an arrangement of the
strands, a Stendhal triple, along its bottom and along its top.

## Main definitions

* `KLR.StendhalAlgebra.genBottom g`, `KLR.StendhalAlgebra.genTop g`: the Stendhal triples at
  the bottom and at the top of the generating diagram `g`.
* `KLR.StendhalAlgebra.IsViolated D`: the diagram `D` is violated.
-/

universe u

namespace KLR

namespace StendhalAlgebra

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

/-- The Stendhal triple along the bottom of a generating diagram: `s` for the straight diagram
`e(s)`, for a dot on `e(s)` and for a crossing of two black strands of `e(s)`; for a step from
`s` to `t`, the triple `s` for the crossing that leads from `s` to `t` and the triple `t` for
the crossing that leads back. -/
def genBottom : Gen lam ν → StendhalTriple lam ν :=
  Sum.elim id (Sum.elim (fun x => x.2) (Sum.elim (fun x => x.1.2)
    (Sum.elim (fun x => x.1.2.1) (fun x => x.1.2.2))))

/-- The Stendhal triple along the top of a generating diagram: `s` for the straight diagram
`e(s)` and for a dot on `e(s)`; the triple with the two labels exchanged for a crossing of two
black strands of `e(s)`; for a step from `s` to `t`, the triple `t` for the crossing that leads
from `s` to `t` and the triple `s` for the crossing that leads back. -/
def genTop : Gen lam ν → StendhalTriple lam ν :=
  Sum.elim id (Sum.elim (fun x => x.2) (Sum.elim (fun x => x.1.2.swap x.1.1)
    (Sum.elim (fun x => x.1.2.2) (fun x => x.1.2.1))))

/-- The Stendhal diagram `D` is **violated**: at some height its leftmost strand is black. That
black strand, on the left of every other strand on a horizontal line, is a violating strand of
`D`, and `D` is violated when it has a violating strand.

The diagram is the stack of the generating diagrams in the list `D`. Between the bottom and the
top of a generating diagram the order of the strands on a horizontal line changes at most once,
at its crossing, so the leftmost strand is black at some height of `D` exactly when, for some
entry of `D`, the Stendhal triple along its bottom or the one along its top is violated, that
is, has a black strand on the left of every red strand.

See more: webster-knot-invariants-higher-rep p.30
See more: webster-knot-invariants-higher-rep p.30
Convention: a Stendhal diagram is given by the list of its dots and crossings from top to bottom, each a generating diagram of `KLR.StendhalAlgebra`, as for `KLR.StendhalAlgebra.diagramDegree`; a diagram with straight strands is allowed as an entry; the empty list, which has no strands at any height, is not violated; a list whose entries do not fit on top of each other is violated when one of its entries is. -/
def IsViolated (D : List (Gen lam ν)) : Prop :=
  ∃ g ∈ D, (genBottom g).IsViolated ∨ (genTop g).IsViolated

end StendhalAlgebra

end KLR
