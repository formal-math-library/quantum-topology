import Canon.Jacobi.Primitive

/-!
# The leg filtration of the primitive space of closed diagrams

The primitive space `P_n` of the space `C` of closed Jacobi diagrams is spanned by the classes of
the connected closed diagrams of degree `n`. The STU relation changes the number of legs of a
diagram, so the number of legs does not grade `P_n`; it filters it: the classes of the connected
closed diagrams of degree `n` with at most `j` legs span a subspace `P_n^j` of `P_n`, and these
subspaces increase with `j`.

## Main definitions

* `Jacobi.primitivePart k n`: the primitive space `P_n`, inside the space of closed diagrams.
* `Jacobi.legFiltration k n`: the leg filtration `j ↦ P_n^j` of `P_n`.
-/

noncomputable section

namespace Jacobi

/-- The primitive space `P_n` of closed diagrams of degree `n`, as a submodule of the space of
closed diagrams over `k`: the span of the classes of the closed diagrams of degree `n` whose
graph, without the Wilson loop, is connected. -/
def primitivePart (k : Type*) [CommRing k] (n : ℕ) : Submodule k (ClosedSpace k) :=
  Submodule.span k {x | ∃ D : TangleDiagram Unit,
    D.graph.Connected ∧ D.degree = n ∧ x = TangleSpace.of k _ D}

/-- The **leg filtration** of the primitive space `P_n` of closed diagrams: the increasing
sequence of subspaces `P_n^j` of `P_n`, where `P_n^j` is spanned by the classes of the connected
closed diagrams of degree `n` with at most `j` legs, a leg being a vertex on the Wilson loop. It
is a filtration and not a grading, because the STU relation does not keep the number of legs.

See more: cdm-vassiliev-book p.138
Convention: `P_n` is `Jacobi.primitivePart`, the span of the classes of the connected closed diagrams of degree `n` in the space of closed diagrams modulo STU, and no coproduct is used; the term `j` is the part of `P_n` that lies in `Jacobi.primitiveFiltration k n j`; the index `j` runs over all natural numbers, the term `0` being zero since a connected diagram has a leg; `k` is any commutative ring. -/
def legFiltration (k : Type*) [CommRing k] (n : ℕ) : ℕ →o Submodule k (primitivePart k n) where
  toFun j := (primitiveFiltration k n j).comap (primitivePart k n).subtype
  monotone' _ _ h := Submodule.comap_mono <| Submodule.span_mono
    fun _ ⟨D, hc, hd, hl, hx⟩ => ⟨D, hc, hd, hl.trans h, hx⟩

end Jacobi
