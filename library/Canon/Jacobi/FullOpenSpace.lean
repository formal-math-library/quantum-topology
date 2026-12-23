import Canon.Jacobi.Operations
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Span.Basic

/-!
# The space of all open Jacobi diagrams

Bar-Natan, Le and Thurston call every vertex-oriented uni-trivalent graph an open Jacobi diagram:
its connected components need not have a univalent vertex. The space spanned by these diagrams,
with all legs carrying the same label, modulo the relations AS and IHX is the space
`Jacobi.FullOpenSpace`. It contains the classes of the trivalent graphs without legs, which the
space `Jacobi.OpenSpace` of the diagrams with a leg on every component does not.

## Main definitions

* `Jacobi.FullOpenSpace R`: the space of all open Jacobi diagrams over `R`.
* `Jacobi.FullOpenSpace.of R n m D`: the class of a graph with `n` trivalent vertices and `m`
  legs.

The universal property and the classes of graphs on arbitrary finite sets are in
`Canon.Jacobi.FullOpenLift`.
-/

noncomputable section

namespace Jacobi

open Finsupp

namespace FullOpenSpace

/-- The generators of the space of open diagrams: one for each graph on the standard sets
`Fin n` of trivalent vertices and `Fin m` of legs. -/
abbrev Gen : Type := Σ (n m : ℕ), Diagram (Fin n) (Fin m)

variable (R : Type*) [CommRing R]

/-- The relations imposed on formal combinations of open diagrams: renaming the trivalent
vertices and the legs changes nothing; exchanging two half-edges at one trivalent vertex changes
the sign (AS); and IHX, for an edge that joins slot `0` of `v` to slot `0` of a different vertex
`w`: `D = (D with (v,2), (w,1) exchanged) + (D with (v,2), (w,2) exchanged)`. -/
def relators : Set (Gen →₀ R) :=
  {x | ∃ (n m : ℕ) (D : Diagram (Fin n) (Fin m)) (f : Equiv.Perm (Fin n))
      (g : Equiv.Perm (Fin m)),
      x = single ⟨n, m, (D.relabel f).relabelLegs g⟩ 1 - single ⟨n, m, D⟩ 1} ∪
  {x | ∃ (n m : ℕ) (D : Diagram (Fin n) (Fin m)) (v : Fin n) (i j : Fin 3), i ≠ j ∧
      x = single ⟨n, m, D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))⟩ 1
        + single ⟨n, m, D⟩ 1} ∪
  {x | ∃ (n m : ℕ) (D : Diagram (Fin n) (Fin m)) (v w : Fin n), v ≠ w ∧
      D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0) ∧
      x = single ⟨n, m, D⟩ 1
        - single ⟨n, m, D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))⟩ 1
        - single ⟨n, m, D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))⟩ 1}

end FullOpenSpace

/-- The space of all open Jacobi diagrams over `R`: the formal `R`-linear combinations of finite
vertex-oriented uni-trivalent graphs modulo the renaming of the trivalent vertices and of the
univalent vertices (the legs, which all carry one and the same label), the antisymmetry relation
AS and the relation IHX. A connected component of a graph need not have a leg: the trivalent
graphs without legs, and the unions of such a graph with any diagram, have classes in this
space. The graphs are taken on the vertex sets `Fin n` and the leg sets `Fin m`; a rotation of
the three half-edges of a vertex is a composite of two exchanges, so isomorphic vertex-oriented
graphs have the same class.

See more: bar-natan-le-thurston-wheels p.8
Convention: the space before completion, for one asterisk and no skeleton, so there is no STU relation. IHX is imposed at an edge from slot 0 of v to slot 0 of another vertex w: D = D(slot 2 of v ↔ slot 1 of w) + D(slot 2 of v ↔ slot 2 of w); with AS this is I = H − X. Any commutative ring. -/
def FullOpenSpace (R : Type*) [CommRing R] : Type _ :=
  (FullOpenSpace.Gen →₀ R) ⧸ Submodule.span R (FullOpenSpace.relators R)
deriving AddCommGroup, Module R

namespace FullOpenSpace

variable (R : Type*) [CommRing R]

/-- The quotient map from formal combinations of open diagrams. -/
def mk : (Gen →₀ R) →ₗ[R] FullOpenSpace R := Submodule.mkQ _

/-- The class of an open diagram on standard sets of vertices and legs. -/
def of (n m : ℕ) (D : Diagram (Fin n) (Fin m)) : FullOpenSpace R := mk R (single ⟨n, m, D⟩ 1)

end FullOpenSpace

end Jacobi

end
