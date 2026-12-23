import Canon.Jacobi.OpenDiagram

/-!
# The degree of an open Jacobi diagram

Half the number of vertices of an open Jacobi diagram, the internal vertices and the legs counted
together.
-/

namespace Jacobi

namespace OpenDiagram

variable {V L : Type*}

/-- The degree, or order, of an open Jacobi diagram: one half of the number of its vertices,
where the internal vertices and the legs are counted together. Both sets of vertices are finite,
being those of a finite graph, and the number of vertices of an open Jacobi diagram is even, so
the half is a natural number.

See more: cdm-vassiliev-book p.142
See more: cdm-vassiliev-book p.141
See more: cdm-vassiliev-book p.142 ; bar-natan-le-thurston-wheels p.7 -/
noncomputable def degree (D : OpenDiagram V L) : ℕ :=
  haveI : Fintype V := @Fintype.ofFinite V D.finite_vertices
  haveI : Fintype L := @Fintype.ofFinite L D.finite_legs
  (Fintype.card V + Fintype.card L) / 2

end OpenDiagram

end Jacobi
