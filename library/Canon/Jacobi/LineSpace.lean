import Canon.Jacobi.TangleSpace

/-!
# Linear Jacobi diagrams

A linear Jacobi diagram is a Jacobi diagram whose skeleton is one directed line where the usual
kind has an oriented circle: its legs lie one after the other on the line. Modulo the STU
relations the linear diagrams span a space `𝒜ˡ`. Bar-Natan introduces it to prove that the
product of the space `𝒜` of diagrams on a circle is well defined: closing the line into a circle
is an isomorphism from `𝒜ˡ` to `𝒜` (`Jacobi.lineClosure`), and on the line two diagrams are
multiplied by putting one after the other.

## Main definitions

* `Jacobi.LineSpace k`: the space `𝒜ˡ` of linear Jacobi diagrams over `k`.
* `Jacobi.LineSpace.mk`: the class of a formal combination of linear diagrams.
-/

noncomputable section

namespace Jacobi

/-- The space `𝒜ˡ` of **linear Jacobi diagrams** over `k`. A linear diagram, an element of the
collection `𝒟ˡ`, is a Jacobi diagram whose skeleton is one directed line: a uni-trivalent graph
with a cyclic order of the edges at each trivalent vertex, every component of which has a leg,
together with the list of its legs in the order in which they lie on the line. These are the
diagrams `Jacobi.TangleDiagram` with one site, read with that site as a line, and `𝒜ˡ` is their
space `Jacobi.TangleSpace` for a site of kind `interval`: the formal combinations of linear
diagrams modulo the STU relations, in which the two legs that are exchanged follow each other on
the line. Two linear diagrams are the same when a renaming of vertices and legs takes one to the
other and keeps the order of the legs on the line.

See more: bar-natan-vassiliev-invariants p.16
See more: bar-natan-vassiliev-invariants p.16
Convention: the map `φˡ` from `𝒜ˡ` to `𝒜` that closes the line is `Jacobi.lineClosure`; `k` is any commutative ring; the line is the one site, of kind `interval`, its legs listed along its direction; AS and IHX are imposed together with STU, from which they follow. -/
abbrev LineSpace (k : Type*) [CommRing k] : Type _ :=
  TangleSpace k (fun _ : Unit => SiteKind.interval)

/-- The class of a formal combination of linear diagrams in the space `𝒜ˡ`. -/
def LineSpace.mk (k : Type*) [CommRing k] (x : TangleDiagram Unit →₀ k) : LineSpace k :=
  TangleSpace.mk k _ x

end Jacobi
