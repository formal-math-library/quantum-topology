/-
The connected elements of the spaces of Jacobi diagrams.
-/
import Canon.Jacobi.Operations
import Canon.Jacobi.TangleSpace

/-!
# Connected elements of the spaces of Jacobi diagrams

An element of a space of Jacobi diagrams is connected when it is a linear combination of
connected diagrams.  For diagrams on strands these are the primitive elements, and the logarithm
of the Kontsevich integral of a string link is a series of them.

## Main definitions

* `FurtherTheory.connectedPart k κ`: the submodule of the connected elements.
-/

open Jacobi

noncomputable section

namespace FurtherTheory

/-- The **connected elements** of the space of Jacobi diagrams on the sites `S` of kinds `κ`: the
linear combinations of the classes of connected diagrams.  The connected diagrams include the
edge that joins two legs, and not the empty diagram.  For diagrams on strands, over `ℂ`, these are
the primitive elements; on one circle this is `Jacobi.primitiveSpace`.

See more: moffatt-aarhus-integral-mu p.6
Convention: the graph of the diagram alone is connected, the skeleton being no part of it; any commutative ring of coefficients, not only `ℚ`; every component of a diagram has a leg. -/
def connectedPart (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind) :
    Submodule k (TangleSpace k κ) :=
  Submodule.span k {x | ∃ D : TangleDiagram S, D.graph.Connected ∧ x = TangleSpace.of k κ D}

end FurtherTheory

end
