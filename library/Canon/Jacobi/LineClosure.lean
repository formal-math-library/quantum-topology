import Canon.Jacobi.LineSpace
import Canon.Jacobi.Stack

/-!
# The closing of the line

Closing the directed line of a linear Jacobi diagram into a circle turns it into a diagram on the
Wilson loop. This gives a linear map `φˡ : 𝒜ˡ → 𝒜` from the space of linear diagrams to the space
of closed diagrams. Bar-Natan uses it to prove that the product of `𝒜` is well defined: the map
is onto, and it is one to one because a linear diagram does not change in `𝒜ˡ` when its first leg
is moved to the end of the line.

## Main definition

* `Jacobi.lineClosure k`: the map `φˡ : 𝒜ˡ → 𝒜` that closes the line into a circle.
-/

noncomputable section

namespace Jacobi

/-- The map `φˡ : 𝒜ˡ → 𝒜` that **closes the line into a circle**, from the space
`Jacobi.LineSpace` of linear Jacobi diagrams over `k` to the space `Jacobi.ClosedSpace` of the
diagrams on an oriented circle. It sends the class of a linear diagram to the class of the
diagram on the circle with the same graph and the same list of legs, which now lie in this cyclic
order around the circle.

See more: bar-natan-vassiliev-invariants p.16
Convention: `k` is any commutative ring; the legs of a linear diagram are listed along the direction of the line, and on the circle this list counts up to rotation. -/
def lineClosure (k : Type*) [CommRing k] : LineSpace k →ₗ[k] ClosedSpace k :=
  TangleSpace.join k (fun _ : Unit => SiteKind.interval) (fun _ : Unit => SiteKind.circle)
    (fun _ => [()]) isJoining_closure

end Jacobi
