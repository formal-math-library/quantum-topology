import Canon.Jacobi.SymmetrizationAt

/-!
# The symmetrization map onto an interval component

A plain label of free legs of a Jacobi diagram can be traded for a new component of the
skeleton, an oriented interval: the legs that carry the label are glued to the interval in every
order, and the diagrams obtained are averaged.

## Main definition

* `Jacobi.strandSymmetrization k κ x hx`: the map `χ_x`, from the diagrams in which `x` is a
  plain label to the diagrams in which `x` is an oriented interval of the skeleton.
-/

noncomputable section

namespace Jacobi

/-- The symmetrization map `χ_x` onto an interval component. The sites `S` are the components of
a compact oriented 1-manifold and the labels of free legs, with kinds `κ`; the site `x` is a
plain label, an asterisk, and in the target it has become an oriented interval of the skeleton,
while every other site keeps its kind. The map goes from `TangleSpace k κ` to
`TangleSpace k (Function.update κ x SiteKind.interval)`, the spaces of Jacobi diagrams modulo
the antisymmetry, IHX and STU relations; it is linear and sends the class of a diagram `D` with
`n` legs labelled `x` to `1 / n!` times the sum, over the `n!` orderings of these legs, of the
class of the diagram in which they are glued to the interval `x` in that order along its
orientation, the rest of `D` being kept. It is `Jacobi.symmetrizationAt` at `x`.

See more: bar-natan-le-thurston-wheels p.9
See more: bar-natan-le-thurston-wheels p.9

Convention: the ground field has characteristic zero, as in the source; the other sites may also be labels with link relations (circled asterisks), which the family of the source does not contain, and the spaces then carry these link relations as well. -/
def strandSymmetrization (k : Type*) [Field k] [CharZero k] {S : Type} [DecidableEq S]
    (κ : S → SiteKind) (x : S) (hx : κ x = SiteKind.asterisk) :
    TangleSpace k κ →ₗ[k] TangleSpace k (Function.update κ x SiteKind.interval) :=
  symmetrizationAt k x κ (Function.update κ x SiteKind.interval)
    (Or.inl ⟨hx, Function.update_self x SiteKind.interval κ⟩)
    (fun _ ht => Function.update_of_ne ht SiteKind.interval κ)

end Jacobi

end
