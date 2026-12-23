import Canon.Jacobi.SymmetrizationAt

/-!
# The symmetrization map onto a circle component

A colour that carries link relations can be traded for a closed component of the skeleton: the
legs of that colour are placed on an oriented circle in every cyclic order, and the diagrams
obtained are averaged.

## Main definitions

* `Jacobi.circleSymmetrization k y κ κ' hy hy' hκ`: the map `χ_y`, from the diagrams in which
  `y` is a colour with link relations to the diagrams in which `y` is a circle of the skeleton.
-/

noncomputable section

namespace Jacobi

/-- The symmetrization map `χ_y` onto a circle component. The sites are the components of a
compact oriented 1-manifold, the plain colours and the colours with link relations, with kinds
`κ`; the site `y` is a colour with link relations, and in `κ'` it has become an oriented circle
of the skeleton while every other site keeps its kind. The map goes from `TangleSpace k κ` to
`TangleSpace k κ'`, the spaces of diagrams modulo the antisymmetry, IHX and STU relations and
the link relations of the colours that carry them; it is linear and sends the class of a
diagram `D` to the average, over the cyclic orders of the legs of `D` of the colour `y`, of the
class of the diagram with these legs placed on the circle `y` in that order. It is
`Jacobi.symmetrizationAt` at `y`.

See more: bar-natan-le-thurston-wheels p.10
See more: cdm-vassiliev-book p.157
See more: bar-natan-le-thurston-wheels p.10
See more: cdm-vassiliev-book p.157

Convention: the average is taken over all n! linear orders of the n legs; on the circle, orders that differ by a rotation give the same diagram, so each cyclic order is counted n times and this is the average over the cyclic orders. -/
def circleSymmetrization (k : Type*) [Field k] [CharZero k] {S : Type} [DecidableEq S] (y : S)
    (κ κ' : S → SiteKind) (hy : κ y = SiteKind.circledAsterisk) (hy' : κ' y = SiteKind.circle)
    (hκ : ∀ t, t ≠ y → κ' t = κ t) : TangleSpace k κ →ₗ[k] TangleSpace k κ' :=
  symmetrizationAt k y κ κ' (Or.inr ⟨Or.inr hy, hy'⟩) hκ

end Jacobi

end
