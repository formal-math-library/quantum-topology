/-
Links of a manifold as subsets: the images of parametrized links.
-/
import Canon.Knot.Basic

/-!
# Links of a manifold, as subsets

A link of a manifold `M` is a compact submanifold of dimension one none of whose components is an
arc: each component is a smoothly embedded closed curve.  Such a subset is a finite disjoint
union of smoothly embedded circles, that is, the image of a parametrized link.

## Main definitions

* `Knot.IsLinkSubset I L`: the subset `L` of the manifold `M` is a link of `M`.
-/

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The subset `L` of the manifold `M` is a *link of `M`*: a compact submanifold of dimension
one none of whose components is an arc, so that every component is a smoothly embedded closed
curve.  This is said through a parametrisation: `L` is the image of a smooth embedding of a
disjoint union of finitely many circles into `M`, that is, of a parametrized link with some
number `n ≥ 0` of components.

See more: charles-marche-multicurves p.4
See more: gukov-a-polynomial p.3
Convention: a compact submanifold of dimension one without arc components is a finite disjoint union of smoothly embedded circles, and the notion asks for a parametrisation of this union; the ambient manifold may have any dimension and any model, the page's case being dimension three; the empty set is the link without components. -/
def IsLinkSubset (I : ModelWithCorners ℝ E H) (L : Set M) : Prop :=
  ∃ (n : ℕ) (K : Link I M n), K.carrier = L

end Knot
