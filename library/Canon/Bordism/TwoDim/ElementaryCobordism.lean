/-
The elementary two-dimensional cobordisms.
-/
import Canon.Bordism.Monoidal
import Canon.Bordism.TwoDim

/-!
# Elementary two-dimensional cobordisms

The two-dimensional oriented cobordisms between disjoint unions of circles are built from four
pieces: the disc `M₀¹` from the empty manifold to the circle, the disc `M₁⁰` from the circle to
the empty manifold, the pair of pants `M₂¹` from two circles to one and the pair of pants `M₁²`
from one circle to two.  A cobordism is elementary when it is the disjoint union of one of
these pieces with cylinders.

## Main definition

* `BordismB.Hom.IsElementary f`: the morphism `f` of the two-dimensional bordism category is an
  elementary cobordism.
-/

open CategoryTheory MonoidalCategory

namespace BordismB

/-- The morphism `f` of the two-dimensional oriented bordism category is an **elementary
cobordism**: it is the disjoint union of exactly one of the four pieces

* `M₁⁰`, the disc as a cobordism from the circle to the empty manifold (`BordismB.cap`),
* `M₀¹`, the disc as a cobordism from the empty manifold to the circle (`BordismB.disc`),
* `M₁²`, the pair of pants as a cobordism from one circle to two (`BordismB.copants`),
* `M₂¹`, the pair of pants as a cobordism from two circles to one (`BordismB.pants`),

with cylinders, that is, with the identity cobordisms of closed oriented one-dimensional
manifolds, placed on its left and on its right.  The elementary cobordisms form the smallest
class of morphisms which contains the classes of the four pieces and contains, with a morphism
`f`, the disjoint unions `𝟙 P ⊔ f` and `f ⊔ 𝟙 Q` for all closed oriented one-dimensional
manifolds `P` and `Q`.  A closed oriented one-dimensional manifold is a disjoint union of
finitely many circles, so its identity cobordism is a disjoint union of finitely many cylinders
over the circle; for the empty manifold there is none.

See more: sawin-direct-sum-indecomposable-tqft p.7
See more: sawin-direct-sum-indecomposable-tqft p.8
Convention: cobordisms are morphisms, classes of bordisms up to equivalence fixing the ends, so the position of the piece among the cylinders matters and no permutation of the ends is built in. The remaining two of the six named cobordisms, `M₂⁰` (pants then cap) and `M₀²` (disc then reversed pants), are composites of two pieces and are not elementary. -/
inductive Hom.IsElementary : ∀ {X Y : ClosedOrientedManifold 1}, (X ⟶ Y) → Prop
  | cap : Hom.IsElementary (Hom.mk cap)
  | disc : Hom.IsElementary (Hom.mk disc)
  | copants : Hom.IsElementary (Hom.mk copants)
  | pants : Hom.IsElementary (Hom.mk pants)
  | whiskerLeft (P : ClosedOrientedManifold 1) {X Y : ClosedOrientedManifold 1} {f : X ⟶ Y}
      (hf : Hom.IsElementary f) : Hom.IsElementary (P ◁ f)
  | whiskerRight {X Y : ClosedOrientedManifold 1} {f : X ⟶ Y} (hf : Hom.IsElementary f)
      (Q : ClosedOrientedManifold 1) : Hom.IsElementary (f ▷ Q)

end BordismB
