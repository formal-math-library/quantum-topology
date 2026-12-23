import Canon.Jacobi.Algebra
import Canon.Jacobi.MixedSpace

/-!
# The actions of closed and of open diagrams on the spaces of mixed diagrams

The space `C(x_1, …, x_n | y_1, …, y_m)` of mixed Jacobi diagrams need not carry a product, but
for each component `x_i` of its skeleton the algebra `C(x_i)` of closed diagrams acts on it by
connected sum along `x_i`, and for each label `y_j` the algebra `B(y_j)` of open diagrams acts
on it by disjoint union.

## Main definitions

* `Jacobi.MixedSpace.action k closed Y s`: the action on the space of mixed diagrams of the
  algebra of diagrams at the site `s`: the action `#` of the closed diagrams by connected sum
  along a component of the skeleton, the action `∪` of the open diagrams by disjoint union at a
  label.
-/

noncomputable section

namespace Jacobi

namespace MixedSpace

open TangleSpace

/-- A component of the skeleton of a space of mixed diagrams is an interval or a circle. -/
theorem mixedKinds_inl {X : Type} (closed : X → Bool) (Y : Type) (x : X) :
    mixedKinds closed Y (Sum.inl x) = SiteKind.interval ∨
      mixedKinds closed Y (Sum.inl x) = SiteKind.circle := by
  cases h : closed x <;> simp [mixedKinds, h]

/-- The algebra of diagrams at a site of a space of mixed diagrams: the closed diagrams at a
component of the skeleton, the open diagrams at a label. -/
abbrev SiteAlgebra (k : Type*) [CommRing k] {X : Type} (Y : Type) : X ⊕ Y → Type _
  | Sum.inl _ => ClosedSpace k
  | Sum.inr _ => OpenSpace k

variable (k : Type*) [CommRing k] [Invertible (2 : k)] {X : Type} [DecidableEq X]
  (closed : X → Bool) (Y : Type) [DecidableEq Y]

/-- The ring of diagrams at a site: the closed diagrams under connected sum at a component of
the skeleton, the open diagrams under disjoint union at a label. -/
instance SiteAlgebra.instCommRing : (s : X ⊕ Y) → CommRing (SiteAlgebra k Y s)
  | Sum.inl _ => ClosedSpace.instCommRing k
  | Sum.inr _ => OpenSpace.instCommRing k

/-- The ring of diagrams at a site is an algebra over the ground ring. -/
instance SiteAlgebra.instAlgebra : (s : X ⊕ Y) → Algebra k (SiteAlgebra k Y s)
  | Sum.inl _ => ClosedSpace.instAlgebra k
  | Sum.inr _ => OpenSpace.instAlgebra k

/-- The action `#` of the closed diagrams along a component `x` of the skeleton: the class of a
closed diagram `D` sends the class of a mixed diagram `E` to the class `D # E` of the diagram
whose graph is the disjoint union of the two graphs, the Wilson loop of `D` being cut at a
point and inserted into the component `x` of `E`. -/
def skeletonAction (x : X) : ClosedSpace k →ₐ[k] Module.End k (MixedSpace k closed Y) :=
  AlgHom.ofLinearMap
    (connSum k (mixedKinds closed Y) (Sum.inl x) (mixedKinds_inl closed Y x))
    (LinearMap.ext fun v => connSum_empty_left k _ _ _ v)
    fun a b => LinearMap.ext fun v => connSum_connSum k _ _ _ a b v

/-- The action `∪` of the open diagrams at a label `y`: the class of an open diagram `D` sends
the class of a mixed diagram `E` to the class `D ∪ E` of the diagram whose graph is the
disjoint union of the two graphs, the legs of `D` being added to the legs of label `y`. -/
def labelAction (y : Y) : OpenSpace k →ₐ[k] Module.End k (MixedSpace k closed Y) :=
  AlgHom.ofLinearMap
    (union k (mixedKinds closed Y) (Sum.inr y) (Or.inr rfl))
    (LinearMap.ext fun v => union_empty_left k _ _ _ v)
    fun a b => LinearMap.ext fun v => union_union k _ _ _ a b v

/-- **The actions of `C(x_i)` and of `B(y_j)` on `C(x_1, …, x_n | y_1, …, y_m)`.** Every site of
the space of mixed Jacobi diagrams has its algebra of diagrams, and this algebra acts on the
space. At a component `x` of the skeleton it is the algebra of closed diagrams, whose product
is the connected sum, and it acts by connected sum along `x`, written `#`: a closed diagram is
cut at a point of its Wilson loop and inserted into the component `x` of a mixed diagram. At a
label `y` it is the algebra of open diagrams, whose product is the disjoint union, and it acts
by disjoint union, written `∪`: the legs of an open diagram are added to the legs of label `y`
of a mixed diagram. Each action is a homomorphism of algebras into the linear endomorphisms of
the space of mixed diagrams: a product acts as the composition and the unit as the identity.
For one circle and no labels the action `#` is the product of the algebra `C`. Along an
interval the same algebra acts: closing the line, `Jacobi.lineClosure`, is a bijection from the
diagrams on an interval onto the closed diagrams and takes their product to the connected sum.
The ground ring `k` is a commutative ring in which 2 is invertible, as for the products `#` and
`∪` themselves.

See more: cdm-vassiliev-book p.159
See more: cdm-vassiliev-book p.160
See more: cdm-vassiliev-book p.159

Convention: one family over sites: at a component `x` the algebra `C(x)` is that of one circle, also for an interval `x` by the bijection `Jacobi.lineClosure`, acting by `#`; at a label `y`, `B` of one colour, acting by `∪`; two-sided by commutativity; the ground ring is any commutative ring with 2 invertible. -/
def action : (s : X ⊕ Y) → SiteAlgebra k Y s →ₐ[k] Module.End k (MixedSpace k closed Y)
  | Sum.inl x => skeletonAction k closed Y x
  | Sum.inr y => labelAction k closed Y y

end MixedSpace

end Jacobi
