/-
The framed Homfly polynomial as the coefficient of a link on the empty link.
-/
import Canon.Homfly.ClosedSkein

/-!
# The framed Homfly polynomial on the skein of three-space

The skein of three-space, whose links stand for those of the 3-sphere, is the line of the empty
link, and the framed Homfly polynomial `X` of a framed oriented link is its coefficient there.

* `Homfly.IsFramedHomflyPolynomial x v z X`: the linear form `X` is this coefficient.
-/

noncomputable section

namespace Homfly

open Set

/-- The linear form `X` on the framed Homfly skein of three-space is the framed Homfly polynomial,
extended linearly: every element of the skein is the multiple `X a` of the empty link, and `X` is
`1` on the empty link. On the class of a framed oriented link it is the polynomial of the link.
Such a form exists exactly when the skein is free of rank one on the empty link, and then it is
the only one. For an invertible `z` it exists: it is the form `Homfly.planeValue x v hz`, whose
value on a framed oriented link `L` is `(x v⁻¹) ^ ω(L) P(L)`, where `ω(L)` is the writhe and `P(L)`
the Homfly polynomial of the link without its framing, `1` on the empty link.

See more: aiston-morton-idempotents-hecke p.3
See more: aiston-morton-idempotents-hecke p.4
Convention: links of the 3-sphere are taken in three-space, as plane diagrams with the blackboard framing are; the parameters are any units `x`, `v` and any `z` of a commutative ring, the source having three indeterminates. -/
def IsFramedHomflyPolynomial {R : Type*} [CommRing R] (x v : Rˣ) (z : R)
    (X : ClosedSkein (univ : Set ℂ) x v z →ₗ[R] R) : Prop :=
  X (ClosedSkein.mk x v z (ClosedLink.empty univ)) = 1 ∧
    ∀ a, X a • ClosedSkein.mk x v z (ClosedLink.empty univ) = a

end Homfly
