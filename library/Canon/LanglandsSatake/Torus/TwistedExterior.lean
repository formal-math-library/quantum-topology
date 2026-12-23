import Canon.LanglandsSatake.Torus.TwistedPoints

/-!
# The twisted exterior product of families of stalks and its push-forward

For families `A`, `B` of vector spaces on the rational points of `Gr_T` the twisted exterior
product on `LT ×^{L⁺T} Gr_T` has the stalk `A_[g] ⊗ B_y` at the class of `(g, y)`, and their
convolution is its push-forward with compact support along the convolution map: the stalk at a
point is the direct sum over the fibre.

## Main definitions

* `LanglandsSatake.Torus.twistedExterior`: the twisted exterior product.
* `LanglandsSatake.Torus.convolution`: convolution of families of stalks.
-/

noncomputable section

set_option maxSynthPendingDepth 4
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory Limits LanglandsStatement

namespace LanglandsSatake.Torus

open scoped Classical

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

variable (k M) in
/-- Families of vector spaces indexed by the rational points of `Gr_T`. -/
abbrev Stalks : Type (u + 1) :=
  GradedObject (TorusGrassmannianPoints k M) (ModuleCat.{u} k)

/-- The twisted exterior product `A ⊠̃ B` on `LT ×^{L⁺T} Gr_T`: the family whose inverse image
on `LT × Gr_T` is `A_[g] ⊗ B_y`.

See more: zhu-intro-affine-grassmannians p.58
Convention: as for the objects of the Satake category of a torus, equivariance is no further datum, so the descent along the arcs is by the identities of stalks. -/
abbrev twistedExterior (A B : Stalks k M) : GradedObject (TwistedPoints k M) (ModuleCat.{u} k) :=
  fun q => A (TwistedPoints.basePoint q) ⊗ B (TwistedPoints.fibrePoint q)

theorem twistedExterior_mk (A B : Stalks k M) (g : Loop k M) (y : TorusGrassmannianPoints k M) :
    twistedExterior A B (TwistedPoints.mk g y) = A (loopClass g) ⊗ B y :=
  rfl

/-- The convolution `A ⋆ B` of two families: the push-forward with compact support of their
twisted exterior product along the convolution map, the direct sum over each fibre.

See more: zhu-intro-affine-grassmannians p.58
Convention: a D-module with finite support is the family of its stalks on rational points, and its direct image along a map of these points is the direct sum of the stalks over each fibre. -/
abbrev convolution (A B : Stalks k M) : Stalks k M :=
  (twistedExterior A B).mapObj TwistedPoints.convolutionMap

end LanglandsSatake.Torus

end
