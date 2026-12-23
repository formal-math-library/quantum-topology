import Canon.LanglandsStatement.SatakeTorus.Convolution

/-!
# The commutativity constraint of fusion on the Satake category of a torus

Over the pairs of equal points of a smooth connected curve `X` the fusion product of two equivariant
D-modules `A` and `B` on the affine Grassmannian of a torus is their convolution.  There the exchange
of the factors of the fusion product is an isomorphism of `A ⋆ B` with `B ⋆ A`.

## Main definitions

* `RefinedNotions.TorusDModule.fusionConstraint`: the commutativity constraint given by a curve.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory LanglandsStatement
open StatementNotions.SatakeTorus

namespace RefinedNotions.TorusDModule

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {M : Type u} [AddCommGroup M]
  [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The **commutativity constraint** `A ⋆ B ≅ B ⋆ A` given by fusion over the pairs of points of a
smooth connected curve `X`, for the convolution of equivariant D-modules on the affine Grassmannian
of a torus.  It is formed on the stalks at the rational points, by the exchange of the factors of
their fusion product over `X²`, and carried back to the D-modules.  On `A ⋆ B` itself it takes
`a ⋆ b` to `b ⋆ a`, without a sign, and it is the only isomorphism that does
(`RefinedNotions.SatakeTorus.exists_products`, `RefinedNotions.SatakeTorus.existsUnique_exchange`).

See more: zhu-intro-affine-grassmannians p.74
Convention: the fusion product of `A` and `B` over `X²` is that of their stalks at the rational points, which determine them, as the reduced Grassmannian of a torus is discrete. -/
def fusionConstraint (X : Over (Spec (CommRingCat.of k))) [SmoothOfRelativeDimension 1 X.hom]
    [IsSeparated X.hom] [ConnectedSpace X.left] (A B : TorusDModule k M) :
    letI := convolutionMonoidal k M
    A ⊗ B ≅ B ⊗ A :=
  (dModuleEquivalence k M).inverse.mapIso (LanglandsStatement.fusionConstraint X
    ((dModuleEquivalence k M).functor.obj A) ((dModuleEquivalence k M).functor.obj B))

end RefinedNotions.TorusDModule

end
