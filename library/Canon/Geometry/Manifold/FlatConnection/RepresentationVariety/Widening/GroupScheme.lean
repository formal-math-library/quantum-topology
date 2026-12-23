import Canon.Geometry.Manifold.FlatConnection.RepresentationVariety
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

namespace GroupSchemeWidening

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj

/-- The multiplicative group `𝔾ₘ = Spec ℤ[T, T⁻¹]` over `Spec ℤ`; it is a group object through
its Hopf algebra `ℤ[T, T⁻¹]`. -/
abbrev multiplicativeGroup : Over (Spec (CommRingCat.of ℤ)) :=
  (Spec (CommRingCat.of (LaurentPolynomial ℤ))).asOver (Spec (CommRingCat.of ℤ))

/-- The representation variety of `π₁(S, x)` in `𝔾ₘ` over `Spec ℤ`, evaluated at any
`Spec ℤ`-scheme `T`, has a point: the trivial representation `π₁(S, x) → 𝔾ₘ(T)`. -/
theorem nonempty_obj (S : Type) [TopologicalSpace S] (x : S)
    (T : (Over (Spec (CommRingCat.of ℤ)))ᵒᵖ) :
    Nonempty ((representationVarietyFunctor S x multiplicativeGroup).obj T) :=
  ⟨(GrpCat.ofHom 1 : GrpCat.of (FundamentalGroup S x) ⟶
    (yonedaGrpObj multiplicativeGroup).obj T)⟩

/-- The sources' standing assumption fails at this instance: the base `Spec ℤ` is not the
spectrum of a field, since `ℤ` is not a field. -/
theorem base_not_isField : ¬ IsField ℤ :=
  Int.not_isField

end GroupSchemeWidening

end
