import Canon.Lemmas.GeometricCanonicalBasis.PullbackExact
import Canon.Lemmas.MicrolocalSheaf.Derived.Plus

/-!
# Inverse images of complexes of `ℓ`-adic sheaves

We define the inverse image of complexes of sheaves of `ℚ̄_ℓ`-modules along a morphism of schemes.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable (ℓ : ℕ) [Fact ℓ.Prime] {X Y : Scheme.{u}} (f : Y ⟶ X)

instance : (AdicSheaf.pullback ℓ f).IsLeftAdjoint :=
  (AdicSheaf.pullbackPushforwardAdjunction ℓ f).isLeftAdjoint

instance : (AdicSheaf.pullback ℓ f).Additive :=
  (AdicSheaf.pullbackPushforwardAdjunction ℓ f).left_adjoint_additive

/-- The inverse image of complexes along a morphism of schemes: the inverse image of sheaves of
`ℚ̄_ℓ`-modules is applied to the terms of a complex. It is an exact functor, since the sheaf `ℚ̄_ℓ`
on `Y` is the inverse image of the one on `X`.

See more: Bhatt and Scholze, The pro-étale topology for schemes, 6.7 -/
noncomputable def AdicComplex.pullback : AdicComplex ℓ X ⥤ AdicComplex ℓ Y :=
  (AdicSheaf.pullback ℓ f).mapDerivedPlus

end ComparisonTheorems.GeometricCanonicalBasis
