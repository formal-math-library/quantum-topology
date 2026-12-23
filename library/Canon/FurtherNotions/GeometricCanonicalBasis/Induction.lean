import Canon.FurtherNotions.GeometricCanonicalBasis.DerivedTensor
import Canon.FurtherNotions.GeometricCanonicalBasis.InverseImage
import Canon.FurtherNotions.GeometricCanonicalBasis.Perverse
import Canon.FurtherNotions.GeometricCanonicalBasis.SequenceMaps
import Canon.FurtherNotions.GeometricCanonicalBasis.ShiftSums

/-!
# Lusztig's induction

Let `T` and `W` be graded vector spaces over the vertices of an oriented graph and `V = W ⊕ T`.
Lusztig's induction makes a complex on the space of representations on `V` out of a complex on the
space of representations on `T` and one on the space of representations on `W`.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {I Ω : Type u} [Finite I] [Finite Ω] {out inn : Ω → I} {k : Type u} [Field k]
  {t w : I → ℕ} {ℓ : ℕ} [Fact ℓ.Prime]

/-- The complex `C` on the space of representations on `V` is induced from the complexes `A` and `B`
on the spaces of representations on `T` and on `W`. In the diagram `E_T × E_W ← E' → E'' → E_V` let
`E'` be the variety of exact sequences `0 → W → V → T → 0` of representations and `E''` the variety
of the representations on `V` with a stable graded subspace of the dimension of `W`. The inverse
image on `E'` of the exterior tensor product of `A` and `B` is the tensor product of the inverse
images of `A` and `B`. It is the inverse image of a semisimple complex `M` on `E''`, and `C` is the
direct image of `M` along the proper map `E'' → E_V`, shifted by the difference of the dimensions of
the fibres of the first two maps.

The source forms `C` for objects `A` and `B` of the categories `Q` of Lusztig. Here this is a
relation between any complexes, and we ask that `M` be semisimple, as it is for those objects. If
`A` and `B` are constructible, `k` is algebraically closed and `ℓ` is invertible in `k`, then `C` is
determined up to isomorphism.

See more: kashiwara-saito-geometric-crystal p.17 -/
def AdicComplex.IsInduced (A : AdicComplex ℓ (repSpace out inn k t))
    (B : AdicComplex ℓ (repSpace out inn k w)) (C : AdicComplex ℓ (repSpace out inn k (t + w))) :
    Prop :=
  ∃ M : AdicComplex ℓ (flagScheme out inn k (t + w) ![t, w]),
    shiftSums AdicComplex.IsSimplePerverse M ∧
      AdicComplex.IsTensorProduct ((AdicComplex.pullback ℓ (quotMap out inn k t w)).obj A)
        ((AdicComplex.pullback ℓ (subMap out inn k t w)).obj B)
        ((AdicComplex.pullback ℓ (imageMap out inn k t w)).obj M) ∧
      Nonempty (C ≅ ((AdicComplex.pushforward ℓ (flagMap out inn k (t + w) ![t, w])).obj
        M)⟦(inductionShift out inn t w : ℤ)⟧)

end ComparisonTheorems.GeometricCanonicalBasis
