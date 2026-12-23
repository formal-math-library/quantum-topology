import Canon.AlgebraicGeometry.Group.Reductive.GeometricSplitting
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# Kottwitz's homomorphism

For a connected reductive group `G` over a field `F` and a discretely valued field `L` over `F`,
Kottwitz's homomorphism sends `G(L)` to the coinvariants `π₁(G)_Γ` of Borovoi's fundamental group.

* `ComplementaryLemmas.InducedTorusHom`: a homomorphism to `G` from the torus `R_{E/L} 𝔾_m`.
* `ComplementaryLemmas.GeometricSplitting.IsKottwitzHom`: the properties that single out Kottwitz's
  homomorphism.
-/

noncomputable section

open CategoryTheory TensorProduct

namespace ComplementaryLemmas

variable {F : Type} [Field F]

/-- A homomorphism `R_{E/L} 𝔾_m → G` of group functors on the algebras over an extension `L` of
`F`, for an extension `E` of `L`: the points of `R_{E/L} 𝔾_m` with values in `R` are the units of
`E ⊗_L R`. -/
structure InducedTorusHom (G : CommAlgCat.{0} F ⥤ GrpCat.{0}) (L E : Type) [Field L] [Algebra F L]
    [Field E] [Algebra L E] where
  /-- The homomorphism on points. -/
  app : ∀ (R : Type) [CommRing R] [Algebra F R] [Algebra L R] [IsScalarTower F L R],
    (E ⊗[L] R)ˣ →* G.obj (.of F R)
  /-- It is natural in `R`. -/
  natural : ∀ (R S : Type) [CommRing R] [Algebra F R] [Algebra L R] [IsScalarTower F L R]
    [CommRing S] [Algebra F S] [Algebra L S] [IsScalarTower F L S] (φ : R →ₐ[L] S)
    (x : (E ⊗[L] R)ˣ), (G.map (CommAlgCat.ofHom (φ.restrictScalars F))).hom (app R x) =
      app S (Units.map (Algebra.TensorProduct.map (AlgHom.id L E) φ : E ⊗[L] R →* E ⊗[L] S) x)

namespace GeometricSplitting

variable {G : CommAlgCat.{0} F ⥤ GrpCat.{0}} {Ω : Type} [Field Ω] [Algebra F Ω] {ι X Y : Type}
  [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]
  (D : GeometricSplitting G Ω ι X Y)

/-- `κ` is **Kottwitz's homomorphism** `G(L) → π₁(G)_Γ`, for the fraction field `L ⊇ F` of a
discrete valuation ring `A`. It is a homomorphism, and its values on the images of induced tori are
as follows. Let `E` be a finite Galois extension of `L` inside `Ω`, and `f : R_{E/L} 𝔾_m → G` a
homomorphism over `L`. Over `Ω` the torus `R_{E/L} 𝔾_m` has a universal cocharacter `μ`, that of the
embedding `E ⊆ Ω`, and `f ∘ μ` is conjugate to a cocharacter `y ∈ X_*(T)`. Then `κ` sends `f x`, for
`x ∈ Eˣ`, to `n [y]`, where `n` is the valuation of the norm of `x` in `L`.

For a connected reductive `G`, and `L` complete with algebraically closed residue field, Kottwitz's
homomorphism has these two properties and no other map has them. Over other residue fields they need
not determine it.

Convention: Kottwitz constructs `κ` from tori and central extensions; here it is described by these two properties. That there is just one such map is proved here only in examples; for `GL₂` it is the valuation of the determinant. -/
structure IsKottwitzHom (A : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {L : Type}
    [Field L] [Algebra A L] [IsFractionRing A L] [Algebra F L] [Algebra L Ω] [IsScalarTower F L Ω]
    (κ : G.obj (.of F L) → D.FundamentalCoinvariants) : Prop where
  /-- `κ` is a homomorphism. -/
  map_mul : ∀ g h, κ (g * h) = κ g + κ h
  /-- The values of `κ` on the images of induced tori. -/
  map_induced : ∀ (E : Type) [Field E] [Algebra L E] [FiniteDimensional L E] [IsGalois L E]
    [Algebra E Ω] [IsScalarTower L E Ω] (f : InducedTorusHom G L E)
    (μ : ∀ (R : Type) [CommRing R] [Algebra L R] [Algebra E R] [IsScalarTower L E R],
      Rˣ →* (E ⊗[L] R)ˣ), AlgebraicTorus.IsUniversalCocharacter μ →
    ∀ y, D.IsConjCocharacter (fun z => f.app Ω (μ Ω z)) y →
    ∀ (x : Eˣ) (ϖ : A) (n : ℤ) (u : Aˣ), Irreducible ϖ →
      Algebra.norm L (x : E) = u • algebraMap A L ϖ ^ n →
        κ (f.app L (Units.map
          ((Algebra.TensorProduct.includeLeft : E →ₐ[L] E ⊗[L] L) : E →* E ⊗[L] L) x)) =
            n • D.split.rootDatum.cocharacterImage D.cocharacterGaloisRep y

end GeometricSplitting

end ComplementaryLemmas
