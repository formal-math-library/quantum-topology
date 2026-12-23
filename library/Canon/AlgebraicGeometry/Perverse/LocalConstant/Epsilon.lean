import Canon.AlgebraicGeometry.Perverse.LocalConstant
import Canon.NumberTheory.LocalField.HenselianTrait

universe u

open Module IsLocalRing
noncomputable section

namespace IsDiscreteValuationRing.LocalReciprocityMap

variable {R K Ks : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] [Field Ks] [Algebra K Ks] [Algebra R Ks]
  [IsScalarTower R K Ks] [IsSepClosure K Ks] [IsAdicComplete (maximalIdeal R) R]
  [Finite (ResidueField R)] {E : Type u} [Field E]

/-- `det(V) : K^× → E^×`, the character `det V : G_K → E^×` seen on `K^×` through the local
reciprocity map: `x ↦ det(V)(σ)` for any `σ ∈ G_K` lifting `i_K(x) ∈ G_K^ab`. Well defined as
`det V` kills the closure of the commutator subgroup (`hV`; automatic for `V` continuous).
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.6.1.1).
Catalogue: rt-def-local-determinant-invariant-delta. -/
def detCharacter (i : LocalReciprocityMap R K Ks) (V : FDRep E (Field.absoluteGaloisGroupOf K Ks))
    (hV : ∀ g ∈ (commutator (Field.absoluteGaloisGroupOf K Ks)).topologicalClosure,
      LinearMap.det (V.ρ g) = 1) : Kˣ →* Eˣ :=
  (QuotientGroup.lift _ (LinearMap.det.comp V.ρ).toHomUnits fun g hg =>
    MonoidHom.mem_ker.2 (Units.ext (hV g hg))).comp i.toMonoidHom

/-- The determinant `δ(V) = (-1)^{r(V)} det(V)(π) ∈ E^×`, `r(V) = dim V`, `π` the fixed
uniformiser of `T` (seen in `K^×`), `det(V)` a character of `K^×` through `i_K`. For `V = 0`,
`δ(V) = 1`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.6.1.1).
Catalogue: rt-def-local-determinant-invariant-delta. -/
def localDeterminant (i : LocalReciprocityMap R K Ks)
    (V : FDRep E (Field.absoluteGaloisGroupOf K Ks))
    (hV : ∀ g ∈ (commutator (Field.absoluteGaloisGroupOf K Ks)).topologicalClosure,
      LinearMap.det (V.ρ g) = 1) (π : R) (hπ : Irreducible π) : Eˣ :=
  (-1) ^ finrank E V * i.detCharacter V hV
    (Units.mk0 (algebraMap R K π) ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hπ.ne_zero))

/-- The sign `σ(V) = det(V)(-1) ∈ {±1} ⊆ E^×`, `det(V)` a character of `K^×` through `i_K`.
It does not depend on `π`. For `V = 0`, `σ(V) = 1`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.6.1.2).
Catalogue: rt-def-local-sign-invariant-sigma. -/
def localSign (i : LocalReciprocityMap R K Ks) (V : FDRep E (Field.absoluteGaloisGroupOf K Ks))
    (hV : ∀ g ∈ (commutator (Field.absoluteGaloisGroupOf K Ks)).topologicalClosure,
      LinearMap.det (V.ρ g) = 1) : Eˣ :=
  i.detCharacter V hV (-1)

end IsDiscreteValuationRing.LocalReciprocityMap

namespace LocalGaloisGroup

variable {𝒢 : LocalGaloisGroup.{u}} {E : Type u} [Field E] [TopologicalSpace E] {R Kt : Type u}
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
  [Finite (IsLocalRing.ResidueField R)] [CharP R 𝒢.p] [Field Kt] [Algebra R Kt]
  [IsFractionRing R Kt]

/-- The constant `ε₀(V) = ε₀(T, V, dπ) = ε(T, j_! V, dπ) ∈ E^×`: Deligne's modified local
constant of `V` at the differential `ω = dπ` of the fixed uniformiser `π` of `T`, given the local
constant `ε` on triplets `(T, K, ω)` (Laumon (3.1.5.4)). `dπ ≠ 0` in `Ω¹_{K_t}` (`π` is not a
`p`-th power, so it belongs to a `p`-basis of `K_t`) is the hypothesis `hω`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.6.1.3).
Catalogue: rt-def-langlands-deligne-local-constant. -/
def localConstantZeroOfUniformizer (ε : 𝒢.Triplet R Kt E → Eˣ) (V : FDRep E 𝒢.G)
    (hE : (𝒢.p : E) ≠ 0) (hV : 𝒢.IsSmoothOnWildInertia (MonoidHom.id _) V.ρ)
    (hc : Representation.IsContinuousLinear V.ρ) (π : R) (hπ : Irreducible π)
    (hω : KaehlerDifferential.D ℤ Kt (algebraMap R Kt π) ≠ 0) : Eˣ :=
  localConstantZero ε V hE hV hc _ hω ⟨π, hπ, Submodule.subset_span rfl⟩

end LocalGaloisGroup
