import Canon.AlgebraicGeometry.Spectral.CartierDuality
import Canon.Lemmas.ComplementaryLemmas.EilenbergMacLane.CupProduct

/-!
# Eilenberg–MacLane spaces and the cup product

A `ℤ`-module spectrum `M` is an object of the derived category of abelian groups. It has an
underlying space `Ω^∞M`, and a map from a space `X` to `Ω^∞M` is a morphism from the chains of `X`
to `M`. For an abelian group `A`, placed in degree `d`, this is the Eilenberg–MacLane space
`K(A, d)`, and a map from `X` to it is a class in `Hᵈ(X; A)`. A bilinear map `A × B → D` gives
the cup product `K(A, d) × K(B, e) → K(D, d + e)`.

Spaces are those of `SSet.infinityCategoryOfSpaces`.

## Main definitions

* `AlgebraicGeometry.Spectral.EilenbergMacLaneSpaces.omegaInfinity`, `omegaInfinityMap`: `Ω^∞`.
* `AlgebraicGeometry.Spectral.EilenbergMacLaneSpaces.em`: the space `K(A, d)`.
* `AlgebraicGeometry.Spectral.EilenbergMacLaneSpaces.cup`, `cupPairing`: the cup product, and its
  case for a group and its Pontryagin dual.
-/

universe w

open CategoryTheory Simplicial InfinityCat

noncomputable section

namespace ComplementaryLemmas.EilenbergMacLane

/-- The functor that sends a complex of abelian groups to its space, the simplicial set whose
`k`-simplices are the maps of complexes from the chains of the simplex `Δᵏ`. -/
def kanFunctor : CochainComplex AddCommGrpCat.{0} ℤ ⥤ Kan.{0} where
  obj I := spaceKan I
  map f := ObjectProperty.homMk (space.map f)
  map_id I := ObjectProperty.hom_ext _ (space.map_id I)
  map_comp f g := ObjectProperty.hom_ext _ (space.map_comp f g)

end ComplementaryLemmas.EilenbergMacLane

variable [HasDerivedCategory.{w} AddCommGrpCat.{0}]

/-- The `ℤ`-module spectrum `Σᵈ HA`: the abelian group `A` in cohomological degree `-d`.
See more: hopkins-lurie-ambidexterity, §5.3, construction before Theorem 5.3.6.
Catalogue: ht-con-cup-product-pairing-map-c-k-a-d-x-k-a-n-d-k-qp-zp-n-and-its. -/
def DerivedCategory.eilenbergMacLane (A : AddCommGrpCat.{0}) (d : ℕ) :
    DerivedCategory AddCommGrpCat.{0} :=
  (DerivedCategory.singleFunctor AddCommGrpCat.{0} (-(d : ℤ))).obj A

namespace AlgebraicGeometry.Spectral.EilenbergMacLaneSpaces

variable {M N P : DerivedCategory AddCommGrpCat.{0}}

/-- The space `Ω^∞M` of a `ℤ`-module spectrum `M`. Its `k`-simplices are the maps of complexes from
the chains of the simplex `Δᵏ` to a complex that represents `M`. -/
def omegaInfinity (M : DerivedCategory AddCommGrpCat.{0}) :
    SSet.infinityCategoryOfSpaces.{0} _⦋0⦌ :=
  CoherentNerve.vertexOf (ComplementaryLemmas.EilenbergMacLane.omegaInfinity M)

/-- The map `Ω^∞M → Ω^∞N` of a morphism of `ℤ`-module spectra, in the homotopy category of
spaces. -/
def omegaInfinityMap (f : M ⟶ N) :
    SSet.hoObj (omegaInfinity M) ⟶ SSet.hoObj (omegaInfinity N) :=
  ComplementaryLemmas.EilenbergMacLane.omegaHom f

/-- `Ω^∞` of an identity is the identity. -/
theorem omegaInfinityMap_id (M : DerivedCategory AddCommGrpCat.{0}) :
    omegaInfinityMap (𝟙 M) = 𝟙 _ :=
  ComplementaryLemmas.EilenbergMacLane.omegaHom_id M

/-- `Ω^∞` of a composite is the composite. -/
theorem omegaInfinityMap_comp (f : M ⟶ N) (g : N ⟶ P) :
    omegaInfinityMap (f ≫ g) = omegaInfinityMap f ≫ omegaInfinityMap g :=
  ComplementaryLemmas.EilenbergMacLane.omegaHom_comp f g

/-- The Eilenberg–MacLane space `K(A, d) = Ω^∞ Σᵈ HA` of an abelian group `A`.
See more: hopkins-lurie-ambidexterity, §5.3, construction before Theorem 5.3.6.
Catalogue: ht-con-cup-product-pairing-map-c-k-a-d-x-k-a-n-d-k-qp-zp-n-and-its. -/
def em (A : AddCommGrpCat.{0}) (d : ℕ) : SSet.infinityCategoryOfSpaces.{0} _⦋0⦌ :=
  omegaInfinity (DerivedCategory.eilenbergMacLane A d)

/-- The cup product `K(A, d) × K(B, e) → K(D, d + e)` of a bilinear map `β : A × B → D`, in the
homotopy category of spaces: it sends classes `x ∈ Hᵈ(X; A)` and `y ∈ Hᵉ(X; B)` to `β(x ⌣ y)`. It
is the cup product of the two universal cocycles.
See more: hopkins-lurie-ambidexterity, §5.3, construction before Theorem 5.3.6.
Catalogue: ht-con-cup-product-pairing-map-c-k-a-d-x-k-a-n-d-k-qp-zp-n-and-its. -/
def cup {A B D : AddCommGrpCat.{0}} (β : A →+ B →+ D) (d e : ℕ) :
    SSet.hoObj (SpacesProduct.map.app _ (em A d, em B e)) ⟶ SSet.hoObj (em D (d + e)) :=
  ComplementaryLemmas.EilenbergMacLane.cup β d e

/-- The pairing `K(A, d) × K(A*, n - d) → K(ℚ_p/ℤ_p, n)`, for `d ≤ n`: the cup product of the
evaluation `A × A* → ℚ_p/ℤ_p`, where `A* = Hom(A, ℚ_p/ℤ_p)`. In the source `A` is a finite abelian
`p`-group, and `A*` its Pontryagin dual.
See more: hopkins-lurie-ambidexterity, §5.3, construction before Theorem 5.3.6.
Catalogue: ht-con-cup-product-pairing-map-c-k-a-d-x-k-a-n-d-k-qp-zp-n-and-its. -/
def cupPairing (p : ℕ) [Fact p.Prime] (A : AddCommGrpCat.{0}) {d n : ℕ} (hdn : d ≤ n) :
    SSet.hoObj (SpacesProduct.map.app _
        (em A d, em (AddCommGrpCat.of (A →+ Padic.QuotPadicInt p)) (n - d))) ⟶
      SSet.hoObj (em (AddCommGrpCat.of (Padic.QuotPadicInt p)) n) :=
  cup (AddMonoidHom.id (A →+ Padic.QuotPadicInt p)).flip d (n - d) ≫
    eqToHom (by rw [Nat.add_sub_cancel' hdn])

end AlgebraicGeometry.Spectral.EilenbergMacLaneSpaces
