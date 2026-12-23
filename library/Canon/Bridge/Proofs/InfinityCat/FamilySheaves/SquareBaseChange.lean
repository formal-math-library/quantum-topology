import Canon.Lemmas.DerivedGeometry.BaseChange.FibreProductExtensions
import Canon.Lemmas.InfinityCat.FamilySheaves.Extensions
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ExchangeFinal

/-!
# Base change of pointwise pushforward of sheaves along any map

Let pushforward of sheaves of a family of modules along `z` be pointwise, and let a cartesian
square over `z` be taken along a left fibration followed by a section of a trivial fibration, as
every map between spaces over the parameters factors.  Then pushforward commutes with pullback
along the composite (Ben-Zvi, Francis and Nadler, Proposition 3.10).

## Main results

* `InfinityCat.FamilySheaves.isExchangeEquivalence_of_factor`: base change.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat.LocalComma InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace InfinityCat.FamilySheaves

variable {M S K L : SSet.{u}} {p : M ⟶ S ⊗ NFin.{u}} [Quasicategory S] [Quasicategory K]
  (hp : IsCoCartesianFamily p) {v : K ⟶ S} {z : L ⟶ K} (hext : HasPointwisePushforward p v z)
  {K₁ L₁ K₂ L₂ : SSet.{u}} [Quasicategory K₁] {g₁ : K₁ ⟶ K} {z₁ : L₁ ⟶ K₁} {a₁ : L₁ ⟶ L}
  (hg : leftFibrations g₁) (hz : IsPullback a₁ z₁ z g₁) (hz₁ : leftFibrations z₁)
  {r : K₁ ⟶ K₂} {i : K₂ ⟶ K₁} (hr : trivialFibrations r) (hir : i ≫ r = 𝟙 K₂)
  (hv : r ≫ i ≫ g₁ ≫ v = g₁ ≫ v) {z₂ : L₂ ⟶ K₂} {j : L₂ ⟶ L₁} (hj : IsPullback j z₂ z₁ i)
  {g₂ : K₂ ⟶ K} {a₂ : L₂ ⟶ L} (eg : i ≫ g₁ = g₂) (ea : j ≫ a₁ = a₂) (w₂ : a₂ ≫ z = z₂ ≫ g₂)

include hext hg hz hz₁ hr hir hv hj eg ea in
/-- **Pointwise pushforward commutes with pullback along any map**, factored as a section of a
trivial fibration followed by a left fibration. -/
theorem isExchangeEquivalence_of_factor
    {G : underlyingQCat (sheaves hp (z ≫ v)) ⟶ underlyingQCat (sheaves hp v)}
    (adj : InfinityCat.Adjunction (pullbackFunctor hp z (rfl : z ≫ v = z ≫ v)) G)
    {G₂ : underlyingQCat (sheaves hp (z₂ ≫ g₂ ≫ v)) ⟶ underlyingQCat (sheaves hp (g₂ ≫ v))}
    (adj₂ : InfinityCat.Adjunction
      (pullbackFunctor hp z₂ (rfl : z₂ ≫ g₂ ≫ v = z₂ ≫ g₂ ≫ v)) G₂) :
    IsExchangeEquivalence adj adj₂ (pullbackFunctor hp g₂ (rfl : g₂ ≫ v = g₂ ≫ v))
      (pullbackFunctor hp a₂ (square_comp w₂ v))
      (fst _ Δ[1] ≫ (pullbackFunctor hp g₂ (rfl : g₂ ≫ v = g₂ ≫ v) ≫
        pullbackFunctor hp z₂ (rfl : z₂ ≫ g₂ ≫ v = z₂ ≫ g₂ ≫ v)).hom) :=
  adj.isExchangeEquivalence_of_isStronglyFinal adj₂ _ _ (pullbackFunctor_square hp w₂) fun d =>
    (isStronglyFinal_mapSquare_iff hp w₂ _).2
      (isStronglyFinal_restrictionBaseMap_factor (isCoCartesianFibration_oneProj hp.1) hg hz hz₁
        hr hir hv hj eg ea w₂ _ (isPointwiseFinal_counitObject hp z hext adj d))

end InfinityCat.FamilySheaves

end
