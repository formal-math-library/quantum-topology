import Canon.AlgebraicTopology.Spectrum.Equivariant.GeometricFixedPoints.Extended
import Canon.Lemmas.ComplementaryLemmas.GeometricProducts.Families
import Canon.Lemmas.ComplementaryLemmas.GeometricProducts.Hocolim
import Canon.Lemmas.ComplementaryLemmas.ShiftedSpectrum.ProductMaps

/-!
# The comparison of geometric fixed points and products

The maps from the classical geometric fixed points and from the homotopy colimit of fixed points to
the homotopy colimit of geometric fixed points take products to products.

## Main definitions

* `ComplementaryLemmas.GeometricProducts.laxProduct`: the products on the lax form of the geometric fixed
  points over a universe of the circle.
* `ComplementaryLemmas.GeometricProducts.extendedProduct`: the products on the functor that compares it
  with the classical geometric fixed points.

## Main results

* `ComplementaryLemmas.GeometricProducts.zeroTerm_product`,
  `ComplementaryLemmas.GeometricProducts.fixedToGeometric_product`: both maps respect the products.
-/

namespace ComplementaryLemmas.GeometricProducts

universe u v w

open CategoryTheory OrthogonalSpectrum CoordinateFree

noncomputable section

variable {G : Type v} [Group G] [Finite G] {K : Type w} [CommGroup K] (ι : G →* K) {J : Type u}
  [SmallCategory J] {V : J ⥤ Action EuclideanSpaceCat.{u} K} (S : DirectSums V)
  {X Y Z : GSpectrum.{u} G} (b : GBimorphism X Y Z) {n m k : ℕ} (h : n + m = k)

/-- The inclusions of the terms of representations `Vᵢ = 0` take products to products. -/
theorem zeroTerm_product {i j l : J} (e : S.add.obj (i, j) = l) [Subsingleton (V.obj i).V]
    [Subsingleton (V.obj j).V] [Subsingleton (V.obj l).V] (x : ((fixedPointFunctor G).obj X).X n)
    (y : ((fixedPointFunctor G).obj Y).X m) :
    (zeroTerm ι V l Z).f k ((geometricProduct.mul b).map n m k h x y) =
      hocolimProduct ι S geometricProduct b h ((zeroTerm ι V i X).f n x)
        ((zeroTerm ι V j Y).f m y) := by
  subst e
  refine Eq.trans ?_ (spectrumHocolim.pairing_inclusion (levelPairing ι S geometricProduct b h) i j
    _ _).symm
  refine congrArg ((spectrumHocolim.inclusion _ _).f k) ?_
  exact geometricProduct.natural (b := b) (b' := shiftedProduct ι (S.embedding i j) b)
    (f := zeroShiftAction ι (V.obj i) X) (g := zeroShiftAction ι (V.obj j) Y)
    (e := zeroShiftAction ι (V.obj (S.add.obj (i, j))) Z) (fun _ _ _ h x y =>
      (shiftedBimorphism_zeroShift b.toBimorphism h (S.embedding i j).toIsometry x y).symm) h x y

/-- The map of homotopy colimits from fixed points to geometric fixed points takes products to
products. -/
theorem fixedToGeometric_product (x : ((hocolimShift ι (fixedPoints ⊤) V).obj X).V.X n)
    (y : ((hocolimShift ι (fixedPoints ⊤) V).obj Y).V.X m) :
    ((hocolimShiftChange ι (fixedToGeometric ι) V).app Z).hom.f k
      (hocolimProduct ι S (fixedPointsProduct ⊤) b h x y) =
    hocolimProduct ι S geometricProduct b h
      (((hocolimShiftChange ι (fixedToGeometric ι) V).app X).hom.f n x)
      (((hocolimShiftChange ι (fixedToGeometric ι) V).app Y).hom.f m y) :=
  spectrumHocolim.pairing_map (levelPairing ι S (fixedPointsProduct ⊤) b h)
    (levelPairing ι S geometricProduct b h) _ _ _ (fun i j x y => Subtype.ext
      (shiftedBimorphism_regularShift b.toBimorphism h G (add_mul_eq h _)
        (S.embedding i j).toIsometry x.1 y.1).symm) x y

section Circle

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (𝒰 : GUniverse Circle U)
  (p : ℕ) [Fact p.Prime] {X Y Z : GSpectrum.{u} (pruferLevel p 1)} (b : GBimorphism X Y Z)
  {n m k : ℕ} (h : n + m = k)

/-- The direct sums of the representations `⊕ᵢ Vᵢ`, for a universe of the circle. -/
def circleSums (H : Subgroup Circle) : DirectSums (familyRep 𝒰 H) := familySums 𝒰 H

/-- The products `Φ^{C_p}_{U,lax} X × Φ^{C_p}_{U,lax} Y → Φ^{C_p}_{U,lax} Z` of points: the products
`X(ℝⁿ ⊕ ⊕ᵢ Vᵢ)^{C_p} × Y(ℝᵐ ⊕ ⊕ⱼ Wⱼ)^{C_p} → Z(ℝᵏ ⊕ ⊕ᵢ Vᵢ ⊕ ⊕ⱼ Wⱼ)^{C_p}` on the homotopy
colimits. -/
def laxProduct : ((laxGeometricFixedPoints 𝒰 p).obj X).obj.V.X n →
    ((laxGeometricFixedPoints 𝒰 p).obj Y).obj.V.X m →
      ((laxGeometricFixedPoints 𝒰 p).obj Z).obj.V.X k :=
  hocolimProduct (cyclicToCircle p) (circleSums 𝒰 _) (fixedPointsProduct ⊤) b h

/-- The products on the homotopy colimits of the spaces `X((ℝⁿ ⊗ ρ) ⊕ ⊕ᵢ Vᵢ)^{C_p}`. -/
def extendedProduct : ((extendedGeometricFixedPoints 𝒰 p).obj X).obj.V.X n →
    ((extendedGeometricFixedPoints 𝒰 p).obj Y).obj.V.X m →
      ((extendedGeometricFixedPoints 𝒰 p).obj Z).obj.V.X k :=
  hocolimProduct (cyclicToCircle p) (circleSums 𝒰 _) geometricProduct b h

theorem addFamily_emptyFamily (P : Type u) :
    addFamily (emptyFamily P) (emptyFamily P) = emptyFamily P :=
  congrArg (PosetFamily.mk 0) (funext fun i => i.elim0)

end Circle

end

end ComplementaryLemmas.GeometricProducts
