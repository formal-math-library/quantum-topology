import Canon.Lemmas.AffineGrassmannian.MultiplicativeGroup
import Canon.Lemmas.ComplementaryLemmas.SetSheaves.HeckeAction
import Canon.Lemmas.Comodule.GradingTwist

/-!
# The Hecke action for the multiplicative group

The points of the affine Grassmannian of `𝔾_m` over a field `F` are the integers, by the order of a
Laurent series. A representation `V` of the dual group, again `𝔾_m`, gives the spherical sheaf `H_V`
whose stalk at a point of order `n` is the weight space `V_n`.

## Main definitions

* `ComplementaryLemmas.SetSheaves.gmOrder`: the order of a point of the affine Grassmannian.
* `ComplementaryLemmas.SetSheaves.gmSheaf F`: the functor `V ↦ H_V`.
-/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry HopfAlgebra

namespace ComplementaryLemmas.SetSheaves

open ModuleFamilies ShriekSheafFormalism AffineGrassmannian

variable (F : Type) [Field F]

/-- The order of a loop of the multiplicative group. -/
def loopOrder (g : LoopGroup F (LaurentPolynomial F) F) : ℤ :=
  (gmPointValue F (LaurentSeries F) g : LaurentSeries F).order

theorem loopOrder_mul (g h : LoopGroup F (LaurentPolynomial F) F) :
    loopOrder F (g * h) = loopOrder F g + loopOrder F h := by
  rw [loopOrder, map_mul, LaurentSeries.order_units_mul]
  rfl

theorem loopOrder_toLoopGroup (a : ArcGroup F (LaurentPolynomial F) F) :
    loopOrder F (ArcGroup.toLoopGroup F (LaurentPolynomial F) F a) = 0 :=
  (mem_range_pointsMap_iff_order_eq_zero F (LaurentSeries.ofPowerSeriesAlgHom F F) (fun _ => rfl)
    _).1 ⟨a, rfl⟩

/-- The order of a point of the affine Grassmannian of the multiplicative group. -/
def gmOrder : AffineGrassmannian F (LaurentPolynomial F) F → ℤ :=
  Quotient.lift (loopOrder F) fun g h hgh => by
    obtain ⟨a, ha⟩ := QuotientGroup.leftRel_apply.1 hgh
    have h1 : h = g * ArcGroup.toLoopGroup F (LaurentPolynomial F) F a := by
      rw [ha, mul_inv_cancel_left]
    rw [h1, loopOrder_mul, loopOrder_toLoopGroup, add_zero]

theorem gmOrder_smul (g : LoopGroup F (LaurentPolynomial F) F)
    (x : AffineGrassmannian F (LaurentPolynomial F) F) :
    gmOrder F (g • x) = loopOrder F g + gmOrder F x := by
  induction x using Quotient.inductionOn' with
  | h x => exact loopOrder_mul F g x

theorem gmOrder_toLoopGroup_smul (a : ArcGroup F (LaurentPolynomial F) F)
    (x : AffineGrassmannian F (LaurentPolynomial F) F) :
    gmOrder F (ArcGroup.toLoopGroup F (LaurentPolynomial F) F a • x) = gmOrder F x := by
  rw [gmOrder_smul, loopOrder_toLoopGroup, zero_add]

/-- The weight spaces of a representation of the multiplicative group. -/
def weights : FDComod F (LaurentPolynomial F) ⥤ (ℤ → LargeModule F) where
  obj V n := LargeModule.of F (FDComod.weightSpace (BialgHom.id F (AddMonoidAlgebra F ℤ)) V n)
  map {V W} f n := LargeModule.ofHom ((FDComod.Hom.toLinearMap f).restrict fun _ hv =>
    FDComod.map_mem_weightSpace _ f hv)

/-- The spherical sheaf `H_V` of a representation `V` of the dual group of `𝔾_m`: its stalk at a
point of order `n` is the weight space `V_n`. -/
def gmSheaf : FDComod F (LaurentPolynomial F) ⥤
    SphericalHecke F (LaurentPolynomial F) (valueFormalism F (.of F F)) ⊤ :=
  weights F ⋙ ofInvariant (gmOrder F) (gmOrder_toLoopGroup_smul F)

/-- The point `t^n` of the affine Grassmannian of the multiplicative group. -/
def gmPoint (n : ℤ) : AffineGrassmannian F (LaurentPolynomial F) F :=
  ofLoop F _ F (gmPointOfUnit F (LaurentSeries F) (LaurentSeries.singleUnit F n))

theorem gmOrder_gmPoint (m n : ℤ) :
    gmOrder F ((gmPointOfUnit F (LaurentSeries F) (LaurentSeries.singleUnit F m))⁻¹ • gmPoint F n) =
      n - m := by
  refine (loopOrder_mul F _ _).trans ?_
  rw [loopOrder, loopOrder, map_inv, gmPointValue_gmPointOfUnit, gmPointValue_gmPointOfUnit,
    LaurentSeries.order_units_inv, LaurentSeries.order_singleUnit, LaurentSeries.order_singleUnit]
  omega

/-- `H_V ⋆ δ_m`, for a twisted product `T`. -/
def gmHecke (T : (valueFormalism F (.of F F)).TwistedProduct
      (convolutionGrassmannian F (LaurentPolynomial F)) ⊤)
    (V : FDComod F (LaurentPolynomial F)) (m : ℤ) :
    (valueFormalism F (CommAlgCat.of F F)).D (loopCosetFunctor F (LaurentPolynomial F)) :=
  (heckeAction T (m := SemiCartesianMonoidalCategory.snd _ _) trivial (gmSheaf F)).obj
    (skyscraper F (X := loopCosetFunctor F (LaurentPolynomial F)) (gmPoint F m), V)

/-- `H_V ⋆ δ_m` has the stalk `V_(n - m)` at `t^n`. -/
def gmHeckeIso (T : (valueFormalism F (.of F F)).TwistedProduct
      (convolutionGrassmannian F (LaurentPolynomial F)) ⊤)
    (V : FDComod F (LaurentPolynomial F)) (m n : ℤ) :
    stalkAt (gmHecke F T V m) (gmPoint F n) ≅ (weights F).obj V (n - m) :=
  heckeStalkIso (arcGroupToLoopGroup F (LaurentPolynomial F)) _ T (gmSheaf F) V
    (gmPointOfUnit F (LaurentSeries F) (LaurentSeries.singleUnit F m)) (gmPoint F n) ≪≫
      eqToIso (congrArg ((weights F).obj V) (gmOrder_gmPoint F m n))

end ComplementaryLemmas.SetSheaves
