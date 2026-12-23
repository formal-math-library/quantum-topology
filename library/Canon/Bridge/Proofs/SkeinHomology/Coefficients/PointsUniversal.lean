/-
Points and coupons at the families of planes of unions of discs are linear in each colour.
-/
import Canon.Bridge.Proofs.SkeinHomology.Discs
import Canon.Bridge.Proofs.SkeinHomology.Discs.Planes
import Canon.Bridge.Proofs.SkeinHomology.Points.Value

/-!
# Points at the planes of unions of discs

The planes of a union of smooth discs lie inside its open subset of the surface, and points and
coupons at families of planes inside an open subset are linear in each colour.

## Main results

* `RibbonGraphB.incl_mem_discOpens`: the points of a union of discs lie in its open subset.
* `RibbonGraphB.isSlotwiseLinear_pointsValue`: points and coupons are linear in each colour.
-/

open CategoryTheory Limits MonoidalCategory TopologicalSpace Canon
open FactorizationHomology FactorizationHomology.Bridge
open FactorizationHomology.Bridge.DiscSystem
open scoped Manifold ContDiff

attribute [local instance] Canon.PresentableLinearCategory.isLocallyPresentable

noncomputable section

namespace RibbonGraphB

universe w

variable {k : Type w} [CommRing k] {A : Type w} [SmallCategory A] [MonoidalCategory A]
  [BraidedCategory A] [RightRigidCategory A] [Preadditive A] [Linear k A] [MonoidalPreadditive A]
  [MonoidalLinear k A] {θ : 𝟭 A ≅ 𝟭 A}
  {M : Type w} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]

theorem incl_mem_discOpens (V : SmoothDiscs (surfaceCopy M)) (x : (discUnion V).1) :
    surfacePoint (Surface.Hom.toContinuousMap
      ((smoothDiscsRepresentatives (surfaceCopy M)).incl V) x) ∈ discOpens V :=
  x.2

/-- Points and coupons at families of planes are linear in each colour. -/
theorem isSlotwiseLinear_pointsValue (hθ : TensorCat.IsRibbon θ) {U : Opens M}
    {S : Surface.{w + 1} false} {ι : S ⟶ orientedSurface.{w + 1} M}
    (hι : ∀ x, surfacePoint (Surface.Hom.toContinuousMap ι x) ∈ U) (r : ℕ)
    (e : FundamentalGroupoid (TamePlanes S r)) :
    ((pointsValue k θ hθ (C := A) hι r).obj e).IsSlotwiseLinear k :=
  have : ∀ i, (SkeinCat.pointCouponAt k θ hθ (planeFamily (e.as.postcomp ι) i) le_rfl).Additive :=
    fun _ => SkeinCat.additive_pointCouponAt k θ hθ _ _
  have : ∀ i, (SkeinCat.pointCouponAt k θ hθ (planeFamily (e.as.postcomp ι) i) le_rfl).Linear k :=
    fun _ => SkeinCat.linear_pointCouponAt k θ hθ _ _
  isMultilinear_pi_comp (SkeinCat.isMultilinear_juxtaposeFamily k θ (planesWithin_postcomp hι e.as)
    (pairwiseDisjoint_planeFamily (e.as.postcomp ι))) _

end RibbonGraphB

end
