/-
Points inside the standard plane and points at all planes of a union of discs, as values.
-/
import Canon.Bridge.Proofs.SkeinHomology.Coefficients.PointsAssembly
import Canon.Bridge.Proofs.SkeinHomology.Coefficients.PointsUniversal
import Canon.Bridge.Proofs.SkeinHomology.Points.StandardPlane

/-!
# Points as values at unions of discs

Points and coupons at the families of planes of a union of smooth discs are linear in each colour
and, if they identify the colours with the skein category of the plane, universal at a family of
all planes of the union. Points at configurations of smaller discs in the standard plane are
values in the skein category of the plane, linear in each colour.

## Main definitions

* `RibbonGraphB.standardPlanes`: the standard plane as a tame family of one plane.
* `RibbonGraphB.standardPoints`: points inside the standard plane.

## Main results

* `RibbonGraphB.isSlotwiseLinear_standardPoints`: they are linear in each colour.
* `RibbonGraphB.exists_isUniversal_pointsValue`: universality at all planes of a union of discs.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace Canon PrTensor
open FactorizationHomology FactorizationHomology.Bridge
open FactorizationHomology.Bridge.DiscSystem
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

universe w

variable (k : Type w) [CommRing k] {A : Type w} [SmallCategory A] [MonoidalCategory A]
  [BraidedCategory A] [RightRigidCategory A] [Preadditive A] [Linear k A] [MonoidalPreadditive A]
  [MonoidalLinear k A] (θ : 𝟭 A ≅ 𝟭 A) (hθ : TensorCat.IsRibbon θ)

/-- The standard plane as a tame family of one plane. -/
def standardPlanes : TamePlanes (orientedSurface.{w + 1} (ℝ × ℝ)) 1 :=
  ⟨singlePlane standardPlane.{w + 1}⟩

theorem surfacePoint_id_mem_top (x : orientedSurface.{w + 1} (ℝ × ℝ)) :
    surfacePoint (Surface.Hom.toContinuousMap (𝟙 (orientedSurface.{w + 1} (ℝ × ℝ))) x) ∈
      (⊤ : Opens (ℝ × ℝ)) :=
  trivial

/-- Points at the configurations of smaller discs in the standard plane. -/
def standardPoints : DiscSystem.Value (DiscSystem.conf 1) A
    (SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := A)) :=
  (pointsValue k θ hθ surfacePoint_id_mem_top.{w}).pullback
    (DiscSystem.orbitMap (DiscSystem.smooth (orientedSurface.{w + 1} (ℝ × ℝ))) standardPlanes)

/-- Points inside the standard plane are linear in each colour. -/
theorem isSlotwiseLinear_standardPoints (r : ℕ)
    (e : FundamentalGroupoid ((DiscSystem.conf 1).Y r)) :
    ((standardPoints k θ hθ r).obj e).IsSlotwiseLinear k :=
  let a := ((FundamentalGroupoid.map ((DiscSystem.orbitMap
    (DiscSystem.smooth (orientedSurface.{w + 1} (ℝ × ℝ))) standardPlanes).toMap r)).obj e).as
  have : ∀ i, (SkeinCat.pointCouponAt k θ hθ (planeFamily (a.postcomp (𝟙 _)) i) le_rfl).Additive :=
    fun _ => SkeinCat.additive_pointCouponAt k θ hθ _ _
  have : ∀ i, (SkeinCat.pointCouponAt k θ hθ (planeFamily (a.postcomp (𝟙 _)) i) le_rfl).Linear k :=
    fun _ => SkeinCat.linear_pointCouponAt k θ hθ _ _
  isMultilinear_pi_comp (SkeinCat.isMultilinear_juxtaposeFamily k θ
    (planesWithin_postcomp surfacePoint_id_mem_top a)
    (pairwiseDisjoint_planeFamily (a.postcomp (𝟙 _)))) _

variable {k θ} {M : Type w} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]

/-- **Points at all planes of a union of discs are universal**, read in linear presheaves on its
skein category. -/
theorem exists_isUniversal_pointsValue (hpc : (SkeinCat.pointCoupon k θ hθ).IsEquivalence)
    (V : SmoothDiscs (surfaceCopy M)) :
    ∃ (n : ℕ) (ι : (unionModel.obj n).1 ≅ (discUnion V).1) (y : TamePlanes (discUnion V).1 n),
      (smoothUnionModel (discUnion V).1).map n y = ι.hom ∧
        ∃ T : (Fin n → LabelModule k A) ⥤ (discFree k θ V).carrier,
          IsUniversal (freeTests k fun _ : Fin n => A) (idTests (asPr (discFree k θ V))) T ∧
            Nonempty (piMap (labelYoneda k A) n ⋙ T ≅
              (pointsValue k θ hθ (incl_mem_discOpens V) n).obj ⟨y⟩ ⋙
                skeinYoneda k θ (discOpens V)) := by
  obtain ⟨n, ι, y, hy, hd, hle, hcov⟩ := exists_planes_discUnion V
  obtain ⟨T, hT, e⟩ := SkeinCat.exists_isUniversal_pointsOf k θ hθ hpc hd hle hcov
  exact ⟨n, ι, y, hy, T, hT, e⟩

end RibbonGraphB

end
