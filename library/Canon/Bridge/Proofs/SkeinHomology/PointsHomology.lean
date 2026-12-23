/-
Factorization homology by skein categories, from systems of points.
-/
import Canon.Bridge.Proofs.SkeinHomology.Coefficients.PointsAssembly
import Canon.Bridge.Proofs.SkeinHomology.DiscLocality
import Canon.Bridge.Proofs.SkeinHomology.Homology

/-!
# Factorization homology from systems of points

For a small linear ribbon category, a Day convolution extension of its structure and an algebra
over the oriented discs given by it, systems of points on the surfaces give that factorization
homology exists and is computed by skein categories.

## Main results

* `RibbonGraphB.exists_homology_of_pointsSystem`: the functor and its values.
-/

open CategoryTheory MonoidalCategory TopologicalSpace Simplicial
open FactorizationHomology FactorizationHomology.Bridge
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

universe w

variable {k : Type w} [CommRing k] {A : Type w} [SmallCategory A] [MonoidalCategory A]
  [BraidedCategory A] [RightRigidCategory A] [Preadditive A] [Linear k A] [MonoidalPreadditive A]
  [MonoidalLinear k A] {θ : 𝟭 A ≅ 𝟭 A}

/-- **Systems of points on surfaces compute factorization homology** with coefficients in a Day
convolution extension. -/
theorem exists_homology_of_pointsSystem (hθ : TensorCat.IsRibbon θ)
    [MonoidalCategory (LabelModule k A)] [BraidedCategory (LabelModule k A)]
    {ϑ : 𝟭 (leftModulePr k A).carrier ≅ 𝟭 (leftModulePr k A).carrier}
    (h : Linear.IsDayConvolutionExtension k A)
    (hϑ : ∀ (F : LabelModule k A) (X : A),
      (ϑ.hom.app F).hom.app (Opposite.op X) = F.obj.map (θ.hom.app X).op)
    {𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶
      (PrTensor.LFPOp.{w} k : SSet.{w + 2})}
    (h𝔸 : IsDiskAlgebra false false ((PrTensor.LFPOp k).ι ≫ PrTensor.PrOp.proj k) 𝔸)
    (hA : IsDiskAlgebraOf (𝔸 ≫ (PrTensor.LFPOp k).ι) (leftModulePr k A) ϑ)
    (hP : letI := HalfPlane.balancedOfTwist θ hθ.1
      ∀ (M : Type w) [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
        [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M],
        IsFinitaryManifold 2 M → Nonempty (PointsSystem k θ M)) :
    ∃ F : (InfinityCat.underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}) ⟶
        (InfinityCat.underlying ((PrTensor.LFPOp.{w} k).ι ≫ PrTensor.PrOp.proj k) :
          SSet.{w + 2}),
      IsSurfaceFactorizationHomology.{w + 1, w} false false
        ((PrTensor.LFPOp k).ι ≫ PrTensor.PrOp.proj k) 𝔸 F ∧
      ∀ (M : Type w) [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
        [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M],
        IsFinitaryManifold 2 M →
        ∃ C : CategoryTheory.Pr.{w, w, w + 1} k,
          (F.app _ (Mfld2Op.vertex (orientedSurface.{w + 1} M))).1.1 = PrTensor.PrOp.pt C ∧
          (∃ (e : (Linear.IsLinearPresheaf k (SkeinCat k θ (⊤ : Opens M))).FullSubcategory ≌
              C.carrier) (_ : e.functor.Additive), e.functor.Linear k) ∧
          ∃ (e : cauchyCompletion k (SkeinCat k θ (⊤ : Opens M)) ≌
              (Linear.IsCompactProjective k (X := C.carrier)).FullSubcategory)
            (_ : e.functor.Additive), e.functor.Linear k := by
  let := HalfPlane.balancedOfTwist θ hθ.1
  let : Canon.BalancedBraided (LabelModule k A) := HalfPlane.balancedOfTwist ϑ (h.isTwist hθ.1 hϑ)
  have := h.isExtension.1.some
  refine exists_homology_of_discReading hA.1 h𝔸 (fun M _ _ _ _ _ _ hM => ?_)
    (fun M _ _ _ _ _ _ _ _ _ _ S => exists_restrict_iso_isSmoothDiscs M hθ S)
    (fun M _ _ _ _ _ _ _ _ _ _ Φ Φ' _ _ _ _ => restrictMap_isSmoothDiscs_bijective M Φ Φ')
  exact (hP M hM).some.nonempty_discReading h.isCocontinuousLinear_tensorLeft
    h.isCocontinuousLinear_tensorRight
    (Linear.IsDayConvolutionExtension.app_yonedaModule hϑ) hA fun _ => rfl

end RibbonGraphB

end
