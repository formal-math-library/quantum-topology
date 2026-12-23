/-
Factorisation homology by skein categories, with all cocontinuous functors.
-/
import Canon.Bridge.Proofs.SkeinHomology.Coefficients.PointsAssembly
import Canon.Bridge.Proofs.SkeinHomology.Coefficients.PointsSystems
import Canon.Bridge.Proofs.SkeinHomology.DayCompact
import Canon.Bridge.Proofs.SkeinHomology.DiscLocality
import Canon.Bridge.Proofs.SkeinHomology.LFPAlgebraRange
import Canon.Bridge.Proofs.SkeinHomology.LFPExtension
import Canon.Bridge.Proofs.SkeinHomology.UniversalCocone
import Canon.Bridge.Proofs.SkeinHomology.UniversalValue

/-!
# Factorisation homology with all cocontinuous functors

Cooke computes factorisation homology in the locally finitely presentable linear categories with
the cocontinuous functors that preserve compact objects.  The free cocompletion of a ribbon
category has the same factorisation homology when all cocontinuous functors are allowed.

## Main results

* `RibbonGraphB.exists_homology_allCocontinuous`: the functor and its values.
-/

open CategoryTheory MonoidalCategory TopologicalSpace Simplicial
open FactorizationHomology FactorizationHomology.Bridge
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

universe w

/-- **Factorisation homology with all cocontinuous functors is computed by skein categories.**
Let the free cocompletion `Free(A)` of a small linear ribbon category `A` carry the Day convolution
extension of the structure of `A`.  In the locally presentable linear categories with all
cocontinuous linear functors, factorisation homology with coefficients in `Free(A)` exists.  Its
value at an oriented surface `M` is locally finitely presentable, and is the free
cocompletion of the skein category of `M`; its compact projective objects form the Cauchy completion
of that skein category. -/
theorem exists_homology_allCocontinuous (k : Type w) [CommRing k] (A : Type w) [SmallCategory A]
    [MonoidalCategory A] [BraidedCategory A] [RightRigidCategory A] [Preadditive A] [Linear k A]
    [MonoidalPreadditive A] [MonoidalLinear k A] {θ : 𝟭 A ≅ 𝟭 A} (hθ : TensorCat.IsRibbon θ)
    [MonoidalCategory (LabelModule k A)] [BraidedCategory (LabelModule k A)]
    {ϑ : 𝟭 (leftModulePr k A).carrier ≅ 𝟭 (leftModulePr k A).carrier}
    (h : Linear.IsDayConvolutionExtension k A)
    (hϑ : ∀ (F : LabelModule k A) (X : A),
      (ϑ.hom.app F).hom.app (Opposite.op X) = F.obj.map (θ.hom.app X).op)
    {𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrTensor.PrOp.{w} k}
    (hA : IsDiskAlgebraOf 𝔸 (leftModulePr k A) ϑ) :
    ∃ F : (InfinityCat.underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}) ⟶
        (InfinityCat.underlying (PrTensor.PrOp.proj.{w} k) : SSet.{w + 2}),
      IsSurfaceFactorizationHomology.{w + 1, w} false false (PrTensor.PrOp.proj k) 𝔸 F ∧
      ∀ (M : Type w) [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
        [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M],
        ∃ C : CategoryTheory.Pr.{w, w, w + 1} k,
          (F.app _ (Mfld2Op.vertex (orientedSurface.{w + 1} M))).1 = PrTensor.PrOp.pt C ∧
          IsLocallyFinitelyPresentable.{w} C.carrier ∧
          (∃ (e : (Linear.IsLinearPresheaf k (SkeinCat k θ (⊤ : Opens M))).FullSubcategory ≌
              C.carrier) (_ : e.functor.Additive), e.functor.Linear k) ∧
          ∃ (e : cauchyCompletion k (SkeinCat k θ (⊤ : Opens M)) ≌
              (Linear.IsCompactProjective k (X := C.carrier)).FullSubcategory)
            (_ : e.functor.Additive), e.functor.Linear k := by
  obtain ⟨𝔸, rfl, -⟩ := exists_LFPOp_of_isDiskAlgebraOf hA
    (Linear.isLocallyFinitelyPresentable_leftModule k A) h.isFinitelyPresentable_tensorUnit
    h.isFinitelyPresentable_tensor
  obtain ⟨F, hF, hval⟩ := exists_isSurfaceFactorizationHomology_PrOp hA.1
  refine ⟨F, hF, fun M _ _ _ _ _ _ => ?_⟩
  let := HalfPlane.balancedOfTwist θ hθ.1
  let : Canon.BalancedBraided (LabelModule k A) := HalfPlane.balancedOfTwist ϑ (h.isTwist hθ.1 hϑ)
  have := h.isExtension.1.some
  obtain ⟨R⟩ := (nonempty_pointsSystem k θ hθ M).some.nonempty_discReading
    h.isCocontinuousLinear_tensorLeft h.isCocontinuousLinear_tensorRight
    (Linear.IsDayConvolutionExtension.app_yonedaModule hϑ) hA fun _ => rfl
  obtain ⟨D, G, hG, e, he, he'⟩ := R.exists_universal
    (fun S => exists_restrict_iso_isSmoothDiscs M hθ S)
    fun Φ Φ' _ _ _ _ => restrictMap_isSmoothDiscs_bijective M Φ Φ'
  obtain ⟨C, G₀, hG₀, hC, hfin⟩ := hval (orientedSurface.{w + 1} M)
    (small_map (Equiv.ulift : ULift.{w + 1} M ≃ M))
  exact ⟨asPr C, hC, hfin, hG₀.exists_leftModule_equivalences hG e⟩

end RibbonGraphB

end
