/-
The value of factorisation homology at an oriented surface from universal cocones.
-/
import Canon.Bridge.Proofs.SkeinHomology.UniversalValue
import Canon.Bridge.Proofs.FactorizationHomology.Reading.Determined
import Canon.RibbonGraph.Skein
import Canon.RibbonGraph.Surface.Oriented
import Canon.FactorizationHomology.SurfaceHomology
import Canon.PrTensor.LFPOperad
import Canon.PrTensor.OperadObject

/-!
# The value at an oriented surface

Let a functor on surfaces take a vertex of a universal cocone of the reading of a disk algebra at
every small surface. If at the surface of an oriented atlas some universal cocone has the free
cocompletion of the skein category as vertex, then the value there is linearly equivalent to this
free cocompletion, and its compact projective objects to the Cauchy completion of the skein
category.

## Main results

* `RibbonGraphB.exists_value_equivalences`: the two equivalences at a surface.
-/

open CategoryTheory MonoidalCategory TopologicalSpace Simplicial
open FactorizationHomology FactorizationHomology.Bridge
open FactorizationHomology.Bridge.DiskFunctor.LinearStructure
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

universe w

variable (k : Type w) [CommRing k] {A : Type w} [SmallCategory A] [MonoidalCategory A]
  [BraidedCategory A] [RightRigidCategory A] [Preadditive A] [Linear k A] [MonoidalPreadditive A]
  [MonoidalLinear k A] (θ : 𝟭 A ≅ 𝟭 A)
  {Φ : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrTensor.PrOp.{w} k}
  (hΦ : IsDiskAlgebra false false (PrTensor.PrOp.proj k) Φ)
  (F : (InfinityCat.underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}) ⟶
    (InfinityCat.underlying ((PrTensor.LFPOp.{w} k).ι ≫ PrTensor.PrOp.proj k) : SSet.{w + 2}))
  (hF : ∀ S : Surface.{w + 1} false, Small.{w} S →
    ∃ (D : Canon.PresentableLinearCategory.{w, w, w + 1} k)
      (G : (diskReading hΦ).PathCocone S D.carrier),
      (diskReadingLinear hΦ).IsUniversal G ∧
        (F.app _ (Mfld2Op.vertex S)).1.1 = PrTensor.PrOp.pt (asPr D))
  (M : Type w) [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {D : Canon.PresentableLinearCategory.{w, w, w + 1} k}
  {G : (diskReading hΦ).PathCocone (orientedSurface.{w + 1} M) D.carrier}
  (hG : (diskReadingLinear hΦ).IsUniversal G)
  (e : Linear.LeftModule k (SkeinCat k θ (⊤ : Opens M)) ≌ D.carrier)
  [e.functor.Additive] [e.functor.Linear k]

include hF hG e in
/-- At the surface of an oriented atlas the value is linearly equivalent to the free cocompletion
of the skein category, and its compact projective objects to the Cauchy completion. -/
theorem exists_value_equivalences :
    ∃ C : CategoryTheory.Pr.{w, w, w + 1} k,
      (F.app _ (Mfld2Op.vertex (orientedSurface.{w + 1} M))).1.1 = PrTensor.PrOp.pt C ∧
      (∃ (e : (Linear.IsLinearPresheaf k (SkeinCat k θ (⊤ : Opens M))).FullSubcategory ≌
          C.carrier) (_ : e.functor.Additive), e.functor.Linear k) ∧
      ∃ (e : cauchyCompletion k (SkeinCat k θ (⊤ : Opens M)) ≌
          (Linear.IsCompactProjective k (X := C.carrier)).FullSubcategory)
        (_ : e.functor.Additive), e.functor.Linear k := by
  obtain ⟨D₀, G₀, hG₀, hval⟩ := hF (orientedSurface.{w + 1} M)
    (small_map (Equiv.ulift : ULift.{w + 1} M ≃ M))
  exact ⟨asPr D₀, hval, hG₀.exists_leftModule_equivalences hG e⟩

end RibbonGraphB

end
