/-
Factorization homology of surfaces computed by their skein categories.
-/
import Canon.Bridge.Proofs.SkeinHomology.Assembly
import Canon.Bridge.Proofs.SkeinHomology.LFPExtension
import Canon.Bridge.Proofs.SkeinHomology.UniversalCocone
import Canon.FactorizationHomology.Manifold

/-!
# Factorization homology by skein categories

For an algebra over the oriented discs in locally finitely presentable categories, read on the
unions of smooth discs of every surface by the skein categories, and skein categories that are
local, factorization homology exists and its value at a surface is linearly equivalent to the free
cocompletion of the skein category of the surface; its compact projective objects form the Cauchy
completion of the skein category.

## Main results

* `RibbonGraphB.exists_homology_of_discReading`: the functor and its values.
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

/-- **Factorization homology exists and is computed by skein categories**, given the readings on
unions of smooth discs and the locality of skein categories. -/
theorem exists_homology_of_discReading
    {𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶
      (PrTensor.LFPOp.{w} k : SSet.{w + 2})}
    (hA : IsDiskAlgebra false false (PrTensor.PrOp.proj k) (𝔸 ≫ (PrTensor.LFPOp k).ι))
    (h𝔸 : IsDiskAlgebra false false ((PrTensor.LFPOp k).ι ≫ PrTensor.PrOp.proj k) 𝔸)
    (hread : ∀ (M : Type w) [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
      [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M],
      IsFinitaryManifold 2 M → Nonempty (DiscReading θ (diskReadingLinear hA) M))
    (hfun : ∀ (M : Type w) [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
      [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
      {E : Type (w + 1)} [Category.{w} E] [Preadditive E] [Linear k E]
      (S : SkeinSystem k θ E (IsSmoothDiscs M)),
      ∃ (Φ : SkeinCat k θ (⊤ : Opens M) ⥤ E) (_ : Φ.Additive) (_ : Φ.Linear k),
        Nonempty (SkeinSystem.restrict Φ (fun _ _ => le_top) ≅ S))
    (hhom : ∀ (M : Type w) [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
      [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
      {E : Type (w + 1)} [Category.{w} E] [Preadditive E] [Linear k E]
      (Φ Φ' : SkeinCat k θ (⊤ : Opens M) ⥤ E) [Φ.Additive] [Φ.Linear k] [Φ'.Additive]
      [Φ'.Linear k],
      Function.Bijective (fun η : Φ ⟶ Φ' =>
        SkeinSystem.restrictMap (P := IsSmoothDiscs M) Φ (fun _ _ => le_top) η)) :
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
  obtain ⟨F, hF, hval⟩ := exists_isSurfaceFactorizationHomology_LFPOp hA h𝔸
  refine ⟨F, hF, fun M _ _ _ _ _ _ hM => ?_⟩
  obtain ⟨R⟩ := hread M hM
  obtain ⟨D, G, hG, e, he, he'⟩ := R.exists_universal (hfun M) (hhom M)
  exact exists_value_equivalences k θ hA F hval M hG e

end RibbonGraphB

end
