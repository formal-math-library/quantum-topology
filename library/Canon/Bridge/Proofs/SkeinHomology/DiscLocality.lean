/-
Skein categories of surfaces are local for unions of smooth discs.
-/
import Canon.Bridge.Proofs.SkeinHomology.DiscBasis
import Canon.Lemmas.RibbonGraph.Surface.Locality.Equivalence

/-!
# Locality for unions of smooth discs

The unions of smooth discs of a surface are a fine basis, so linear functors on its skein category
are the systems on these unions, and transformations between them the morphisms of systems.

## Main results

* `RibbonGraphB.exists_restrict_iso_isSmoothDiscs`: linear functors are local.
* `RibbonGraphB.restrictMap_isSmoothDiscs_bijective`: transformations are local.
-/

open CategoryTheory MonoidalCategory TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

universe w

variable (M : Type w) [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]

variable {k : Type w} [CommRing k] {A : Type w} [SmallCategory A] [MonoidalCategory A]
  [BraidedCategory A] [RightRigidCategory A] [Preadditive A] [Linear k A] [MonoidalPreadditive A]
  [MonoidalLinear k A] {θ : 𝟭 A ≅ 𝟭 A} {E : Type (w + 1)} [Category.{w} E] [Preadditive E]
  [Linear k E]

/-- **Linear functors on the skein category of a surface are local** for unions of smooth discs:
every system on these unions is the restriction of one. -/
theorem exists_restrict_iso_isSmoothDiscs (hθ : TensorCat.IsRibbon θ)
    (S : SkeinSystem k θ E (IsSmoothDiscs M)) :
    ∃ (Φ : SkeinCat k θ (⊤ : Opens M) ⥤ E) (_ : Φ.Additive) (_ : Φ.Linear k),
      Nonempty (SkeinSystem.restrict Φ (fun _ _ => le_top) ≅ S) :=
  S.exists_restrict_iso hθ (isFineBasis_isSmoothDiscs M).isFineBasisOn_top

/-- **Transformations between linear functors on the skein category of a surface are local** for
unions of smooth discs. -/
theorem restrictMap_isSmoothDiscs_bijective (Φ Φ' : SkeinCat k θ (⊤ : Opens M) ⥤ E)
    [Φ.Additive] [Φ.Linear k] [Φ'.Additive] [Φ'.Linear k] :
    Function.Bijective (fun η : Φ ⟶ Φ' =>
      SkeinSystem.restrictMap (P := IsSmoothDiscs M) Φ (fun _ _ => le_top) η) :=
  SkeinSystem.restrictMap_bijective_of_isFineBasisOn (isFineBasis_isSmoothDiscs M).isFineBasisOn_top

end RibbonGraphB

end
