import Canon.Geometry.Manifold.GenericMap.Cerf
import Canon.Geometry.Manifold.GenericMap.Multijet
import Canon.Geometry.Manifold.Instances.OpenInterval


open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

def openUnitIntervalInclusion : C^∞⟮𝓘(ℝ, ℝ), Ioo (0 : ℝ) 1; 𝓡∂ 1, unitInterval⟯ :=
  ⟨Set.inclusion Ioo_subset_Icc_self,
    contMDiff_iff_comp_subtypeVal_Icc.2
      ⟨continuous_inclusion Ioo_subset_Icc_self,
        (contMDiff_subtype_val (U := OpenInterval.opens 0 1) :
          ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (Subtype.val : Ioo (0 : ℝ) 1 → ℝ))⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

def restrictToInterior (F : C^∞⟮I.prod (𝓡∂ 1), M × unitInterval; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯) :
    C^∞⟮I.prod 𝓘(ℝ, ℝ), M × Ioo (0 : ℝ) 1; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯ :=
  ⟨fun z => F (z.1, openUnitIntervalInclusion z.2),
    F.contMDiff.comp (contMDiff_fst.prodMk (openUnitIntervalInclusion.contMDiff.comp
      contMDiff_snd))⟩

end Manifold
