/-
Oriented surfaces in the product of the three-sphere with an interval, between two links.
-/
import Canon.Geometry.Manifold.ProperlyEmbedded
import Canon.Lemmas.Knot.Cobordism.ProperEnds
import Canon.Lemmas.Knot.SphereConcordanceSurface
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Manifold.IccCurve
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.TransverseToEnds

/-!
# Properly embedded surfaces between links of the three-sphere

The cobordisms of the literature between two links `L₀` and `L₁` of the three-sphere are the
oriented surfaces that are properly embedded in `S³ × [0, 1]`, with the oriented boundary `L₁` at
the top minus `L₀` at the bottom.

## Main definition

* `Checks.SphereCobordism.IsCobordism`: the surfaces of the literature.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module Knot Knot.OrientedSurface

noncomputable section

namespace Checks.SphereCobordism

/-- The space of the three-sphere. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

private local instance : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The product of the three-sphere with `[0, 1]` lies in the product of the four-space with the
line. -/
def incl (p : Metric.sphere (0 : E4) 1 × unitInterval) : E4 × ℝ := (p.1, p.2)

theorem contMDiff_incl : ContMDiff ((𝓡 3).prod (𝓡∂ 1)) 𝓘(ℝ, E4 × ℝ) ∞ incl :=
  ((contMDiff_coe_sphere (n := 3)).comp contMDiff_fst).prodMk_space
    (contMDiff_subtypeVal_Icc.comp contMDiff_snd)

theorem injective_incl : Function.Injective incl := fun _ _ h =>
  Prod.ext (Subtype.ext (Prod.mk_inj.1 h).1) (Subtype.ext (Prod.mk_inj.1 h).2)

theorem injective_mfderiv_incl (p : Metric.sphere (0 : E4) 1 × unitInterval) :
    Function.Injective (mfderiv ((𝓡 3).prod (𝓡∂ 1)) 𝓘(ℝ, E4 × ℝ) incl p) := by
  have h1 := (contMDiff_incl.mdifferentiableAt (by simp) (x := p)).hasMFDerivAt
  have h2 := hasMFDerivAt_unique
    ((ContinuousLinearMap.fst ℝ E4 ℝ).hasFDerivAt.hasMFDerivAt.comp p h1)
    (((contMDiff_coe_sphere (m := 1) (n := 3)).mdifferentiableAt
      one_ne_zero (x := p.1)).hasMFDerivAt.comp p (hasMFDerivAt_fst p))
  have h3 := hasMFDerivAt_unique
    ((ContinuousLinearMap.snd ℝ E4 ℝ).hasFDerivAt.hasMFDerivAt.comp p h1)
    (((contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt
      one_ne_zero (x := p.2)).hasMFDerivAt.comp p (hasMFDerivAt_snd p))
  intro v w hvw
  exact Prod.ext
    (Manifold.injective_mfderiv_coe_sphere (m := 3) p.1 (((DFunLike.congr_fun h2 v).symm.trans
      (congrArg Prod.fst hvw)).trans (DFunLike.congr_fun h2 w)))
    (Manifold.injective_mfderiv_subtypeVal_Icc p.2 (((DFunLike.congr_fun h3 v).symm.trans
      (congrArg Prod.snd hvw)).trans (DFunLike.congr_fun h3 w)))

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- A map into the product of the three-sphere with `[0, 1]` is an immersion at a point if it is one
as a map into the product of the four-space with the line. -/
theorem injective_tangentMap_incl_comp_iff {f : F → Metric.sphere (0 : E4) 1 × unitInterval}
    (hf : ContMDiff (𝓡∂ 2) ((𝓡 3).prod (𝓡∂ 1)) ∞ f) (x : F) :
    Function.Injective (tangentMap (incl ∘ f) x) ↔
      Function.Injective (mfderiv (𝓡∂ 2) ((𝓡 3).prod (𝓡∂ 1)) f x) := by
  have h : tangentMap (incl ∘ f) x = (mfderiv ((𝓡 3).prod (𝓡∂ 1)) 𝓘(ℝ, E4 × ℝ) incl (f x)).comp
      (mfderiv (𝓡∂ 2) ((𝓡 3).prod (𝓡∂ 1)) f x) :=
    mfderiv_comp x (contMDiff_incl.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  rw [h]
  exact (injective_mfderiv_incl _).of_comp_iff _

variable [IsManifold (𝓡∂ 2) ∞ F] {n₀ n₁ : ℕ}

/-- The oriented surface `F`, properly embedded in the product of the three-sphere with `[0, 1]`,
has the ends `L₀` and `L₁`; at both ends an upward vector and the velocity of the link are a
positive pair, so that the oriented boundary is `L₁` at the top minus `L₀` at the bottom. -/
structure IsCobordism (L₀ : Link (𝓡 3) (Metric.sphere (0 : E4) 1) n₀)
    (L₁ : Link (𝓡 3) (Metric.sphere (0 : E4) 1) n₁) (o : Manifold.Orientation (𝓡∂ 2) F)
    (f : F → Metric.sphere (0 : E4) 1 × unitInterval) : Prop where
  isProperlyEmbedded : Manifold.IsProperlyEmbedded (𝓡∂ 2) ((𝓡 3).prod (𝓡∂ 1)) f
  bottom : IsEnd o (incl ∘ f) L₀.coeSphere 0
  top : IsEnd o (incl ∘ f) L₁.coeSphere 1

namespace IsCobordism

variable {L₀ : Link (𝓡 3) (Metric.sphere (0 : E4) 1) n₀}
  {L₁ : Link (𝓡 3) (Metric.sphere (0 : E4) 1) n₁} {o : Manifold.Orientation (𝓡∂ 2) F}
  {f : F → Metric.sphere (0 : E4) 1 × unitInterval}

theorem contMDiff (hf : IsCobordism L₀ L₁ o f) : ContMDiff (𝓡∂ 2) ((𝓡 3).prod (𝓡∂ 1)) ∞ f :=
  hf.isProperlyEmbedded.isSmoothEmbedding.contMDiff

theorem injective (hf : IsCobordism L₀ L₁ o f) : Function.Injective f :=
  hf.isProperlyEmbedded.isSmoothEmbedding.isEmbedding.injective

theorem injective_tangentMap (hf : IsCobordism L₀ L₁ o f) (x : F) :
    Function.Injective (tangentMap (incl ∘ f) x) :=
  (injective_tangentMap_incl_comp_iff hf.contMDiff x).2
    ((hf.isProperlyEmbedded.isSmoothEmbedding.isImmersion.isImmersionAt x).mfderiv_injective
      (by simp))

/-- The boundary of the surface consists of its points of heights `0` and `1`. -/
theorem isBoundaryPoint_iff (hf : IsCobordism L₀ L₁ o f) (x : F) :
    (𝓡∂ 2).IsBoundaryPoint x ↔ ((f x).2 : ℝ) = 0 ∨ ((f x).2 : ℝ) = 1 := by
  have h1 := Set.ext_iff.1 hf.isProperlyEmbedded.preimage_boundary x
  rw [boundary_product] at h1
  refine h1.symm.trans ⟨fun h => ?_, fun h => ⟨mem_univ _, ?_⟩⟩
  · rcases h.2 with h2 | h2
    · exact .inl (congrArg Subtype.val h2)
    · exact .inr (congrArg Subtype.val h2)
  · rcases h with h2 | h2
    · exact .inl (Subtype.ext h2)
    · exact .inr (Subtype.ext h2)

/-- The height of the surface is not critical on the boundary. -/
theorem not_isCriticalPoint (hf : IsCobordism L₀ L₁ o f) {x : F} (hx : (𝓡∂ 2).IsBoundaryPoint x) :
    ¬ Manifold.IsCriticalPoint (𝓡∂ 2) (fun x => ((f x).2 : ℝ)) x :=
  hf.isProperlyEmbedded.not_isCriticalPoint_height hx fun h1 => by
    have : IsManifold (𝓡∂ 2) 1 F := IsManifold.of_le (n := ∞) (by simp)
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff_nhds.1 ((𝓡∂ 2).dense_interior (M := F) x) _ h1
    exact ((𝓡∂ 2).disjoint_interior_boundary (M := F)).le_bot ⟨hz', hz⟩

end IsCobordism

end Checks.SphereCobordism
