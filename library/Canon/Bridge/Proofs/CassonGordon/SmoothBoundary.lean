/-
A topological parametrisation of the boundary of a 4-manifold made smooth.
-/
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.IsotopicRegular

/-!
# Smooth parametrisations of a boundary of dimension three

A homeomorphism of a closed smooth 3-manifold onto the boundary of a smooth 4-manifold is
homotopic inside the boundary to a smooth embedding with the same image, homeomorphisms of
3-manifolds being isotopic to diffeomorphisms.

## Main results

* `Manifold.exists_homotopic_smooth_boundaryParam`: the smooth parametrisation.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Manifold

variable {W N : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] [TopologicalSpace N]
  [T2Space N] [CompactSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- **A parametrisation of the boundary made smooth.** -/
theorem exists_homotopic_smooth_boundaryParam (g : C(N, W)) (hgi : Injective g)
    (hgr : range g = (𝓡∂ 4).boundary W) :
    ∃ g' : C(N, W), Injective g' ∧ range g' = (𝓡∂ 4).boundary W ∧
      ContMDiff (𝓡 3) (𝓡∂ 4) ∞ g' ∧ (∀ x, Injective (mfderiv (𝓡 3) (𝓡∂ 4) g' x)) ∧
      ∃ H : g.Homotopy g', ∀ p, H p ∈ (𝓡∂ 4).boundary W := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ((𝓡∂ 4).boundary W) :=
    BoundaryChart.boundaryChartedSpace 4 W
  have hcs := BoundaryChart.chartsRestrict_boundaryChartedSpace 4 W
  have : IsManifold (𝓡 3) ∞ ((𝓡∂ 4).boundary W) := BoundaryChart.isManifold_boundary 4 W
  obtain ⟨c, hc, -, hc0, -⟩ := exists_collar_boundary_halfSpace (m := 3) (M := W)
  have hval : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ (Subtype.val : (𝓡∂ 4).boundary W → W) :=
    BoundaryChart.contMDiff_subtypeVal (n := 4) cs hcs
  let f₀ : C(N, (𝓡∂ 4).boundary W) :=
    ⟨fun x => ⟨g x, hgr ▸ mem_range_self x⟩, g.continuous.subtype_mk _⟩
  have hf₀ : Bijective f₀ := ⟨fun a b h => hgi (congrArg Subtype.val h), fun y => by
    obtain ⟨x, hx⟩ := hgr.ge y.2
    exact ⟨x, Subtype.ext hx⟩⟩
  let f : N ≃ₜ (𝓡∂ 4).boundary W :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f₀ hf₀) f₀.continuous
  have hfg : ∀ x, (f x : W) = g x := fun x => rfl
  obtain ⟨φ, hφ, -, hreg⟩ := Canon.Smoothing.exists_isIsotopicToIdRel_regular f (K := ∅)
    isCompact_univ isClosed_empty (empty_subset _) isOpen_univ (subset_univ _)
  obtain ⟨F, hF, hF0, hF1, -⟩ := hφ
  have hd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (φ.trans f) := fun x => hreg (Or.inl (mem_univ x))
  refine ⟨⟨fun x => (φ.trans f x : W), continuous_subtype_val.comp (φ.trans f).continuous⟩,
    Subtype.val_injective.comp (φ.trans f).injective, ?_, hval.comp hd.contMDiff, fun x => ?_,
    ⟨{ toFun := fun p => (f (F p).2 : W)
       continuous_toFun := continuous_subtype_val.comp
         (f.continuous.comp (continuous_snd.comp F.continuous))
       map_zero_left := fun x => by rw [hF0, hfg]
       map_one_left := fun x => by rw [hF1]; rfl }, fun p => (f (F p).2).2⟩⟩
  · show range (Subtype.val ∘ φ.trans f) = _
    rw [range_comp, (φ.trans f).surjective.range_eq, image_univ, Subtype.range_coe]
  · have h₁ : Injective (mfderiv (𝓡 3) (𝓡 3) (φ.trans f) x) := by
      rw [← hd.mfderivToContinuousLinearEquiv_coe (by simp) x]
      exact (hd.mfderivToContinuousLinearEquiv (by simp) x).injective
    have hι : HasMFDerivAt (𝓡 3) ((𝓡∂ 1).prod (𝓡 3))
        (fun y : (𝓡∂ 4).boundary W => (halfLineMk 0, y)) (φ.trans f x) _ :=
      (hasMFDerivAt_const (I := 𝓡 3) (I' := 𝓡∂ 1) (halfLineMk 0) (φ.trans f x)).prodMk
        (hasMFDerivAt_id (I := 𝓡 3) (φ.trans f x))
    have hcomp := ((hc _).mdifferentiableAt (by simp)).hasMFDerivAt.comp (φ.trans f x) hι
    rw [show c ∘ (fun y => (halfLineMk 0, y)) = (Subtype.val : _ → W) from funext hc0] at hcomp
    have h₂ : Injective (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c (halfLineMk 0, φ.trans f x)) := by
      rw [← hc.mfderivToContinuousLinearEquiv_coe (by simp) _]
      exact (hc.mfderivToContinuousLinearEquiv (by simp) _).injective
    intro v w hvw
    change mfderiv (𝓡 3) (𝓡∂ 4) (fun x => (φ.trans f x : W)) x v =
      mfderiv (𝓡 3) (𝓡∂ 4) (fun x => (φ.trans f x : W)) x w at hvw
    rw [show mfderiv (𝓡 3) (𝓡∂ 4) (fun x => (φ.trans f x : W)) x = _ from
      (hcomp.comp x ((hd x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv] at hvw
    exact h₁ (congrArg Prod.snd (h₂ hvw))

end Manifold
