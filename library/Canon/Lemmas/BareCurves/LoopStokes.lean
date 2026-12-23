/-
Stokes' theorem on a compact Riemann surface with boundary, with loops along the boundary.
-/
import Canon.Lemmas.Manifold.Integral.BoundaryStokes
import Canon.Lemmas.Manifold.Integral.Loops
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryCycle
import Canon.Lemmas.SkeinCount.BoundaryTurn

/-!
# Stokes' theorem with loops along the boundary

## Main result

* `BareCurves.integral_extDeriv_eq_sum`: the integral of an exact two-form over a compact Riemann
  surface is the sum of the integrals of its primitive along the boundary loops.
-/

open Function Manifold Set SkeinCount
open SkeinsOnBranes (IsBoundaryLoops)
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The velocity of a curve that preserves the orientation is positive. -/
theorem frameSign_mfderiv_eq_one {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] [IsManifold (𝓡 1) ∞ N]
    {o : Manifold.Orientation (𝓡 1) N} {f : EuclideanSpace ℝ (Fin 1) → N}
    {x : EuclideanSpace ℝ (Fin 1)} (h : (Orientation.euclidean 1).PreservesAt o f x) :
    frameSign (o.toFun (f x)) (fun _ => mfderiv (𝓡 1) (𝓡 1) f x
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) = 1 := by
  obtain ⟨A, hA, hAo⟩ := h
  have h1 : (fun _ => EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
      ⇑((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)) := by
    funext i
    simp [Subsingleton.elim (Fin.cast finrank_euclideanSpace_fin i) 0]
  have h2 := frameSign_map A ((Orientation.euclidean 1).toFun x)
    fun _ => EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  rw [← hAo]
  refine Eq.trans ?_ (h2.trans ?_)
  · exact congrArg₂ frameSign (DFunLike.congr_fun (_root_.Orientation.reindex_refl (R := ℝ)
      (M := EuclideanSpace ℝ (Fin 1))) _) (funext fun _ => (hA _).symm)
  · rw [h1]
    exact frameSign_basis_of_eq (Module.Basis.orientation_reindex _ _)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S]

/-- **Stokes' theorem** on a compact Riemann surface with boundary, for loops `γ` that run once
along the boundary. -/
theorem integral_extDeriv_eq_sum {n : ℕ} {γ : Fin n → ℝ → S} (hγ : IsBoundaryLoops γ)
    {a : (p : S) → TangentSpace (𝓡∂ 2) p [⋀^Fin 1]→L[ℝ] ℝ} (ha : IsSmoothForm (𝓡∂ 2) a) :
    integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S) (Manifold.extDeriv (𝓡∂ 2) a) =
      ∑ k, ∫ t in (0 : ℝ)..1, BorderedRiemannSurface.boundarySpeed (γ k) univ t *
        a (γ k t) ![EuclideanSpace.single 1 (1 : ℝ)] := by
  have : IsManifold (𝓡∂ 2) ∞ S := inferInstance
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S) :=
    BoundaryChart.boundaryChartedSpace 2 S
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary S) := BoundaryChart.isManifold_boundary 2 S
  have hcs := BoundaryChart.chartsRestrict_boundaryChartedSpace 2 S
  obtain ⟨o, ho⟩ := Orientation.exists_isBoundary_subtypeVal (m := 1) hcs
    (BorderedRiemannSurface.orientation S)
  have : CompactSpace ((𝓡∂ 2).boundary S) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := S) (n := ∞) (by simp)).isCompact
  have hj : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (Subtype.val : (𝓡∂ 2).boundary S → S) :=
    BoundaryChart.contMDiff_subtypeVal (n := 2) _ hcs
  let Γ (k : Fin n) (t : ℝ) : (𝓡∂ 2).boundary S := ⟨γ k t, ((hγ.1 k).2 t).2.1⟩
  have hd (k t) : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ k) t := (hγ.1 k).1.mdifferentiableAt (by simp)
  have hΓ (k t) : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (Γ k) t ∧
      (mfderiv (𝓡 1) (𝓡∂ 2) Subtype.val (Γ k t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (Γ k) t (1 : ℝ)) :
        EuclideanSpace ℝ (Fin 2)) = BorderedRiemannSurface.boundarySpeed (γ k) univ t •
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    have h := mdifferentiableAt_of_comp_eventuallyEq (Φ := Γ k)
      ((hd k t).continuousAt.codRestrict fun t => ((hγ.1 k).2 t).2.1)
      ((hj _).mdifferentiableAt (by simp)) (hd k t) (ho.2.2.2.1 _) (.of_forall fun _ => rfl)
    exact ⟨h.1, (h.2 1).trans (mfderiv_eq_boundarySpeed_smul (hd k t) ((hγ.1 k).2 t).2.1)⟩
  have key (k t) (v : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (hv : v 0 = BorderedRiemannSurface.boundarySpeed (γ k) univ t •
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) :
      a (γ k t) v = BorderedRiemannSurface.boundarySpeed (γ k) univ t *
        a (γ k t) ![EuclideanSpace.single 1 (1 : ℝ)] := by
    refine Eq.trans (congrArg (a (γ k t)) (funext fun i => ?_)) ((a (γ k t)).map_smul_univ
      (fun _ => BorderedRiemannSurface.boundarySpeed (γ k) univ t)
        ![EuclideanSpace.single 1 (1 : ℝ)] |>.trans (by simp))
    rw [Subsingleton.elim i 0]
    exact hv
  rw [ho.integral_extDeriv_eq hj ha]
  refine integral_eq_sum_loops o (ha.pullback hj).continuousInCharts one_pos (γ := Γ)
    (fun k t => (hΓ k t).1) (fun k t => Subtype.ext ((hγ.1 k).2 t).1) (fun q => ?_)
    (fun k l t u h => ?_) (fun k => ?_) fun k t => ?_
  · obtain ⟨⟨k, t⟩, ⟨-, h⟩, -⟩ := hγ.2 q q.2
    exact ⟨k, t, Subtype.ext h⟩
  · obtain ⟨rfl, m, hm⟩ := hγ.eq_iff (congrArg Subtype.val h)
    exact ⟨rfl, -m, by push_cast; linarith⟩
  · have h1 := ((isSmoothForm_self_iff _).1 (ha.pullback (hγ.1 k).1)).continuous
    exact ((ContinuousAlternatingMap.apply ℝ ℝ ℝ ![(1 : ℝ)]).continuous.comp h1).congr fun t =>
      key k t _ (mfderiv_eq_boundarySpeed_smul (hd k t) ((hγ.1 k).2 t).2.1)
  · have h1 : frameSign (o.toFun (Γ k t)) (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (Γ k) t (1 : ℝ)) = 1 := by
      let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 t
      have h2 := hasMFDerivAt_comp_coord (γ := Γ k) (z := x) (hΓ k _).1
      have h3 : mfderiv (𝓡 1) (𝓡 1) (fun y : EuclideanSpace ℝ (Fin 1) => Γ k (y 0)) x
          (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
            mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (Γ k) (x 0) (1 : ℝ) :=
        (congrArg (fun T => T (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) h2.mfderiv).trans
          (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (Γ k) (x 0))
            (show EuclideanSpace.single (0 : Fin 1) (1 : ℝ) 0 = 1 by simp))
      have h4 := frameSign_mfderiv_eq_one (preservesAt_of_speed_pos ho ((hγ.1 k).2 t).2.2
        (γ := fun y : EuclideanSpace ℝ (Fin 1) => Γ k (y 0)) (x := x) (by
          rw [h3]
          exact (hΓ k t).2))
      rw [h3] at h4
      exact h4
    rw [h1, one_mul]
    exact key k t _ (hΓ k t).2

end BareCurves
