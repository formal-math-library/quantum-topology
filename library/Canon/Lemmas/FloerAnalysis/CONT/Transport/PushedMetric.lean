/-
Riemannian metrics carried by a diffeomorphism of surfaces.
-/
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Canon.Lemmas.HeegaardFloer.ModuliTransport

/-!
# The image of a Riemannian metric

A diffeomorphism carries a smooth Riemannian metric to a smooth Riemannian metric.

## Main results

* `FloerAnalysis.Transport.exists_metric_map`: the carried metric exists.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

namespace FloerAnalysis.Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E M'] [IsManifold 𝓘(ℝ, E) ∞ M']

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- A diffeomorphism carries a Riemannian metric to a Riemannian metric. -/
theorem exists_metric_map (e : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M')
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E fun x : M => TangentSpace 𝓘(ℝ, E) x) :
    ∃ g' : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E fun x : M' => TangentSpace 𝓘(ℝ, E) x,
      ∀ (x : M) (v w : E),
        g'.inner (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x w) =
          g.inner x v w := by
  let f : M' → E →L[ℝ] E →L[ℝ] ℝ := fun y =>
    ContinuousLinearMap.bilinearComp (E := E) (F := E) (E' := E) (F' := E) (G := ℝ)
      (show E →L[ℝ] E →L[ℝ] ℝ from g.inner (e.symm y))
      (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y)
      (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y)
  have hf : ∀ (y : M') (v w : E), f y v w = g.inner (e.symm y)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y w) :=
    fun y v w => rfl
  have hinj : ∀ y, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y) :=
    HeegaardFloer.ModuliTransport.mfderiv_injective e.symm
  have hbound : ∀ y, Bornology.IsVonNBounded ℝ {v : E | f y v v < 1} := fun y => by
    refine ((g.isVonNBounded (e.symm y)).image
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm y) : E →L[ℝ] E)).subset fun v hv => ?_
    rw [mem_ofPred_eq, hf] at hv
    exact ⟨_, hv, HeegaardFloer.ModuliTransport.mfderiv_mfderiv_symm e y v⟩
  refine ⟨⟨fun y => f y, fun y v w => (hf y v w).trans ((g.symm _ _ _).trans (hf y w v).symm),
    fun y v hv => lt_of_lt_of_eq (g.pos _ _ fun h => hv (hinj y (h.trans (map_zero _).symm)))
      (hf y v v).symm, hbound, fun y₀ => ?_⟩, fun x v w => ?_⟩
  · set x₀ := e.symm y₀ with hx₀
    set t := trivializationAt E (TangentSpace 𝓘(ℝ, E)) y₀ with ht
    set s := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ with hs
    set G : M → E →L[ℝ] E →L[ℝ] ℝ := fun x =>
      (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x : M => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) x₀
        (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x))).2 with hG
    set A : M' → E →L[ℝ] E := inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) id e.symm
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm) y₀ with hA
    have hGs : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ G x₀ :=
      (contMDiffAt_section x₀).1 (g.contMDiff x₀)
    have hAs : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞ A y₀ :=
      e.symm.contMDiffAt.mfderiv_const (by simp)
    rw [contMDiffAt_section]
    refine ContMDiffAt.congr_of_eventuallyEq
      (f := fun y => (((ContinuousLinearMap.compL ℝ E E ℝ).flip (A y)).comp
        ((G (e.symm y)).comp (A y)))) ?_ ?_
    · exact ((((ContinuousLinearMap.compL ℝ E E ℝ).flip).contMDiff.contMDiffAt).comp y₀
        hAs).clm_comp ((hGs.comp y₀ e.symm.contMDiffAt).clm_comp hAs)
    · filter_upwards [(chartAt E y₀).open_source.mem_nhds (mem_chart_source E y₀),
        e.symm.continuous.continuousAt.preimage_mem_nhds ((chartAt E x₀).open_source.mem_nhds
          (mem_chart_source E x₀))] with y hy hy'
      have hyt : y ∈ t.baseSet := hy
      have hys : e.symm y ∈ s.baseSet := hy'
      have hsA : ∀ v, s.symmL ℝ (e.symm y) (A y v) =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y (t.symmL ℝ y v) := fun v => by
        have hAv : A y v = s.continuousLinearMapAt ℝ (e.symm y)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y (t.symmL ℝ y v)) := rfl
        rw [hAv, s.symmL_continuousLinearMapAt hys]
      ext v w
      simp [hG, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
        Trivialization.linearMapAt_apply, TangentSpace, hy, ← ht, ← hs,
        ContinuousLinearMap.bilinearComp_apply, f]
      rw [if_pos ⟨hy', mem_univ _⟩]
      exact congrArg₂ (fun p q => g.inner (e.symm y) p q) (hsA v).symm (hsA w).symm
  · have hsymm : ∀ u : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x u) = u := fun u =>
      congrArg (fun L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x => L u)
        ((e.toOpenPartialHomeomorph_mdifferentiable (by simp)).symm_comp_deriv (x := x)
          (mem_univ _))
    have key : ∀ (a : M) (_ : a = x) (p q : E), g.inner a p q = g.inner x p q := by
      rintro a rfl p q
      rfl
    exact (key _ (e.symm_apply_apply x) _ _).trans
      (congrArg₂ (fun p q => g.inner x p q) (hsymm v) (hsymm w))

end FloerAnalysis.Transport
