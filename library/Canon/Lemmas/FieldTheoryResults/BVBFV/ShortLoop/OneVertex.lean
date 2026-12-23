/-
Graphs with one vertex and a short loop.
-/
import Canon.Lemmas.Manifold.DifferentialForm.DenseExtension
import Canon.Lemmas.Manifold.DifferentialForm.FunctionForm
import Canon.Lemmas.Manifold.DifferentialForm.WedgeSmooth
import Canon.Lemmas.Manifold.Integral.InteriorStokes
import Canon.Lemmas.Manifold.Integral.InteriorTests
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.FieldTheoryResults.BVBFV.ShortLoop.Components

/-!
# Graphs with one vertex and a short loop

A short loop carries a form `η` of degree `d - 1` whose differential is given by the residual
fields, if there is such a form.  This file shows that short loops add zero to the master equation
if the graphs with one vertex and a short loop contribute zero to the state.

## Main results

* `FieldTheoryResults.BVBFV.ResidualSpace.forall_loopCoefficient_smul_eq_zero_iff_integral`
-/

open Filter Manifold
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

namespace FieldTheoryResults.BVBFV.ResidualSpace

open _root_.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P) {ι : Type}
  (V : BFLikeTheory n P.M (1 : ι → ℤ))

/-- **Stokes' theorem for a graph with one vertex and a short loop.** -/
theorem integral_loopCoefficient_smul_wedgeOne
    {η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin n]→L[ℝ] ℝ}
    (hη : IsSmoothForm (𝓡∂ (n + 1)) η) (w : List (ι ⊕ ι)) {f : P.M → ℝ}
    (hf : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hb : ∀ x ∈ (𝓡∂ (n + 1)).boundary P.M, ∀ᶠ y in 𝓝 x, f y = 0) :
    integral (𝓡∂ (n + 1)) P.orientation (fun x => V.loopCoefficient w x
        (![] : Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) •
      wedgeOne (𝓡∂ (n + 1)) (ContinuousLinearMap.mul ℝ ℝ)
        (Manifold.differential (𝓡∂ (n + 1)) f) η x) =
      -integral (𝓡∂ (n + 1)) P.orientation (fun x => f x • (V.loopCoefficient w x
        (![] : Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) • extDeriv (𝓡∂ (n + 1)) η x)) := by
  set c : P.M → ℝ := fun x => V.loopCoefficient w x
    (![] : Fin 0 → EuclideanSpace ℝ (Fin (n + 1)))
  have hloc : ∀ x, c =ᶠ[𝓝 x] fun _ => c x :=
    (IsLocallyConstant.iff_eventually_eq c).1 (V.isLocallyConstant_loopCoefficient w)
  have hc : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ c := fun x =>
    contMDiffAt_const.congr_of_eventuallyEq (hloc x)
  have hdc : Manifold.differential (𝓡∂ (n + 1)) c = 0 := by
    funext x
    ext v
    rw [show v = ![v 0] from funext fun i => by rw [Subsingleton.elim i 0]; rfl,
      differential_apply (hc.mdifferentiable (by simp) x), (hloc x).mfderiv_eq, mfderiv_const]
    rfl
  have hfη := hη.fun_smul hf
  have h1 : extDeriv (𝓡∂ (n + 1)) (fun x => c x • (f x • η x)) =
      (fun x => c x • wedgeOne (𝓡∂ (n + 1)) (ContinuousLinearMap.mul ℝ ℝ)
        (Manifold.differential (𝓡∂ (n + 1)) f) η x) +
          fun x => f x • (c x • extDeriv (𝓡∂ (n + 1)) η x) := by
    rw [extDeriv_fun_smul hc hfη, hdc, wedgeOne_zero_left, zero_add, extDeriv_fun_smul hf hη]
    funext x
    rw [Pi.add_apply, Pi.add_apply, smul_add, smul_comm (f x)]
  have h2 := integral_extDeriv_eq_zero_of_eventually_zero P.orientation rfl (hfη.fun_smul hc)
    fun x hx => (hb x hx).mono fun y hy => by rw [hy, zero_smul, smul_zero]
  rw [h1] at h2
  have hdf := (isSmoothForm_differential hf).wedgeOne (ContinuousLinearMap.mul ℝ ℝ) hη
  have h3 := integral_add_of_continuousInCharts _ P.orientation (hdf.fun_smul hc).continuousInCharts
    ((hη.extDeriv.fun_smul hc).fun_smul hf).continuousInCharts finrank_euclideanSpace_fin.symm
  exact eq_neg_of_add_eq_zero_left (h3.symm.trans h2)

/-- **Graphs with one vertex and a short loop.**  Let the short loops carry the form `η`, whose
differential is the one given by the residual fields.  They add zero to the master equation exactly
if each graph with one vertex and a short loop contributes zero to the state when one of the leaves
of the vertex carries an exact form `df`, zero near the boundary, and the others carry `1`. -/
theorem forall_loopCoefficient_smul_eq_zero_iff_integral
    {η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin n]→L[ℝ] ℝ}
    (hη : IsSmoothForm (𝓡∂ (n + 1)) η)
    (hd : extDeriv (𝓡∂ (n + 1)) η = W.shortLoopDifferential) :
    (∀ (w : List (ι ⊕ ι)) (x : P.M), V.loopCoefficient w x ![] • W.shortLoopDifferential x = 0) ↔
      ∀ (w : List (ι ⊕ ι)) (f : P.M → ℝ), ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ f →
        (∀ x ∈ (𝓡∂ (n + 1)).boundary P.M, ∀ᶠ y in 𝓝 x, f y = 0) →
          integral (𝓡∂ (n + 1)) P.orientation (fun x => V.loopCoefficient w x
              (![] : Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) •
            wedgeOne (𝓡∂ (n + 1)) (ContinuousLinearMap.mul ℝ ℝ)
              (Manifold.differential (𝓡∂ (n + 1)) f) η x) = 0 := by
  have hzero : integral (𝓡∂ (n + 1)) P.orientation
      (0 : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1)]→L[ℝ] ℝ) = 0 := by
    rw [← zero_smul ℝ (0 : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1)]→L[ℝ] ℝ),
      LocalCohomology.integral_smul_form _ _ _ (by simp), zero_mul]
  refine ⟨fun h w f hf hb => ?_, fun h w => ?_⟩
  · rw [integral_loopCoefficient_smul_wedgeOne V hη w hf hb, hd, neg_eq_zero]
    refine (congrArg _ (funext fun x => ?_)).trans hzero
    rw [h, smul_zero]
    rfl
  have hc : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ fun x => V.loopCoefficient w x
      (![] : Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) := fun x =>
    contMDiffAt_const.congr_of_eventuallyEq ((IsLocallyConstant.iff_eventually_eq _).1
      (V.isLocallyConstant_loopCoefficient w) x)
  have hT := hη.extDeriv.fun_smul hc
  rw [hd] at hT
  suffices hint : ∀ x ∈ (𝓡∂ (n + 1)).interior P.M, V.loopCoefficient w x
      (![] : Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) • W.shortLoopDifferential x = 0 from
    fun x => (hT.isSmoothFormOn Set.univ).eq_of_dense isOpen_univ isSmoothFormOn_zero
      (𝓡∂ (n + 1)).dense_interior (fun y hy => hint y hy.2) (Set.mem_univ x)
  intro x hx
  have hxb : x ∉ (𝓡∂ (n + 1)).boundary P.M := fun hb =>
    ((𝓡∂ (n + 1)).disjoint_interior_boundary (M := P.M)).le_bot ⟨hx, hb⟩
  obtain ⟨φ, hφ0, hφ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡∂ (n + 1)) (n := ⊤)
    ((𝓡∂ (n + 1)).isClosed_boundary (M := P.M) (n := ∞) (by simp)) (isClosed_singleton (x := x))
    (Set.disjoint_singleton_right.2 hxb)
  have h1 := apply_eq_zero_of_forall_integral_fun_smul P.orientation
    finrank_euclideanSpace_fin.symm (hT.fun_smul φ.contMDiff) (x := x)
      (mem_interior_target (mem_extChartAt_source x) hxb) fun g hg => ?_
  · have hφx : φ x = 1 := hφ1.self_of_nhdsSet x rfl
    rwa [hφx, one_smul] at h1
  · have hf : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ fun y => g y * φ y := hg.mul φ.contMDiff
    have hb : ∀ y ∈ (𝓡∂ (n + 1)).boundary P.M, ∀ᶠ z in 𝓝 y, g z * φ z = 0 := fun y hy =>
      (hφ0.filter_mono (nhds_le_nhdsSet hy)).mono fun z hz => by rw [hz, mul_zero]
    have h2 := h w _ hf hb
    rw [integral_loopCoefficient_smul_wedgeOne V hη w hf hb, hd, neg_eq_zero] at h2
    refine (congrArg _ (funext fun y => ?_)).trans h2
    rw [smul_smul]

end FieldTheoryResults.BVBFV.ResidualSpace
