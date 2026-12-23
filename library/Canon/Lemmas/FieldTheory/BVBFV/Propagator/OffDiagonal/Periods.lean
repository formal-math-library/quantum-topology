/-
The periods of closed kernels off the diagonal.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.MirrorPeriods
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Opposite
import Canon.Lemmas.Manifold.LocalCohomology.ProductAnnihilator

/-!
# Closed kernels off the diagonal

The difference of two propagators for the same representatives is a closed form on the pairs of
distinct points.  Its periods on the boundary vanish if one of the two test forms is the restriction
of a closed form on the manifold, whether it extends over the diagonal or not.

## Main definitions

* `BVBFV.IsClosedKernel`: such a difference.

## Main results

* `BVBFV.IsClosedKernel.integral_eq_zero`: the periods.
* `BVBFV.IsClosedKernel.opposite`: the two points exchanged.
-/

open Set Filter Module Metric
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- The difference of two propagators for the same representatives, which need not extend over the
diagonal: a closed form on the pairs of distinct points with the boundary conditions and zero
integrals over small spheres in either point. -/
structure IsClosedKernel (P : PolarisedManifold n) (δ : P.PairForm n) : Prop where
  /-- It is smooth. -/
  smooth : ∀ z : P.M × P.M, z.1 ≠ z.2 → ContDiffWithinAt ℝ ∞
    (formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z δ) (range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))))
      (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z z)
  /-- It is closed. -/
  closed : ∀ z : P.M × P.M, z.1 ≠ z.2 →
    extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) δ z = 0
  /-- The condition in the first point. -/
  fst : ∀ z ∈ P.aPart, ∀ x, P.incl z ≠ x → pullback ((𝓡 n).prod (𝓡∂ (n + 1)))
    ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map P.incl id) δ (z, x) = 0
  /-- The condition in the second point. -/
  snd : ∀ x, ∀ y ∈ P.bPart, x ≠ P.incl y → pullback ((𝓡∂ (n + 1)).prod (𝓡 n))
    ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map id P.incl) δ (x, y) = 0
  /-- The spheres of first points. -/
  sphere : ∀ y, (𝓡∂ (n + 1)).IsInteriorPoint y → Tendsto (fun r => chartSign P y *
    integral (𝓡 n) (sphereOrientation n) (pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (spherePair P y r) δ)) (𝓝[>] 0) (𝓝 0)
  /-- The spheres of second points. -/
  sphere' : ∀ y, (𝓡∂ (n + 1)).IsInteriorPoint y → Tendsto (fun r => chartSign P y *
    integral (𝓡 n) (sphereOrientation n) (pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (spherePair P y r) (transposeForm δ))) (𝓝[>] 0) (𝓝 0)

/-- The integral over first points on the boundary. -/
theorem integral_slice_eq_zero {η : P.PairForm n}
    (hη : ∀ z : P.M × P.M, z.1 ≠ z.2 → ContDiffWithinAt ℝ ∞
      (formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z η)
        (range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))))
        (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z z))
    (hdη : ∀ z : P.M × P.M, z.1 ≠ z.2 → extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η z = 0)
    {x : P.M} (hx : (𝓡∂ (n + 1)).IsInteriorPoint x)
    (hlim : Tendsto (fun r => chartSign P x * integral (𝓡 n) (sphereOrientation n)
      (pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P x r) η)) (𝓝[>] 0) (𝓝 0)) :
    integral (𝓡 n) P.boundaryOrientation
      (pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun y => (P.incl y, x)) η) = 0 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  set ι : P.M → P.M × P.M := fun y => (y, x)
  set e := extChartAt (𝓡∂ (n + 1)) x
  set c₀ := e x
  have hι : ContMDiff (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞ ι :=
    contMDiff_id.prodMk contMDiff_const
  set θ := pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ι η
  have hθ : ∀ y, y ≠ x → ContDiffWithinAt ℝ ∞ (formInChartB (𝓡∂ (n + 1)) y θ)
      (range (𝓡∂ (n + 1))) (extChartAt (𝓡∂ (n + 1)) y y) := fun y hy =>
    contDiffWithinAt_formInChart_pullback (Eventually.of_forall fun y' => hι y') (hη _ hy)
  have hdθ : ∀ y, y ≠ x → extDeriv (𝓡∂ (n + 1)) θ y =
      (0 : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin (n + 1)]→L[ℝ] ℝ) y := fun y hy => by
    rw [extDeriv_pullback_apply (Eventually.of_forall fun y' => hι y')
      ((hη (ι y) hy).differentiableWithinAt (show (∞ : WithTop ℕ∞) ≠ 0 by simp))]
    exact BoundaryKernel.pullback_eq_zero_apply (hdη _ hy)
  obtain ⟨δ, hδ, hball⟩ := nhds_basis_closedBall.mem_iff.1
    (isOpen_interior.mem_nhds ((𝓡∂ (n + 1)).isInteriorPoint_iff.1 hx))
  have hL : Tendsto (fun r : ℝ => frameSign (P.orientation.toFun x) (fun i =>
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) :
          EuclideanSpace ℝ (Fin (n + 1)))) *
      integral (𝓡 n) (sphereOrientation n)
        (pullback (𝓡 n) (𝓡∂ (n + 1)) (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
          e.symm (c₀ + r • (u : EuclideanSpace ℝ (Fin (n + 1))))) θ)) (𝓝[>] 0) (𝓝 0) := by
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have hg : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞
        fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
          e.symm (c₀ + r • (u : EuclideanSpace ℝ (Fin (n + 1)))) :=
      (contMDiffOn_extChartAt_symm x).comp_contMDiff (contMDiff_const.add
        ((contMDiff_const : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞
          fun _ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => r).smul contMDiff_coe_sphere))
        fun u => interior_subset (hball (by simp [c₀, e, norm_smul, abs_of_pos hr.1, hr.2.le]))
    rw [← pullback_comp (hι.mdifferentiable (by simp)) (hg.mdifferentiable (by simp))]
    rfl
  rw [show (fun y : P.N => (P.incl y, x)) = ι ∘ P.incl from rfl,
    pullback_comp (hι.mdifferentiable (by simp)) (P.smooth_incl.mdifferentiable (by simp)),
    BoundaryKernel.integral_boundary_eq_add P.isBoundary P.smooth_incl hx hθ isSmoothForm_zero
      hdθ hL, add_zero]
  exact BoundaryKernel.integral_eq_zero _ fun _ => rfl

/-- **The periods of a closed kernel vanish** if the second form is closed on the manifold. -/
theorem IsClosedKernel.integral_eq_zero {δ : P.PairForm n} (h : IsClosedKernel P δ) {p q : ℕ}
    (hpq : p + q = n) {ψ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ}
    (hψ : IsSmoothForm (𝓡 n) ψ) (hψd : extDeriv (𝓡 n) ψ = 0) (hψA : ∀ y ∈ P.aPart, ψ y = 0)
    {Φ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hΦ : IsSmoothForm (𝓡∂ (n + 1)) Φ) (hΦd : extDeriv (𝓡∂ (n + 1)) Φ = 0)
    {φ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ}
    (hφA : ∀ y ∈ P.aPart, φ y = pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Φ y)
    (hφ : ∀ y ∉ P.aPart, φ y = 0) :
    integral ((𝓡 n).prod (𝓡 n)) (P.boundaryOrientation.prod P.boundaryOrientation)
      (wedgeForms (wedgeForms
        (pullback ((𝓡 n).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map P.incl P.incl) δ)
        (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.fst ψ))
        (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd φ)) = 0 := by
  set I₂ := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  have hσ := (contMDiff_swap (P := P)).mdifferentiable (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have hsw : ∀ z : P.M × P.M, z.1 ≠ z.2 → ContDiffWithinAt ℝ ∞
      (formInChartB I₂ z (transposeForm δ)) (range I₂) (extChartAt I₂ z z) := fun z hz =>
    contDiffWithinAt_formInChart_pullback (Eventually.of_forall fun z' => contMDiff_swap z')
      (h.smooth z.swap hz.symm)
  have hswd : ∀ z : P.M × P.M, z.1 ≠ z.2 → extDeriv I₂ (transposeForm δ) z = 0 := fun z hz => by
    rw [extDeriv_transposeForm (h.smooth z.swap hz.symm)]
    exact BoundaryKernel.pullback_eq_zero_apply (h.closed _ hz.symm)
  have key := BoundaryKernel.integral_kernel_eq (χ := (0 : P.PairForm (n + 1))) (c := 0)
    P.isBoundary P.smooth_incl P.isClopen_aPart h.smooth isSmoothForm_zero
    ((extDerivLinear I₂ (P.M × P.M) (n + 1)).map_zero) h.closed
    (fun x y hy hxy => h.snd x y hy hxy) (fun x y _ => BoundaryKernel.pullback_eq_zero_apply rfl)
    (fun x hx => by
      have hN : ContMDiff (𝓡 n) I₂ ∞ fun y : P.N => (P.incl y, x) :=
        P.smooth_incl.prodMk contMDiff_const
      have h1 := integral_slice_eq_zero hsw hswd hx (h.sphere' x hx)
      rw [transposeForm, ← pullback_comp hσ (hN.mdifferentiable (by simp))] at h1
      rw [zero_add]
      exact h1.trans (BoundaryKernel.integral_eq_zero _ fun _ =>
        BoundaryKernel.pullback_eq_zero_apply rfl).symm)
    hpq hψ hψd hψA hΦ hΦd hφA hφ
  rw [zero_mul, add_zero, BoundaryKernel.integral_eq_zero (P.boundaryOrientation.prod P.orientation)
    fun z => BoundaryKernel.wedgeForms_eq_zero_left (BoundaryKernel.wedgeForms_eq_zero_left
      (BoundaryKernel.pullback_eq_zero_apply rfl))] at key
  exact (mul_eq_zero.1 key).resolve_left (pow_ne_zero _ (by norm_num))

/-- The kernel with its points exchanged, for the other representations. -/
theorem IsClosedKernel.opposite {δ : P.PairForm n} (h : IsClosedKernel P δ) :
    IsClosedKernel P.opposite (transposeForm δ) where
  smooth z hz := contDiffWithinAt_formInChart_pullback
    (Eventually.of_forall fun z' => contMDiff_swap z') (h.smooth z.swap hz.symm)
  closed z hz := by
    rw [extDeriv_transposeForm (h.smooth z.swap hz.symm)]
    exact BoundaryKernel.pullback_eq_zero_apply (h.closed _ hz.symm)
  fst z hz x hzx := by
    have hd := P.smooth_incl.mdifferentiableAt (x := z) (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
    ext v
    have h0 := (pullback_apply (Prod.map id P.incl) δ (x, z) fun i => ((v i).2, (v i).1)).symm.trans
      (DFunLike.congr_fun (h.snd x z hz hzx.symm) fun i => ((v i).2, (v i).1))
    rw [mfderiv_prodMap mdifferentiableAt_id hd] at h0
    rw [pullback_apply, transposeForm_apply, mfderiv_prodMap hd mdifferentiableAt_id]
    exact h0
  snd x y hy hxy := by
    have hd := P.smooth_incl.mdifferentiableAt (x := y) (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
    ext v
    have h0 := (pullback_apply (Prod.map P.incl id) δ (y, x) fun i => ((v i).2, (v i).1)).symm.trans
      (DFunLike.congr_fun (h.fst y (not_not.1 hy) x hxy.symm) fun i => ((v i).2, (v i).1))
    rw [mfderiv_prodMap hd mdifferentiableAt_id] at h0
    rw [pullback_apply, transposeForm_apply, mfderiv_prodMap mdifferentiableAt_id hd]
    exact h0
  sphere := h.sphere'
  sphere' y hy := by
    have h0 := h.sphere y hy
    rw [← transposeForm_transposeForm δ] at h0
    exact h0

end BVBFV
