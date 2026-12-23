/-
The sign in the symmetry of a propagator under the exchange of the two points.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.SphereLimit
import Canon.Lemmas.Manifold.IntervalPairs
import Canon.Lemmas.FieldTheoryResults.BVBFV.SwapPairs

/-!
# The sign of the symmetry of propagators

The integral of a propagator over small spheres of first points tends to `1`, over small spheres of
second points to `(-1) ^ d`, and that of a form which is smooth at the diagonal to `0`.  So the only
number `c` for which `η - c T*η` can be smooth at the diagonal is `(-1) ^ d`.

## Main results

* `BVBFV.tendsto_integral_spherePair_of_contDiffAt`: the integrals of a smooth form.
* `BVBFV.IsPropagator.eq_neg_one_pow`: the sign.
-/

open Set Filter Module Metric
open scoped Manifold ContDiff Topology
open Manifold FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- The integral over the sphere of the pull-back by a constant map is zero. -/
theorem integral_pullback_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (p : V)
    (b : (y : V) → TangentSpace 𝓘(ℝ, V) y [⋀^Fin n]→L[ℝ] ℝ) :
    integral (𝓡 n) (sphereOrientation n) (pullback (𝓡 n) 𝓘(ℝ, V)
      (fun _ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => p) b) = 0 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  rcases n with - | n
  · rw [IntervalForms.integral_sphereZero, sub_eq_zero]
    exact congrArg (b p) (funext fun i => i.elim0)
  · have h : pullback (𝓡 (n + 1)) 𝓘(ℝ, V)
        (fun _ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1 => p) b =
          (0 : ℝ) • pullback (𝓡 (n + 1)) 𝓘(ℝ, V) (fun _ => p) b := by
      refine funext fun u => ContinuousAlternatingMap.ext fun v => ?_
      rw [pullback_apply, mfderiv_const]
      exact (ContinuousAlternatingMap.map_coord_zero _ 0 rfl).trans (zero_mul _).symm
    rw [h, LocalCohomology.integral_smul_form _ _ _ finrank_euclideanSpace_fin.symm, zero_mul]

/-- **A form that is smooth at the diagonal has vanishing integrals over small spheres.** -/
theorem tendsto_integral_spherePair_of_contDiffAt {x : P.M} (hx : (𝓡∂ (n + 1)).IsInteriorPoint x)
    {D : P.PairForm n}
    (hD : ContDiffAt ℝ ∞ (formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x, x) D)
      (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x, x) (x, x))) :
    Tendsto (fun r => integral (𝓡 n) (sphereOrientation n)
      (pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P x r) D)) (𝓝[>] 0) (𝓝 0) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  set e := extChartAt (𝓡∂ (n + 1)) x
  set b := formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x, x) D
  have hc : extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x, x) (x, x) = (e x, e x) := by
    rw [extChartAt_prod]
    rfl
  rw [hc] at hD
  obtain ⟨W, hW, hbW⟩ := contDiffAt_zero.1 (hD.of_le zero_le)
  have hW' : {a | (a, e x) ∈ W} ∈ 𝓝 (e x) :=
    (Continuous.prodMk_left (e x)).continuousAt.preimage_mem_nhds hW
  obtain ⟨δ, hδ, hball⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem hW'
    (isOpen_interior.mem_nhds ((𝓡∂ (n + 1)).isInteriorPoint_iff.1 hx) :
      interior e.target ∈ 𝓝 (e x)))
  set R : ℝ × EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) :=
    fun q => (e x + q.1 • q.2, e x)
  have hR : ContDiff ℝ ∞ R := (contDiff_const.add (contDiff_fst.smul contDiff_snd)).prodMk
    contDiff_const
  have hmem : ∀ r ∈ Icc 0 δ, ∀ v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      e x + r • (v : EuclideanSpace ℝ (Fin (n + 1))) ∈ closedBall (e x) δ := fun r hr v => by
    simp [norm_smul, abs_of_nonneg hr.1, hr.2]
  have hG := continuousOn_integral_pullback_sphere finrank_euclideanSpace_fin.symm hR hbW
    fun r hr v => (hball (hmem r hr v)).1
  set G : ℝ → ℝ := fun r => integral (𝓡 n) (sphereOrientation n)
    (pullback (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
      (fun v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => R (r, v)) b)
  have hG0 : G 0 = 0 := by
    have hf : (fun v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => R (0, v)) =
        fun _ => (e x, e x) := funext fun v => by simp [R]
    exact (congrArg (fun f => integral (𝓡 n) (sphereOrientation n) (pullback (𝓡 n)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) f b)) hf).trans
        (integral_pullback_const _ b)
  have hlim : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have h := hG 0 (left_mem_Icc.2 hδ.le)
    rw [ContinuousWithinAt, hG0] at h
    exact h.mono_left (nhdsWithin_le_iff.2
      (mem_of_superset (Ioo_mem_nhdsGT hδ) fun t ht => ⟨ht.1.le, ht.2.le⟩))
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  refine congrArg (integral (𝓡 n) (sphereOrientation n)) (funext fun u => ?_)
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hRu : MDifferentiableAt (𝓡 n)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
      (fun v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => R (r, v)) u :=
    ((hR.comp (contDiff_const.prodMk contDiff_id)).contMDiff.comp
      (contMDiff_coe_sphere (n := n) (m := ∞))).mdifferentiableAt (by simp)
  have h := BoundaryKernel.pullback_symm_comp (η := D) hRu
    (hball (hmem r ⟨hr.1.le, hr.2.le⟩ u)).2 (hball (mem_closedBall_self hδ.le)).2 v
  rw [show spherePair P x r = fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
    (e.symm (R (r, u)).1, e.symm (R (r, u)).2) from
      funext fun u => Prod.ext rfl (extChartAt_to_inv x).symm]
  exact h.symm

/-- **The sign of the symmetry of a propagator.**  If `η - c T*η` extends smoothly to a point of the
diagonal in the interior, `c` is `(-1) ^ d`. -/
theorem IsPropagator.eq_neg_one_pow {repA : ∀ p, P.cohomologyA p →ₗ[ℝ] P.closedA p}
    {repB : ∀ p, P.cohomologyB p →ₗ[ℝ] P.closedB p} {η : P.PairForm n}
    (h : IsPropagator P repA repB η) {x : P.M} (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) {c : ℝ}
    {D : P.PairForm n}
    (hD : ContDiffAt ℝ ∞ (formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x, x) D)
      (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x, x) (x, x)))
    (hval : ∀ z : P.M × P.M, z.1 ≠ z.2 → ∀ w,
      D z w = η z w - c * η z.swap fun i => ((w i).2, (w i).1)) : c = (-1) ^ (n + 1) := by
  have h0 := (tendsto_integral_spherePair_of_contDiffAt hx hD).const_mul (chartSign P x)
  have h1 := (h.2.2.2.2 x hx).sub
    ((tendsto_integral_spherePair_transposeForm h.1 hx (h.2.2.2.2 x hx)).const_mul c)
  have h2 := tendsto_nhds_unique (h0.congr' ?_) h1
  · have h3 : ((-1 : ℝ) ^ (n + 1)) * (-1) ^ (n + 1) = 1 := by
      rw [← mul_pow]
      norm_num
    linear_combination (-1 : ℝ) ^ (n + 1) * h2 - c * h3
  · filter_upwards [eventually_contMDiff_spherePair hx] with r hr
    set g := spherePair P x r
    have hs : ∀ {θ : P.PairForm n}, IsSmoothOnTwoPoints P θ →
        IsSmoothForm (𝓡 n) (pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) g θ) := fun hθ =>
      isSmoothForm_of_forall_contDiffWithinAt fun u => contDiffWithinAt_formInChart_pullback
        (Eventually.of_forall fun u' => hr.1 u') (hθ.contDiffWithinAt _ (hr.2 u))
    have hadd := integral_add_of_continuousInCharts (𝓡 n) (sphereOrientation n)
      (hs h.1).continuousInCharts
      ((smoothForms (𝓡 n) _ n).smul_mem (-c)
        (hs (isSmoothOnTwoPoints_transposeForm h.1))).continuousInCharts
      finrank_euclideanSpace_fin.symm
    rw [LocalCohomology.integral_smul_form _ _ _ finrank_euclideanSpace_fin.symm] at hadd
    have hg : pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) g D = fun u =>
        pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) g η u +
          (-c • pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) g (transposeForm η)) u := by
      refine funext fun u => ContinuousAlternatingMap.ext fun v => ?_
      rw [pullback_apply, hval _ (hr.2 u), ← transposeForm_apply, sub_eq_add_neg, ← neg_mul]
      rfl
    rw [hg, hadd]
    ring

end BVBFV
