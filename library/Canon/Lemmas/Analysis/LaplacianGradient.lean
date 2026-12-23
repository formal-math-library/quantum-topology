/-
The gradient estimate for the Laplacian on Euclidean spaces.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ClosedForm.SubmeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The gradient estimate for the Laplacian

The derivative of a function at the centre of a ball is bounded by the function and its Laplacian.
For a unit vector `e` the odd part of the function in the direction of `e` is compared with a
quadratic function on half of the ball.

## Main results

* `LaplacianDecay.norm_fderiv_le_of_contDiffOn`: the estimate.
* `LaplacianDecay.laplacian_fderiv`: the Laplacian commutes with the derivative.
-/

open Filter InnerProductSpace Laplacian Metric Module Set
open scoped ContDiff Topology

noncomputable section

namespace LaplacianDecay

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}

/-- The Laplacian as a sum of second derivatives. -/
theorem laplacian_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (f : E → F) (x : E) :
    Δ f x = ∑ i, fderiv ℝ (fderiv ℝ f) x (b i) (b i) := by
  simp [laplacian_eq_iteratedFDeriv_orthonormalBasis f b, iteratedFDeriv_two_apply]

/-- The Laplacian commutes with the derivative. -/
theorem laplacian_fderiv (hf : ContDiff ℝ 3 f) (x : E) : Δ (fderiv ℝ f) x = fderiv ℝ (Δ f) x := by
  have h1 : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ f)) := h1.fderiv_right (by norm_num)
  have h3 (a b y : E) : HasFDerivAt (fun y => fderiv ℝ (fderiv ℝ f) y a b)
      (((fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y).flip a).flip b) y := by
    simpa using (((h2.differentiable one_ne_zero) y).hasFDerivAt.clm_apply
      (hasFDerivAt_const a y)).clm_apply (hasFDerivAt_const b y)
  have h4 (a b v : E) : fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v a b =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v b a := by
    have h5 : (fun y => fderiv ℝ (fderiv ℝ f) y a b) = fun y => fderiv ℝ (fderiv ℝ f) y b a :=
      funext fun y => ((hf.of_le (m := 2) (by norm_num)).contDiffAt.isSymmSndFDerivAt (by simp)).eq
        a b
    have h6 := (h3 a b x).unique (h5 ▸ h3 b a x)
    simpa using congrArg (fun A => A v) h6
  have h5 (a b : E) : fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x a b =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x b a :=
    (h1.contDiffAt.isSymmSndFDerivAt (by simp)).eq a b
  let b := stdOrthonormalBasis ℝ E
  have h6 : Δ f = fun y => ∑ i, fderiv ℝ (fderiv ℝ f) y (b i) (b i) :=
    funext fun y => laplacian_eq_sum b f y
  ext v
  rw [h6, (HasFDerivAt.fun_sum fun i _ => h3 (b i) (b i) x).fderiv, laplacian_eq_sum b]
  simp [h5 _ v, h4 _ v]

/-- The Laplacian is invariant under isometries. -/
theorem laplacian_comp_isometry (L : E ≃ₗᵢ[ℝ] E) (f : E → F) (a y : E) :
    Δ (fun y => f (a + L y)) y = Δ f (a + L y) := by
  have h1 : iteratedFDeriv ℝ 2 (fun y => f (a + L y)) y =
      (iteratedFDeriv ℝ 2 f (a + L y)).compContinuousLinearMap
        fun _ => (L.toContinuousLinearEquiv : E →L[ℝ] E) := by
    have h2 := L.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right (fun y => f (a + y))
      uniqueDiffOn_univ (mem_univ (L y)) 2
    simp only [iteratedFDerivWithin_univ, preimage_univ] at h2
    refine h2.trans ?_
    rw [iteratedFDeriv_comp_add_left]
    rfl
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f ((stdOrthonormalBasis ℝ E).map L),
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  dsimp only
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine congrArg _ (funext fun j => ?_)
  fin_cases j <;> simp

/-- The Laplacian of the squared norm. -/
theorem laplacian_norm_sq (x : E) : Δ (fun y : E => ‖y‖ ^ 2) x = 2 * finrank ℝ E := by
  have h : fderiv ℝ (fun y : E => ‖y‖ ^ 2) = ⇑((2 : ℝ) • innerSL ℝ (E := E)) := funext fun z => by
    ext v
    simp [(hasStrictFDerivAt_norm_sq z).hasFDerivAt.fderiv]
  rw [laplacian_eq_sum (stdOrthonormalBasis ℝ E), h, ContinuousLinearMap.fderiv]
  have h1 (i : Fin (finrank ℝ E)) : ((2 : ℝ) • innerSL ℝ (E := E)) (stdOrthonormalBasis ℝ E i)
      (stdOrthonormalBasis ℝ E i) = 2 := by
    change 2 * inner ℝ (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) = 2
    simp
  rw [Finset.sum_congr rfl fun i _ => h1 i]
  simp [mul_comm]

/-- The Laplacian of a quadratic function of one coordinate. -/
private theorem laplacian_inner_mul (e : E) (r : ℝ) (x : E) :
    Δ (fun y : E => inner ℝ e y * (r - inner ℝ e y)) x = -2 * ‖e‖ ^ 2 := by
  have h1 (y : E) : HasFDerivAt (fun y : E => inner ℝ e y) (innerSL ℝ e) y :=
    (innerSL ℝ e).hasFDerivAt
  have h : fderiv ℝ (fun y : E => inner ℝ e y * (r - inner ℝ e y)) =
      fun y => (r - 2 * inner ℝ e y) • innerSL ℝ e := funext fun y => by
    rw [((h1 y).fun_mul ((h1 y).const_sub r)).fderiv]
    ext v
    simp
    ring
  have h2 (y : E) : HasFDerivAt (fun y : E => (r - 2 * inner ℝ e y) • innerSL ℝ e)
      ((-((2 : ℝ) • innerSL ℝ e)).smulRight (innerSL ℝ e)) y :=
    HasFDerivAt.smul_const (F := E →L[ℝ] ℝ) (((h1 y).const_mul 2).const_sub r) (innerSL ℝ e)
  rw [laplacian_eq_sum (stdOrthonormalBasis ℝ E), h, (h2 x).fderiv,
    ← (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_left e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [sq]
  ring

/-- The derivative of a real function at the centre of a ball. -/
private theorem fderiv_apply_le {f : E → ℝ} {r M N : ℝ} {U : Set E} (hr : 0 < r) (hU : IsOpen U)
    (hx : closedBall x r ⊆ U) (hf : ContDiffOn ℝ 2 f U) (hM : ∀ y ∈ closedBall x r, |f y| ≤ M)
    (hN : ∀ y ∈ closedBall x r, |Δ f y| ≤ N) {e : E} (he : ‖e‖ = 1) :
    fderiv ℝ f x e ≤ finrank ℝ E * M / r + N * r / 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x (mem_closedBall_self hr.le))
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN x (mem_closedBall_self hr.le))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨A, hA⟩ : ∃ A, A = 2 * M / r ^ 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = finrank ℝ E * A + N + 2 * ε / r := ⟨_, rfl⟩
  let R : E ≃ₗᵢ[ℝ] E := (ℝ ∙ e)ᗮ.reflection
  let v (y : E) : ℝ := f (x + y) - f (x + R y)
  let ψ (y : E) : ℝ := A * ‖y‖ ^ 2 + B * (inner ℝ e y * (r - inner ℝ e y))
  have hv : ∀ y ∈ closedBall (0 : E) r, 0 ≤ inner ℝ e y → v y ≤ ψ y := by
    intro y hy hy0
    by_contra! hlt
    have hc : Continuous fun y : E => inner ℝ e y := by fun_prop
    have hR (y : E) (hy : y ∈ closedBall (0 : E) r) :
        x + y ∈ closedBall x r ∧ x + R y ∈ closedBall x r := by
      rw [mem_closedBall_zero_iff] at hy
      constructor <;> rw [mem_closedBall_iff_norm, add_sub_cancel_left]
      · exact hy
      · rwa [LinearIsometryEquiv.norm_map]
    have hv2 (y : E) (hy : y ∈ closedBall (0 : E) r) : ContDiffAt ℝ 2 (fun y => f (x + y)) y ∧
        ContDiffAt ℝ 2 (fun y => f (x + R y)) y := by
      constructor
      · exact (hf.contDiffAt (hU.mem_nhds (hx (hR y hy).1))).comp y (by fun_prop)
      · exact (hf.contDiffAt (hU.mem_nhds (hx (hR y hy).2))).comp y
          (contDiffAt_const.add R.contDiff.contDiffAt)
    have hψ1 : ContDiff ℝ 2 fun y : E => inner ℝ e y * (r - inner ℝ e y) :=
      (contDiff_const.inner ℝ contDiff_id).mul
        (contDiff_const.sub (contDiff_const.inner ℝ contDiff_id))
    have hψ2 : ContDiff ℝ 2 fun y : E => ‖y‖ ^ 2 := contDiff_norm_sq ℝ
    have hψ : ContDiff ℝ 2 ψ := (contDiff_const.mul hψ2).add (contDiff_const.mul hψ1)
    obtain ⟨z, ⟨hz, hz0⟩, hmax⟩ := ((isCompact_closedBall (0 : E) r).inter_right
      (isClosed_Ici.preimage hc)).exists_isMaxOn (f := fun y => v y - ψ y) ⟨y, hy, hy0⟩ (by
        refine ContinuousOn.sub (fun y hy => ?_) hψ.continuous.continuousOn
        exact ((hv2 y hy.1).1.sub (hv2 y hy.1).2).continuousAt.continuousWithinAt)
    have h1 : 0 < v z - ψ z := (sub_pos.2 hlt).trans_le (hmax ⟨hy, hy0⟩)
    have hA0 : 0 ≤ A := by rw [hA]; positivity
    have hB0 : 0 ≤ B := by rw [hB]; positivity
    have hzr := mem_closedBall_zero_iff.1 hz
    have ht : 0 ≤ inner ℝ e z * (r - inner ℝ e z) := by
      have h2 := real_inner_le_norm e z
      rw [he, one_mul] at h2
      exact mul_nonneg hz0 (by linarith)
    have hψ0 : A * ‖z‖ ^ 2 ≤ ψ z := le_add_of_nonneg_right (mul_nonneg hB0 ht)
    obtain hz1 | hz1 := hzr.eq_or_lt
    · have h2 : A * r ^ 2 = 2 * M := by rw [hA]; field_simp
      have h3 := abs_le.1 (hM _ (hR z hz).1)
      have h4 := abs_le.1 (hM _ (hR z hz).2)
      rw [hz1, h2] at hψ0
      simp only [v] at h1
      linarith
    obtain hz2 | hz2 := (show 0 ≤ inner ℝ e z from hz0).eq_or_lt
    · have h2 : R z = z := Submodule.reflection_mem_subspace_eq_self
        (Submodule.mem_orthogonal_singleton_iff_inner_right.2 hz2.symm)
      have h3 : 0 ≤ A * ‖z‖ ^ 2 := by positivity
      simp only [v, h2, sub_self] at h1
      linarith
    have h2 : IsLocalMax ((fun y => f (x + y)) - (fun y => f (x + R y)) - ψ) z :=
      hmax.isLocalMax (inter_mem (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz1))
        ball_subset_closedBall) (mem_of_superset ((isOpen_Ioi.preimage hc).mem_nhds hz2)
          fun y (hy : 0 < inner ℝ e y) => hy.le))
    have hv3 : ContDiffAt ℝ 2 ((fun y => f (x + y)) - fun y => f (x + R y)) z :=
      (hv2 z hz).1.sub (hv2 z hz).2
    have h3 := h2.laplacian_nonpos (hv3.sub hψ.contDiffAt)
    have h4 : Δ ψ z = A * (2 * finrank ℝ E) + B * (-2 * ‖e‖ ^ 2) := by
      have h5 : Δ ψ z = _ := ((contDiff_const.smul hψ2).contDiffAt (x := z)).laplacian_add
        (f₁ := A • fun y : E => ‖y‖ ^ 2) ((contDiff_const.smul hψ1).contDiffAt)
        (f₂ := B • fun y : E => inner ℝ e y * (r - inner ℝ e y))
      rw [h5, laplacian_smul _ hψ2.contDiffAt, laplacian_smul _ hψ1.contDiffAt, laplacian_norm_sq,
        laplacian_inner_mul, smul_eq_mul, smul_eq_mul]
    have h8 : Δ (fun y => f (x + y)) z = Δ f (x + z) := laplacian_comp_isometry (.refl ℝ E) f x z
    rw [he] at h4
    rw [hv3.laplacian_sub hψ.contDiffAt,
      (hv2 z hz).1.laplacian_sub (hv2 z hz).2, h4, h8, laplacian_comp_isometry] at h3
    have h5 := abs_le.1 (hN _ (hR z hz).1)
    have h6 := abs_le.1 (hN _ (hR z hz).2)
    have h7 : 0 < 2 * ε / r := by positivity
    rw [hB] at h3
    linarith
  have hw (t : ℝ) : v (t • e) - ψ (t • e) =
      f (x + t • e) - f (x + t • -e) - (A * t ^ 2 + B * (t * (r - t))) := by
    have h1 : R e = -e := Submodule.reflection_orthogonalComplement_singleton_eq_neg e
    simp [v, ψ, h1, norm_smul, he, inner_smul_right]
  have h1 : HasDerivAt (fun t : ℝ => v (t • e) - ψ (t • e)) (2 * fderiv ℝ f x e - B * r) 0 := by
    have h2 (e : E) : HasDerivAt (fun t : ℝ => f (x + t • e)) (fderiv ℝ f x e) 0 := by
      have h3 : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
      exact (((hf.contDiffAt (hU.mem_nhds (hx (mem_closedBall_self hr.le)))).differentiableAt
        (by norm_num)).hasFDerivAt).comp_hasDerivAt_of_eq 0 h3 (by simp)
    have h3 : HasDerivAt (fun t : ℝ => A * t ^ 2 + B * (t * (r - t))) (B * r) 0 := by
      have h4 := hasDerivAt_id (0 : ℝ)
      exact (((h4.pow 2).const_mul A).add ((h4.mul (h4.const_sub r)).const_mul B)).congr_deriv
        (by simp)
    rw [funext hw]
    refine (((h2 e).sub (h2 (-e))).sub h3).congr_deriv ?_
    rw [map_neg]
    ring
  have h2 : 2 * fderiv ℝ f x e - B * r ≤ 0 := by
    refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope_zero.1 h1).mono_left
      (nhdsWithin_mono _ (fun t ht => ne_of_gt ht : Ioi (0 : ℝ) ⊆ {0}ᶜ))) ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    have h3 := hv (t • e) (by simpa [norm_smul, he, abs_of_pos ht.1] using ht.2.le)
      (by simpa [inner_smul_right, he] using ht.1.le)
    have h4 : v ((0 : ℝ) • e) - ψ ((0 : ℝ) • e) = 0 := by rw [hw]; simp
    rw [zero_add, h4, sub_zero, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ht.1.le) (sub_nonpos.2 h3)
  have h3 : B * r = 2 * (finrank ℝ E * M / r + N * r / 2 + ε) := by
    rw [hB, hA]
    field_simp
  linarith

/-- **The derivative at the centre of a ball** is bounded by the function and its Laplacian. -/
theorem norm_fderiv_le_of_contDiffOn {r M N : ℝ} {U : Set E} (hr : 0 < r) (hU : IsOpen U)
    (hx : closedBall x r ⊆ U) (hf : ContDiffOn ℝ 2 f U) (hM : ∀ y ∈ closedBall x r, ‖f y‖ ≤ M)
    (hN : ∀ y ∈ closedBall x r, ‖Δ f y‖ ≤ N) :
    ‖fderiv ℝ f x‖ ≤ finrank ℝ E * M / r + N * r / 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (mem_closedBall_self hr.le))
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN x (mem_closedBall_self hr.le))
  have hf' (y : E) (hy : y ∈ closedBall x r) : ContDiffAt ℝ 2 f y :=
    hf.contDiffAt (hU.mem_nhds (hx hy))
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun e he => ?_
  obtain ⟨l, hl, hle⟩ := exists_dual_vector'' ℝ (fderiv ℝ f x e)
  have hl' (v : F) : |l v| ≤ ‖v‖ :=
    (l.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v) hl)
  have h1 := fderiv_apply_le (f := l ∘ f) hr hU hx (l.contDiff.comp_contDiffOn hf)
    (fun y hy => (hl' _).trans (hM y hy)) (fun y hy => by
      rw [(hf' y hy).laplacian_CLM_comp_left]
      exact (hl' _).trans (hN y hy)) he
  have h2 := (hf' x (mem_closedBall_self hr.le)).differentiableAt (by norm_num)
  rwa [fderiv_comp x l.differentiableAt h2, l.fderiv, ContinuousLinearMap.comp_apply, hle] at h1

end LaplacianDecay
