/-
The velocity of a flow line, as a solution of the linearised equation.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.FlowVariation
import Canon.Lemmas.Analysis.SemilinearFlow.MaximalRegularity
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Path

/-!
# The velocity of a flow line

The velocity of a solution of a flow equation solves the linearised equation.  If circles act on
everything and are made stable, then no solution of the linearised equation runs along the circles,
and the velocity still gives a solution, unless the flow line stays on one circle.

## Main results

* `SemilinearFlow.eq_zero_of_isSolution`: unique continuation for linear equations.
* `SemilinearFlow.isSolution_velocity`
* `SemilinearFlow.IsCircleAction.eq_zero_of_smul`
* `SemilinearFlow.IsCircleAction.exists_isLinearSolution_velocity`
-/

open Filter Set Topology
open FarTopology.InstantonClosed.Cylinder (IsBddSmooth IsSolution)
open FurtherProofs.InstantonKnot (IsDiagonal eq_of_forall_inner_basis)
open scoped BoundedContinuousFunction RealInnerProductSpace ContDiff

noncomputable section

namespace SemilinearFlow

/-- A bounded function which decreases at a positive rate is zero. -/
private theorem eq_zero_of_hasDerivAt {r A : ℝ → ℝ} (hr : ∀ t, HasDerivAt r (-(A t * r t)) t)
    {a C : ℝ} (ha : 0 < a) (hA : ∀ t, a ≤ A t) (hC : ∀ t, |r t| ≤ C) (t : ℝ) : r t = 0 := by
  have h1 (t : ℝ) : HasDerivAt (fun t => r t ^ 2 * Real.exp (2 * a * t))
      (-(2 * (A t - a) * r t ^ 2 * Real.exp (2 * a * t))) t :=
    (((hr t).pow 2).mul ((((hasDerivAt_id t).const_mul (2 * a)).exp))).congr_deriv (by simp; ring)
  have h2 : Antitone fun t => r t ^ 2 * Real.exp (2 * a * t) :=
    antitone_of_deriv_nonpos (fun t => (h1 t).differentiableAt) fun t => by
      rw [(h1 t).deriv, neg_nonpos]
      have := sub_nonneg.2 (hA t)
      positivity
  have h3 : Tendsto (fun s => C ^ 2 * Real.exp (2 * a * s)) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atBot (by positivity : 0 < 2 * a))).const_mul (C ^ 2)
  have h4 : r t ^ 2 * Real.exp (2 * a * t) ≤ 0 := ge_of_tendsto h3
    ((eventually_le_atBot t).mono fun s hs => (h2 hs).trans (mul_le_mul_of_nonneg_right
      (sq_le_sq' (abs_le.1 (hC s)).1 (abs_le.1 (hC s)).2) (Real.exp_pos _).le))
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (nonpos_of_mul_nonpos_left h4
    (Real.exp_pos _)) (sq_nonneg _))

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ}

/-- **Unique continuation** for linear equations. -/
theorem eq_zero_of_isSolution {B : ℝ → H →L[ℝ] H} (hB : Continuous B) {v v' : ℝ → H}
    (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : Continuous v')
    (hs : IsSolution b lam (fun t => -B t (v t)) v) {t₀ : ℝ} (h0 : v t₀ = 0) (t : ℝ) : v t = 0 := by
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun t => (hv t).continuousAt
  have h1 (t : ℝ) : IsDiagonal b lam (v t) (-B t (v t) - v' t) := fun k => by
    rw [inner_sub_right, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add']
    exact (hs k t).unique (by simpa using (hasDerivAt_const t (b k)).inner ℝ (hv t))
  refine FurtherProofs.InstantonKnot.eq_zero_of_norm_add_le (u := v) (u' := v')
    (w := fun t => -B t (v t) - v' t) ordConnected_univ (fun t _ => ?_) (fun t _ => ?_)
    (fun t _ => ?_) (mem_univ t₀) h0 (mem_univ t)
  · exact (hv t).norm_sq
  · rw [real_inner_comm]
    exact hasDerivAt_inner_of_isDiagonal hv (by fun_prop) h1 t
  · refine ⟨‖B t‖ + 1, ?_⟩
    filter_upwards [hB.norm.continuousAt.eventually_lt_const (lt_add_one ‖B t‖)] with r hr
    rw [add_sub_cancel, norm_neg]
    exact (B r).le_of_opNorm_le hr.le _

variable {J : H →L[ℝ] H} {N : H → H} {U : Set H}

/-- **The velocity of a solution** solves the linearised equation. -/
theorem isSolution_velocity {y y' : ℝ → H} (hy : IsSolution b lam (fun t => -N (y t)) y)
    (hd : ∀ t, HasDerivAt y (y' t) t) (hN : ∀ t, DifferentiableAt ℝ N (y t)) :
    IsSolution b lam (fun t => -fderiv ℝ N (y t) (y' t)) y' := fun k t => by
  have h1 : (fun t => ⟪b k, y' t⟫) = fun t => ⟪b k, -N (y t)⟫ - lam k * ⟪b k, y t⟫ :=
    funext fun t => HasDerivAt.unique
      (by simpa using (hasDerivAt_const t (b k)).inner ℝ (hd t)) (hy k t)
  have h2 : HasDerivAt (fun t => -N (y t)) (-fderiv ℝ N (y t) (y' t)) t :=
    ((hN t).hasFDerivAt.comp_hasDerivAt t (hd t)).neg
  rw [h1]
  exact (by simpa using (hasDerivAt_const t (b k)).inner ℝ h2 :
    HasDerivAt (fun t => ⟪b k, -N (y t)⟫) _ t).sub
    ((by simpa using (hasDerivAt_const t (b k)).inner ℝ (hd t) :
      HasDerivAt (fun t => ⟪b k, y t⟫) _ t).const_mul (lam k))

variable (hJ : IsCircleAction b lam J) (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
  (hU : IsOpen U) (hN : ContDiffOn ℝ ∞ N U)
  (hNJ : ∀ θ, ∀ x ∈ U, rotate J θ x ∈ U ∧ N (rotate J θ x) = rotate J θ (N x)) {y : ℝ → H}
  (hy : IsSolution b lam (fun t => -N (y t)) y) (hyU : ∀ t, y t ∈ U)

include hJ hfin hU hN hNJ hy hyU

/-- **The stable equation has no solutions along the circles**, if the functionals `κ` which make it
stable are positive on their directions. -/
theorem IsCircleAction.eq_zero_of_smul_of_le {c : ℝ} (hc : 0 < c) (hyc : ∀ t, c ≤ ‖J (y t)‖)
    {κ : ℝ → H →L[ℝ] ℝ} {a : ℝ} (ha : 0 < a) (hκ : ∀ t, a ≤ κ t (J (y t))) {w : ℝ →ᵇ H}
    (hw : IsSolution b lam (fun t => -(fderiv ℝ N (y t) (w t) + κ t (w t) • J (y t))) w) {r : ℝ → ℝ}
    (hr : ∀ t, w t = r t • J (y t)) : w = 0 := by
  have h1 := hJ.isSolution_apply_path hfin hU (hN.differentiableOn (by simp)) hNJ hy hyU
  have h2 (t : ℝ) : HasDerivAt r (-(κ t (J (y t)) * r t)) t := by
    obtain ⟨k, hk⟩ : ∃ k, ⟪b k, J (y t)⟫ ≠ 0 := by
      by_contra! h0
      have h3 := hyc t
      rw [eq_of_forall_inner_basis (b := b) (x := J (y t)) (y := 0) (by simpa using h0),
        norm_zero] at h3
      exact hc.not_ge h3
    have h3 : r =ᶠ[𝓝 t] fun s => ⟪b k, w s⟫ / ⟪b k, J (y s)⟫ := by
      filter_upwards [(h1 k t).continuousAt.eventually_ne hk] with s hs
      rw [hr, real_inner_smul_right, mul_div_cancel_right₀ _ hs]
    refine (((hw k t).div (h1 k t) hk).congr_of_eventuallyEq h3).congr_deriv ?_
    rw [div_eq_iff (pow_ne_zero 2 hk)]
    simp only [hr, map_smul, inner_neg_right, inner_add_right, real_inner_smul_right, smul_eq_mul]
    ring
  have h3 (t : ℝ) : |r t| ≤ ‖w‖ / c := by
    rw [le_div_iff₀ hc]
    refine (mul_le_mul_of_nonneg_left (hyc t) (abs_nonneg _)).trans ?_
    rw [← Real.norm_eq_abs, ← norm_smul, ← hr]
    exact w.norm_coe_le_norm t
  ext t
  rw [hr, eq_zero_of_hasDerivAt h2 ha hκ h3, zero_smul]
  rfl

/-- The stable equation has no solutions along the circles. -/
theorem IsCircleAction.eq_zero_of_smul {a : ℝ} (ha : 0 < a) (hya : ∀ t, a ≤ ‖J (y t)‖) {w : ℝ →ᵇ H}
    (hw : IsLinearSolution b lam J N y (fun _ => 0) w) {r : ℝ → ℝ} (hr : ∀ t, w t = r t • J (y t)) :
    w = 0 := by
  refine hJ.eq_zero_of_smul_of_le hfin hU hN hNJ hy hyU ha hya (κ := fun t => innerSL ℝ (J (y t)))
    (pow_pos ha 2) (fun t => ?_) (by simpa [IsLinearSolution, linearTerm] using hw) hr
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  exact pow_le_pow_left₀ ha.le (hya t) 2

/-- **The velocity of a solution** which does not move along a circle only gives a solution of the
stable equation, up to directions of the circle, and its value is at no time such a direction. -/
theorem IsCircleAction.exists_isLinearSolution_velocity (hyb : IsBddSmooth 2 y) {a : ℝ} (ha : 0 < a)
    (hya : ∀ t, a ≤ ‖J (y t)‖) {t₀ : ℝ} (hne : ¬ ∀ t, ∃ θ, y t = rotate J θ (y t₀)) :
    ∃ w : ℝ →ᵇ H, IsLinearSolution b lam J N y (fun _ => 0) w ∧ (∀ r : ℝ, w t₀ ≠ r • J (y t₀)) ∧
      ∃ r : ℝ, HasDerivAt y (w t₀ - r • J (y t₀)) t₀ := by
  have hyc := hyb.continuous
  have hN1 := hN.differentiableOn (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  obtain ⟨A, hA⟩ := (hyb.map J).exists_bound
  have hA0 := (norm_nonneg _).trans (hA 0)
  obtain ⟨-, y', hd, hb⟩ := hyb
  obtain ⟨⟨B, hB⟩, y'', hd', hb'⟩ := id hb
  have h1 := isSolution_velocity hy hd fun t => hN1.differentiableAt (hU.mem_nhds (hyU t))
  have h2 := hJ.isSolution_apply_path hfin hU hN1 hNJ hy hyU
  obtain ⟨w, τ, hw, h3⟩ := hJ.exists_isSolution_add_smul hfin hU hN1 hNJ hyc hy hyU
    (κ := fun _ => 0) (κ' := fun t => innerSL ℝ (J (y t))) continuous_const (by fun_prop)
    (pow_pos ha 2) hA (fun t => ⟨norm_zero.trans_le hA0, (innerSL_apply_norm ℝ _).trans_le (hA t)⟩)
    (fun t => by
      rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
      exact pow_le_pow_left₀ ha.le (hya t) 2)
    (v := .ofNormedAddCommGroup y' hb.continuous B hB) (g := fun _ => 0) (by simpa using h1)
  refine ⟨w, h3, fun r hr => hne ?_, τ t₀, (hd t₀).congr_deriv (by
    rw [hw]
    exact (add_sub_cancel_right _ _).symm)⟩
  -- the velocity is a multiple of that of the circle
  set c := r - τ t₀
  have h4 (t : ℝ) : y' t - c • J (y t) = 0 := by
    refine eq_zero_of_isSolution (b := b) (lam := lam) (B := fun t => fderiv ℝ N (y t))
      ((hN.continuousOn_fderiv_of_isOpen hU (by simp)).comp_continuous hyc hyU)
      (v := fun t => y' t - c • J (y t)) (v' := fun t => y'' t - c • J (y' t))
      (fun t => (hd' t).sub ((J.hasFDerivAt.comp_hasDerivAt t (hd t)).const_smul c))
      (hb'.continuous.sub ((J.continuous.comp hb.continuous).const_smul c)) ?_ (t₀ := t₀) ?_ t
    · convert h1.sub (isSolution_smul h2 fun t => hasDerivAt_const t c) using 1
      · funext t
        simp only [Pi.sub_apply, map_sub, map_smul]
        module
      · rfl
    · rw [hw] at hr
      simp only [c, sub_smul, ← hr]
      simp
  -- so the solution moves along the circle
  let u (t : ℝ) : H := y t - rotate J (c * (t - t₀)) (y t₀)
  have h5 (t : ℝ) : HasDerivAt u (c • J (u t)) t := by
    have h6 := (hJ.hasDerivAt_rotate (y t₀) (c * (t - t₀))).scomp t
      (((hasDerivAt_id t).sub_const t₀).const_mul c)
    refine ((hd t).sub h6).congr_deriv ?_
    rw [sub_eq_zero.1 (h4 t), mul_one, map_sub, smul_sub]
  have h6 (t : ℝ) : HasDerivAt (fun t => ‖u t‖ ^ 2) 0 t :=
    (h5 t).norm_sq.congr_deriv (by
      rw [real_inner_smul_right, real_inner_comm, hJ.inner_self, mul_zero, mul_zero])
  intro t
  have h7 := is_const_of_deriv_eq_zero (fun t => (h6 t).differentiableAt) (fun t => (h6 t).deriv)
    t t₀
  have h8 : u t₀ = 0 := by simp [u, rotate_zero]
  rw [h8, norm_zero, zero_pow two_ne_zero, sq_eq_zero_iff, norm_eq_zero] at h7
  exact ⟨_, sub_eq_zero.1 h7⟩

end SemilinearFlow
