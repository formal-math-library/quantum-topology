/-
Flow lines converge exponentially.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.Decay
import Canon.Lemmas.Analysis.SemilinearFlow.Phase
import Canon.Lemmas.Analysis.SemilinearFlow.Reversal

/-!
# Flow lines converge exponentially

Let `y` be a flow line of a semilinear equation with an action of the circle, whose limits are
hyperbolic modulo the circle.  Rotations by suitable angles, which tend to zero, make the equation
hyperbolic also along the circle, so that `y` converges exponentially at both ends.

## Main results

* `SemilinearFlow.exists_isBigO_sub`: the late end.
* `SemilinearFlow.IsFlowLine.exists_norm_sub_le`: both ends.
-/

open Asymptotics Filter Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open FurtherProofs.InstantonKnot (IsDiagonal IsEigenvalueAt)
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

/-- A function which tends to zero decays as fast as its derivative. -/
theorem isBigO_exp_of_hasDerivAt {θ θ' : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hθ : ∀ t, HasDerivAt θ (θ' t) t) (h : θ' =O[atTop] fun t => Real.exp (-δ * t))
    (h0 : Tendsto θ atTop (𝓝 0)) : θ =O[atTop] fun t => Real.exp (-δ * t) := by
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨T, hT⟩ := eventually_atTop.1 hC
  simp only [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs] at hT
  have key {θ θ' : ℝ → ℝ} (hθ : ∀ t, HasDerivAt θ (θ' t) t) (h0 : Tendsto θ atTop (𝓝 0))
      (h : ∀ t, T ≤ t → -(C * Real.exp (-δ * t)) ≤ θ' t) {t : ℝ} (ht : T ≤ t) :
      θ t ≤ C / δ * Real.exp (-δ * t) := by
    have h1 (t : ℝ) : HasDerivAt (fun t => θ t - C / δ * Real.exp (-δ * t))
        (θ' t + C * Real.exp (-δ * t)) t := by
      refine ((hθ t).sub
        ((((hasDerivAt_id t).const_mul (-δ)).exp).const_mul (C / δ))).congr_deriv ?_
      simp only [id]
      field_simp
      ring
    have h2 : MonotoneOn (fun t => θ t - C / δ * Real.exp (-δ * t)) (Set.Ici T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici T)
        (fun t _ => (h1 t).continuousAt.continuousWithinAt)
        (fun t _ => (h1 t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [(h1 t).deriv]
      linarith [h t (interior_subset ht)]
    have h3 : Tendsto (fun t => θ t - C / δ * Real.exp (-δ * t)) atTop (𝓝 (0 - C / δ * 0)) :=
      h0.sub ((Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul _)
    rw [mul_zero, sub_zero] at h3
    refine sub_nonpos.1 (ge_of_tendsto h3 ?_)
    filter_upwards [eventually_ge_atTop t] with s hs using h2 ht (ht.trans hs) hs
  refine .of_bound (C / δ) ?_
  filter_upwards [eventually_ge_atTop T] with t ht
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
  refine abs_le'.2 ⟨key hθ h0 (fun s hs => (abs_le.1 (hT s hs)).1) ht,
    key (fun s => (hθ s).fun_neg) (by simpa using h0.neg) (fun s hs => ?_) ht⟩
  linarith [(abs_le.1 (hT s hs)).2]

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {b : HilbertBasis ι ℝ H} {lam : ι → ℝ} {J : H →L[ℝ] H}
  (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) (hJ : IsCircleAction b lam J)
  {U : Set H} (hU : IsOpen U) {N : H → H} (hN : ContDiffOn ℝ ∞ N U)
  (hNJ : ∀ θ, ∀ x ∈ U, rotate J θ x ∈ U ∧ N (rotate J θ x) = rotate J θ (N x))
include hfin hJ hU hN hNJ

/-- **The late end of a flow line.** -/
theorem exists_isBigO_sub {x : H} {y : ℝ → H} {M : ℝ} (hy : Continuous y) (hyM : ∀ t, ‖y t‖ ≤ M)
    (hs : IsSolution b lam (fun t => -N (y t)) y) (hyx : Tendsto y atTop (𝓝 x))
    (hyU : ∀ t, y t ∈ U) (hx : x ∈ U) (h : IsHyperbolicAt b lam J N x) :
    ∃ δ > 0, (fun t => y t - x) =O[atTop] fun t => Real.exp (-δ * t) := by
  obtain ⟨hxN, hJx, hE⟩ := h
  have h1 (φ : ℝ) (z : H) : ⟪J x, rotate J φ z⟫ =
      Real.cos φ * ⟪J x, z⟫ + Real.sin φ * ⟪J x, J z⟫ := by
    have h2 : ⟪J x, J (J z)⟫ = -⟪J x, z⟫ := by
      rw [hJ.inner_left, hJ.apply_apply_apply, inner_neg_right, hJ.inner_left]
    rw [rotate_apply, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, h2]
    ring
  have hM : 0 ≤ M := (norm_nonneg _).trans (hyM 0)
  have hb {z : H} (hz : ‖z‖ ≤ max 1 ‖J‖ * M) : |⟪J x, z⟫| ≤ ‖J x‖ * (max 1 ‖J‖ * M) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  obtain ⟨θ, hθ, hθ0⟩ := exists_phase (a := fun t => ⟪J x, y t⟫) (b := fun t => ⟪J x, J (y t)⟫)
    (by fun_prop) (by fun_prop)
    (fun t => hb ((hyM t).trans (le_mul_of_one_le_left hM (le_max_left _ _))))
    (fun t => hb ((J.le_opNorm _).trans (mul_le_mul (le_max_right _ _) (hyM t) (norm_nonneg _)
      (by positivity))))
    (by simpa [hJ.inner_self] using (tendsto_const_nhds (x := J x)).inner (𝕜 := ℝ) hyx)
    ((tendsto_const_nhds (x := J x)).inner (𝕜 := ℝ) ((J.continuous.tendsto x).comp hyx))
    (real_inner_self_pos.2 hJx)
  simp only [← h1] at hθ
  have hzs := hJ.isSolution_rotate hfin hs hθ
  set z : ℝ → H := fun t => rotate J (θ t) (y t) with hz
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun t => (hθ t).continuousAt
  have hzc : Continuous z := by
    simp only [hz, rotate_apply]
    fun_prop
  have hzx : Tendsto z atTop (𝓝 x) := by
    have h2 : Continuous fun p : ℝ × H => rotate J p.1 p.2 := by
      simp only [rotate_apply]
      fun_prop
    simpa [Function.comp_def] using (h2.tendsto (0, x)).comp (hθ0.prodMk_nhds hyx)
  -- the remainder of the equation
  set r : H → H := fun v => N (x + v) - N x - fderiv ℝ N x v + ⟪J x, v⟫ • J v with hr
  have hr0 : r =o[𝓝 0] fun v => v := by
    refine (hasFDerivAt_iff_isLittleO_nhds_zero.1 ((hN.differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds hx)).hasFDerivAt).add ?_
    have h2 : (fun v => ⟪J x, v⟫) =o[𝓝 0] fun _ : H => (1 : ℝ) := by
      rw [isLittleO_one_iff]
      simpa using (innerSL ℝ (J x)).continuous.tendsto 0
    simpa using h2.smul_isBigO (J.isBigO_id (𝓝 0))
  obtain ⟨E, hE1, hE0, hEc⟩ := exists_continuousAt_apply_self hr0
  have hrc (v : H) (hv : x + v ∈ U) : ContinuousAt r v := by
    have h2 : ContinuousAt (fun v => N (x + v)) v :=
      (hN.continuousOn.continuousAt (hU.mem_nhds hv)).comp (f := fun v => x + v) (by fun_prop)
    exact ((h2.sub continuousAt_const).sub (by fun_prop)).add (by fun_prop)
  have hvs : IsSolution b lam (fun t => -(linearTerm J N x + E (z t - x)) (z t - x))
      fun t => z t - x := by
    have h2 : IsSolution b lam (fun _ => -N x) fun _ => x := fun k t => by
      rw [hxN k, sub_self]
      exact hasDerivAt_const t _
    convert hzs.sub h2 using 1
    · funext t
      have h3 : N (z t) = rotate J (θ t) (N (y t)) := (hNJ _ _ (hyU t)).2
      have h4 : ⟪J x, z t⟫ = ⟪J x, z t - x⟫ := by rw [inner_sub_right, hJ.inner_self, sub_zero]
      change _ = rotate J (θ t) (-N (y t)) + -⟪J x, z t⟫ • J (z t) - -N x
      have h5 : (innerSL ℝ (J x)).smulRight (J x) (z t - x) = ⟪J x, z t - x⟫ • J x := rfl
      have h6 : J (z t) = J (z t - x) + J x := by rw [map_sub, sub_add_cancel]
      rw [_root_.add_apply, hE1, linearTerm, _root_.add_apply, h5, map_neg, ← h3, h4, h6]
      simp only [hr, add_sub_cancel]
      module
    · rfl
  have hvx : Tendsto (fun t => z t - x) atTop (𝓝 0) := by simpa using hzx.sub_const x
  have hEz : Tendsto (fun t => linearTerm J N x + E (z t - x)) atTop (𝓝 (linearTerm J N x)) := by
    have h2 := (hEc 0 (hrc 0 (by simpa using hx))).tendsto.comp hvx
    simpa [hE0, Function.comp_def] using h2.const_add (linearTerm J N x)
  have hEzc : Continuous fun t => linearTerm J N x + E (z t - x) := by
    refine continuous_const.add (continuous_iff_continuousAt.2 fun t => ?_)
    refine (hEc _ (hrc _ ?_)).comp (f := fun t => z t - x) (by fun_prop)
    rw [add_sub_cancel]
    exact (hNJ _ _ (hyU t)).1
  obtain ⟨δ, hδ, h2⟩ := exists_isBigO_exp hfin hEzc hEz hE (f := 0) continuous_const
    (.of_forall fun _ => rfl) (by fun_prop) (hvx.isBigO_one ℝ) (by simpa using hvs)
  refine ⟨δ, hδ, ?_⟩
  have h3 : θ =O[atTop] fun t => Real.exp (-δ * t) := by
    refine isBigO_exp_of_hasDerivAt hδ hθ ?_ hθ0
    refine ((((innerSL ℝ (J x)).isBigO_comp _ atTop).trans h2).neg_left).congr_left fun t => ?_
    rw [innerSL_apply_apply, inner_sub_right, hJ.inner_self, sub_zero]
  have h4 : Tendsto (fun t => -θ t) atTop (𝓝 0) := by simpa using hθ0.neg
  have h5 := ((hJ.hasDerivAt_rotate x 0).isBigO_sub.comp_tendsto h4).trans
    ((h3.neg_left).congr_left fun t => (sub_zero _).symm)
  have h6 : (fun t => rotate J (-θ t) (z t - x)) =O[atTop] fun t => Real.exp (-δ * t) :=
    (isBigO_of_le _ fun t => (hJ.norm_rotate _ _).le).trans h2
  refine (h6.add h5).congr_left fun t => ?_
  simp [hz, hJ.rotate_neg_rotate]

omit [InnerProductSpace ℝ H] [CompleteSpace H] hfin hJ hU hN hNJ in
/-- A path which decays late is bounded by an exponential at all positive times. -/
theorem exists_forall_norm_le {g : ℝ → H} {δ δ' : ℝ} (hg : Continuous g)
    (h : g =O[atTop] fun t => Real.exp (-δ * t)) (hδ : δ' ≤ δ) :
    ∃ C, ∀ t, 0 ≤ t → ‖g t‖ ≤ C * Real.exp (-δ' * t) := by
  obtain ⟨C, hC0, hC⟩ := h.exists_nonneg
  obtain ⟨T, hT⟩ := eventually_atTop.1 hC.bound
  obtain ⟨C', hC'⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    (f := fun t => Real.exp (δ' * t) * ‖g t‖) (by fun_prop)
  refine ⟨max C C', fun t ht => ?_⟩
  obtain h1 | h1 := le_total T t
  · refine (hT t h1).trans (mul_le_mul (le_max_left _ _) ?_ (norm_nonneg _) (by positivity))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hδ) ht)
  · have h2 := hC' t ⟨ht, h1⟩
    rw [norm_mul, norm_norm, Real.norm_of_nonneg (Real.exp_pos _).le] at h2
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _)]
    exact h2.trans (le_max_right _ _)

/-- **Flow lines converge exponentially** at both ends. -/
theorem IsFlowLine.exists_norm_sub_le {x x' : H} {y : ℝ → H} (hy : IsFlowLine b lam N x x' y)
    (hyU : ∀ t, y t ∈ U) (hx : x ∈ U) (hx' : x' ∈ U) (h : IsHyperbolicAt b lam J N x)
    (h' : IsHyperbolicAt b lam J N x') :
    ∃ C δ : ℝ, 0 < δ ∧ (∀ t ≤ 0, ‖y t - x‖ ≤ C * Real.exp (-δ * |t|)) ∧
      ∀ t, 0 ≤ t → ‖y t - x'‖ ≤ C * Real.exp (-δ * |t|) := by
  have hyr := hy.reverse
  have hyc := hy.continuous
  obtain ⟨M, hM⟩ : ∃ M, ∀ t, ‖y t‖ ≤ M := by
    obtain ⟨C, hC⟩ := exists_forall_norm_le (δ := 0) hy.continuous
      (by simpa using hy.tendsto_atTop.isBigO_one ℝ) le_rfl
    obtain ⟨C', hC'⟩ := exists_forall_norm_le (δ := 0) hyr.continuous
      (by simpa using hyr.tendsto_atTop.isBigO_one ℝ) le_rfl
    refine ⟨max C C', fun t => ?_⟩
    obtain ht | ht := le_total 0 t
    · exact le_max_of_le_left (by simpa using hC t ht)
    · exact le_max_of_le_right (by simpa using hC' (-t) (neg_nonneg.2 ht))
  obtain ⟨δ', hδ', h1⟩ := exists_isBigO_sub hfin hJ hU hN hNJ hy.continuous hM hy.isSolution
    hy.tendsto_atTop hyU hx' h'
  obtain ⟨δ, hδ, h2⟩ := exists_isBigO_sub (lam := -lam) (by simpa using hfin) hJ.reverse hU hN.neg
    (fun θ x hx => ⟨(hNJ θ x hx).1, by simp [(hNJ θ x hx).2]⟩) hyr.continuous (fun t => hM (-t))
    hyr.isSolution hyr.tendsto_atTop (fun t => hyU (-t)) hx (h.reverse hJ (hJ.fderiv_apply hU
      (hN.differentiableOn (by simp)) hNJ hx))
  obtain ⟨C', h3⟩ := exists_forall_norm_le (by fun_prop) h1 (min_le_left δ' δ)
  obtain ⟨C, h4⟩ := exists_forall_norm_le (by fun_prop) h2 (min_le_right δ' δ)
  refine ⟨max C C', min δ' δ, lt_min hδ' hδ, fun t ht => ?_, fun t ht => ?_⟩
  · rw [abs_of_nonpos ht]
    simpa using (h4 (-t) (neg_nonneg.2 ht)).trans (mul_le_mul_of_nonneg_right (le_max_left C C')
      (Real.exp_pos _).le)
  · rw [abs_of_nonneg ht]
    exact (h3 t ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

end SemilinearFlow
