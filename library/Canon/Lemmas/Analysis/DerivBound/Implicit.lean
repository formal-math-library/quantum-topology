/-
The implicit function theorem with bounds for all derivatives.
-/
import Canon.Lemmas.Analysis.DerivBound.Comp
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# The implicit function theorem with bounds

If all derivatives of a function of two variables are bounded, and so is the inverse of its
derivative in the second one, then the solutions of the implicit function theorem exist on a set of
uniform size, and all their derivatives are bounded.

## Main results

* `exists_implicit_of_derivBoundOn`: the implicit function theorem with bounds.
-/

open Metric Set Filter
open scoped ContDiff NNReal Topology

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Injective endomorphisms of finite-dimensional spaces are invertible. -/
theorem isInvertible_of_le [FiniteDimensional ℝ F] {A : F →L[ℝ] F} {c : ℝ} (hc : 0 < c)
    (hA : ∀ w, c * ‖w‖ ≤ ‖A w‖) : A.IsInvertible := by
  have h : Function.Injective A.toLinearMap := (injective_iff_map_eq_zero _).2 fun w hw => by
    have h1 := hA w
    rw [show A w = 0 from hw, norm_zero] at h1
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h1 hc)
  exact ⟨(LinearEquiv.ofInjectiveEndo _ h).toContinuousLinearEquiv, rfl⟩

/-- A map that is close to an invertible linear map on a ball has a zero. -/
theorem exists_eq_zero_of_approximatesLinearOn [FiniteDimensional ℝ F] {f : F → F} {A : F →L[ℝ] F}
    {c ε : ℝ} (hc : 0 < c) (hε : 0 ≤ ε) (hA : ∀ w, c * ‖w‖ ≤ ‖A w‖)
    (hf : ApproximatesLinearOn f A (closedBall 0 ε) (c / 2).toNNReal) (h0 : ‖f 0‖ ≤ c / 2 * ε) :
    ∃ w ∈ closedBall 0 ε, f w = 0 := by
  obtain ⟨M, rfl⟩ := isInvertible_of_le hc hA
  have h1 : ∀ y, ‖M.symm y‖ ≤ (c⁻¹).toNNReal * ‖y‖ := fun y => by
    have h2 := hA (M.symm y)
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at h2
    rw [Real.coe_toNNReal _ (by positivity), inv_mul_eq_div, le_div_iff₀ hc]
    linarith
  obtain ⟨w, h2, h3⟩ := hf.surjOn_closedBall_of_nonlinearRightInverse
    ⟨M.symm, _, h1, M.apply_symm_apply⟩ hε subset_rfl (a := 0) (by
      simp only [Real.coe_toNNReal _ (inv_pos.2 hc).le, Real.coe_toNNReal _ (half_pos hc).le,
        inv_inv, mem_closedBall, dist_zero_left]
      linarith)
  exact ⟨w, h2, h3⟩

/-- The invertible linear maps are open. -/
theorem isOpen_isInvertible [FiniteDimensional ℝ F] : IsOpen {A : F →L[ℝ] F | A.IsInvertible} :=
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  ContinuousLinearEquiv.isOpen

/-- The inverse of linear maps has bounded derivatives where it is bounded. -/
theorem derivBoundOn_inverse [FiniteDimensional ℝ F] {c : ℝ} (hc : 0 < c) (C : ℝ) (N : ℕ) :
    DerivBoundOn N (fun _ => 1) (ContinuousLinearMap.inverse : (F →L[ℝ] F) → F →L[ℝ] F)
      {A | ‖A‖ ≤ C ∧ ∀ w, c * ‖w‖ ≤ ‖A w‖} := by
  have h1 : CompleteSpace F := FiniteDimensional.complete ℝ F
  have h2 : ProperSpace (F →L[ℝ] F) := FiniteDimensional.proper ℝ _
  have h3 : {A : F →L[ℝ] F | ‖A‖ ≤ C ∧ ∀ w, c * ‖w‖ ≤ ‖A w‖} =
      closedBall 0 C ∩ ⋂ w, {A | c * ‖w‖ ≤ ‖A w‖} := by ext; simp
  refine .of_isCompact isOpen_isInvertible
    (fun A hA => (ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse hA).contDiffWithinAt)
      ?_ fun A hA => isInvertible_of_le hc hA.2
  exact h3 ▸ (isCompact_closedBall 0 C).inter_right (isClosed_iInter fun w =>
    isClosed_le continuous_const (ContinuousLinearMap.apply ℝ F w).continuous.norm)

/-- A function with bounded derivatives is Lipschitz in the second variable. -/
theorem DerivBoundOn.exists_norm_sub_le {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E × F → G} {O : Set E} {ρ : ℝ} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f (O ×ˢ ball 0 ρ))
    (hb : DerivBoundOn 0 (fun _ => 1) (_root_.fderiv ℝ f) (O ×ˢ ball 0 ρ)) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ O, ∀ w, ‖w‖ < ρ → ‖f (x, w) - f (x, 0)‖ ≤ C * ‖w‖ := by
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  refine ⟨|C|, abs_nonneg C, fun x hx w hw => ?_⟩
  have h := ((convex_singleton x).prod (convex_ball (0 : F) ρ)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := f) (C := |C|) (x := (x, 0)) (y := (x, w)) ?_ ?_
    ⟨rfl, mem_ball_self ((norm_nonneg w).trans_lt hw)⟩ ⟨rfl, by simpa using hw⟩
  · simpa using h
  · rintro ⟨_, w⟩ ⟨rfl, hw⟩
    exact (hf.contDiffAt ((hO.prod isOpen_ball).mem_nhds ⟨hx, hw⟩)).differentiableAt (by simp)
  · rintro ⟨_, w⟩ ⟨rfl, hw⟩
    exact (hC _ ⟨hx, hw⟩).trans (by simpa using le_abs_self C)

/-- **The implicit function theorem with bounds**: if all derivatives of `H` are bounded, and so is
the inverse of the one in the second variable at zero, then small values `H (x, 0)` have a unique
small solution of `H (x, g x) = 0`, and all its derivatives are bounded. -/
theorem exists_implicit_of_derivBoundOn [CompleteSpace E] [FiniteDimensional ℝ F] {H : E × F → F} {O : Set E}
    {ρ c : ℝ} (hO : IsOpen O) (hρ : 0 < ρ) (hc : 0 < c) (hH : ContDiffOn ℝ ∞ H (O ×ˢ ball 0 ρ))
    (hb : ∀ N, DerivBoundOn N (fun _ => 1) H (O ×ˢ ball 0 ρ))
    (hi : ∀ x ∈ O, ∀ w, c * ‖w‖ ≤ ‖fderiv ℝ H (x, 0) (0, w)‖) :
    ∃ (d : ℝ) (g : E → F), 0 < d ∧ ContDiffOn ℝ ∞ g {x ∈ O | ‖H (x, 0)‖ < d} ∧
      (∀ N, DerivBoundOn N (fun _ => 1) g {x ∈ O | ‖H (x, 0)‖ < d}) ∧
      ∀ x ∈ O, ‖H (x, 0)‖ < d → ‖g x‖ < ρ ∧ c / 2 * ‖g x‖ ≤ ‖H (x, 0)‖ ∧ H (x, g x) = 0 ∧
        (∀ w, c / 2 * ‖w‖ ≤ d → H (x, w) = 0 → g x = w) ∧
        ∀ a, c / 2 * ‖fderiv ℝ g x a‖ ≤ ‖fderiv ℝ H (x, g x) (a, 0)‖ := by
  have hFc : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hOB : IsOpen (O ×ˢ ball (0 : F) ρ) := hO.prod isOpen_ball
  have hd {x : E} (hx : x ∈ O) {w : F} (hw : ‖w‖ < ρ) : ContDiffAt ℝ ∞ H (x, w) :=
    hH.contDiffAt (hOB.mem_nhds ⟨hx, by simpa using hw⟩)
  obtain ⟨C, hC0, hC⟩ := DerivBoundOn.exists_norm_sub_le hO
    (hH.fderiv_of_isOpen hOB (m := ∞) (by simp)) (hb 2).fderiv.fderiv
  -- the second variable
  obtain ⟨ε, hε, hερ, hεC⟩ : ∃ ε > 0, ε < ρ ∧ C * ε ≤ c / 2 := by
    refine ⟨min (ρ / 2) (c / 2 / (C + 1)), by positivity, (min_le_left _ _).trans_lt
      (half_lt_self hρ), (mul_le_mul_of_nonneg_left (min_le_right _ _) hC0).trans ?_⟩
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have h1 {x : E} (hx : x ∈ O) {w : F} (hw : ‖w‖ ≤ ε) :
      ‖fderiv ℝ H (x, w) - fderiv ℝ H (x, 0)‖ ≤ c / 2 :=
    (hC x hx w (hw.trans_lt hερ)).trans ((mul_le_mul_of_nonneg_left hw hC0).trans hεC)
  have h2 {x : E} (hx : x ∈ O) {w : F} (hw : ‖w‖ ≤ ε) (z : F) :
      c / 2 * ‖z‖ ≤ ‖fderiv ℝ H (x, w) (0, z)‖ := by
    have h3 := (fderiv ℝ H (x, w) - fderiv ℝ H (x, 0)).le_of_opNorm_le (h1 hx hw) (0, z)
    have h4 : ‖((0 : E), z)‖ = ‖z‖ := by simp
    rw [h4, sub_apply] at h3
    linarith [hi x hx z, norm_sub_norm_le (fderiv ℝ H (x, 0) (0, z)) (fderiv ℝ H (x, w) (0, z)),
      norm_sub_rev (fderiv ℝ H (x, 0) (0, z)) (fderiv ℝ H (x, w) (0, z))]
  have h3 {x : E} (hx : x ∈ O) : ApproximatesLinearOn (fun w => H (x, w))
      (fderiv ℝ H (x, 0) ∘L .inr ℝ E F) (closedBall 0 ε) (c / 2).toNNReal := by
    intro w hw w' hw'
    rw [Real.coe_toNNReal _ (half_pos hc).le]
    refine (convex_closedBall (0 : F) ε).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := fun w => H (x, w)) (f' := fun w => fderiv ℝ H (x, w) ∘L .inr ℝ E F) (fun w hw => ?_)
      (fun w hw => ?_) hw' hw
    · have hw1 : ‖w‖ ≤ ε := by simpa using hw
      exact (((hd hx (hw1.trans_lt hερ)).differentiableAt (by simp)).hasFDerivAt.comp w
        (hasFDerivAt_prodMk_right x w)).hasFDerivWithinAt
    · refine ContinuousLinearMap.opNorm_le_bound _ (half_pos hc).le fun z => ?_
      have h4 := (fderiv ℝ H (x, w) - fderiv ℝ H (x, 0)).le_of_opNorm_le
        (h1 hx (by simpa using hw)) (0, z)
      simpa using h4
  have h4 {x : E} (hx : x ∈ O) {w w' : F} (hw : ‖w‖ ≤ ε) (hw' : ‖w'‖ ≤ ε) :
      c / 2 * ‖w - w'‖ ≤ ‖H (x, w) - H (x, w')‖ := by
    have h5 := h3 hx w (by simpa using hw) w' (by simpa using hw')
    rw [Real.coe_toNNReal _ (half_pos hc).le] at h5
    have h6 := norm_sub_norm_le (fderiv ℝ H (x, 0) (0, w - w')) (H (x, w) - H (x, w'))
    rw [norm_sub_rev] at h5
    linarith [hi x hx (w - w'), h5.trans' h6]
  have h5 (x : E) (hx : x ∈ O) (h : ‖H (x, 0)‖ < c / 2 * ε) : ∃ w ∈ closedBall 0 ε, H (x, w) = 0 :=
    exists_eq_zero_of_approximatesLinearOn hc hε.le (hi x hx) (h3 hx) h.le
  choose! g hgε hg using h5
  set S := {x ∈ O | ‖H (x, 0)‖ < c / 2 * ε} with hS
  have hgε' {x : E} (hx : x ∈ S) : ‖g x‖ ≤ ε := by simpa using hgε x hx.1 hx.2
  have hSo : IsOpen S := by
    have h6 : ContinuousOn (fun x => H (x, 0)) O := hH.continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn fun x hx => ⟨hx, mem_ball_self hρ⟩
    exact h6.norm.isOpen_inter_preimage hO isOpen_Iio
  have hgc {x : E} (hx : x ∈ S) : ContinuousAt g x := by
    have h6 : Tendsto (fun y => (c / 2)⁻¹ * ‖H (y, g x)‖) (𝓝 x) (𝓝 0) := by
      have h7 : ContinuousAt (fun y => H (y, g x)) x :=
        ContinuousAt.comp (f := fun y => (y, g x)) (g := H)
          (hd hx.1 ((hgε' hx).trans_lt hερ)).continuousAt (by fun_prop)
      simpa [ContinuousAt, hg x hx.1 hx.2] using h7.norm.const_mul (c / 2)⁻¹
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      ?_ h6)
    filter_upwards [hSo.mem_nhds hx] with y hy
    have h7 := h4 hy.1 (hgε' hy) (hgε' hx)
    rw [hg y hy.1 hy.2, zero_sub, norm_neg] at h7
    rwa [inv_mul_eq_div, le_div_iff₀ (half_pos hc), mul_comm]
  have hinv {x : E} (hx : x ∈ S) : (fderiv ℝ H (x, g x) ∘L .inr ℝ E F).IsInvertible :=
    isInvertible_of_le (half_pos hc) fun w => by simpa using h2 hx.1 (hgε' hx) w
  have hgi {x : E} (hx : x ∈ S) : g =ᶠ[𝓝 x] (hd hx.1 ((hgε' hx).trans_lt hερ)).implicitFunction
      (by simp) (hinv hx) := by
    have h6 := (hd hx.1 ((hgε' hx).trans_lt hερ)).eventually_apply_eq_iff_implicitFunction
      (by simp) (hinv hx)
    filter_upwards [(continuousAt_id.prodMk (hgc hx)).eventually h6, hSo.mem_nhds hx] with y h7 hy
    exact (h7.1 ((hg y hy.1 hy.2).trans (hg x hx.1 hx.2).symm)).symm
  have hgs : ContDiffOn ℝ ∞ g S := fun x hx =>
    ((ContDiffAt.contDiffAt_implicitFunction _ _ _).congr_of_eventuallyEq
      (hgi hx)).contDiffWithinAt
  have hgd {x : E} (hx : x ∈ S) : fderiv ℝ g x = -(fderiv ℝ H (x, g x) ∘L .inr ℝ E F).inverse ∘L
      (fderiv ℝ H (x, g x) ∘L .inl ℝ E F) :=
    (hgi hx).fderiv_eq.trans
      (ContDiffAt.hasStrictFDerivAt_implicitFunction _ _ _).hasFDerivAt.fderiv
  refine ⟨c / 2 * ε, g, by positivity, hgs, fun N => ?_, fun x hx h => ⟨(hgε' ⟨hx, h⟩).trans_lt hερ,
    ?_, hg x hx h, fun w hw hxw => ?_, fun a => ?_⟩⟩
  · obtain ⟨C₁, hC₁⟩ := (hb 1).fderiv.exists_norm_le
    have hgS : MapsTo (fun x => (x, g x)) S (O ×ˢ ball 0 ρ) := fun x hx =>
      ⟨hx.1, by simpa using (hgε' hx).trans_lt hερ⟩
    have h0 : ∃ D, ∀ x ∈ S, ‖g x‖ ≤ D * 1 := ⟨ε, fun x hx => by simpa using hgε' hx⟩
    have hH' := hH.fderiv_of_isOpen hOB (m := ∞) (by simp)
    have hP : ContDiffOn ℝ ∞ (fun x => (x, g x)) S := contDiffOn_id.prodMk hgs
    have hD := hH'.comp hP hgS
    set L₁ := (ContinuousLinearMap.compL ℝ E (E × F) F).flip (.inl ℝ E F)
    set L₂ := (ContinuousLinearMap.compL ℝ F (E × F) F).flip (.inr ℝ E F)
    induction N with
    | zero => exact .of_norm_le h0
    | succ N ih =>
      have h6 (M : ℕ) (hM : M < N) : DerivBoundOn M (fun _ => 1) (fderiv ℝ fun x => (x, g x)) S :=
        .fderiv_graph hSo subset_rfl hgs (ih.mono_order hM).fderiv
      have h7 : DerivBoundOn N (fun _ => 1) (fun x => fderiv ℝ H (x, g x)) S :=
        .comp_of_lt hSo subset_rfl hOB subset_rfl hH' hP hgS hgS (hb (N + 1)).fderiv h6
      have h8 := DerivBoundOn.clm hSo subset_rfl L₂ hD h7
      have h9 : MapsTo (fun x => L₂ (fderiv ℝ H (x, g x))) S
          {A | ‖A‖ ≤ C₁ ∧ ∀ w, c / 2 * ‖w‖ ≤ ‖A w‖} := fun x hx => by
        have h10 : ‖fderiv ℝ H (x, g x)‖ ≤ C₁ := by simpa using hC₁ _ (hgS hx)
        refine ⟨ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans h10) fun z => ?_,
          fun z => by simpa [L₂] using h2 hx.1 (hgε' hx) z⟩
        simpa [L₂] using (fderiv ℝ H (x, g x)).le_of_opNorm_le h10 (0, z)
      have h10 : ContDiffOn ℝ ∞ ContinuousLinearMap.inverse {A : F →L[ℝ] F | A.IsInvertible} :=
        fun A hA => (ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse hA).contDiffWithinAt
      have h11 := DerivBoundOn.comp_of_lt hSo subset_rfl isOpen_isInvertible
        (fun A hA => isInvertible_of_le (half_pos hc) hA.2) h10 (L₂.contDiff.comp_contDiffOn hD)
        (fun x hx => hinv hx) h9 (derivBoundOn_inverse (half_pos hc) C₁ N)
        fun M hM => (h8.mono_order hM).fderiv
      have h12 := DerivBoundOn.bilinear hSo subset_rfl (-ContinuousLinearMap.compL ℝ E F F)
        (h10.comp (L₂.contDiff.comp_contDiffOn hD) fun x hx => hinv hx)
        (L₁.contDiff.comp_contDiffOn hD) (fun _ _ => zero_le_one) (fun _ _ => zero_le_one) h11
        (.clm hSo subset_rfl L₁ hD h7)
      simp only [mul_one] at h12
      refine .of_fderiv h0 (h12.congr_eventuallyEq fun x hx => ?_)
      filter_upwards [hSo.mem_nhds hx] with y hy
      exact hgd hy
  · have h6 := h4 hx (hgε' ⟨hx, h⟩) (w' := 0) (by simpa using hε.le)
    rwa [hg x hx h, sub_zero, zero_sub, norm_neg] at h6
  · have h6 := h4 hx (hgε' ⟨hx, h⟩) (le_of_mul_le_mul_left hw (half_pos hc))
    rw [hg x hx h, hxw, sub_zero, norm_zero] at h6
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h6 (half_pos hc)))
  · refine (h2 hx (hgε' ⟨hx, h⟩) _).trans (le_of_eq ?_)
    have h6 := (hinv ⟨hx, h⟩).self_apply_inverse (fderiv ℝ H (x, g x) (a, 0))
    rw [hgd ⟨hx, h⟩]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, neg_apply,
      ContinuousLinearMap.inr_apply] at h6 ⊢
    rw [← neg_zero, ← Prod.neg_mk, map_neg, norm_neg, h6]
