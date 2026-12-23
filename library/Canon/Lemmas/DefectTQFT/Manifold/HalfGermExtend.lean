/-
Extension with small support of a germ along a part of a hyperplane which it fixes.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Germs fixing a hyperplane pointwise

Let `g` be a smooth map near a compact part `K` of the hyperplane `{0} × V` of `ℝ × V` which fixes
the hyperplane pointwise and keeps its sides at `K`.  Then `g` extends from near `K` to a
diffeomorphism with small support which fixes the hyperplane pointwise and whose component along
`V` is, near `K`, a convex combination of the identity and the component of `g` at the same point.
So it keeps the lines and the convex sets of directions which `g` keeps.

No flow is used: along the normal lines the height is first stretched by the factor `exp (φ ℓ)`,
with `φ` varying slowly on the logarithmic scale, and the rest of `g`, small near the hyperplane,
is cut off.

## Main results

* `DefectTQFT.exists_diffeomorph_eq_germ_half`.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff NNReal

noncomputable section

namespace DefectTQFT

/-- A plateau on the logarithmic scale: a smooth function of values in `[0, 1]` which is `1` near
`0`, vanishes from `R` on, and varies slowly: `|s φ' s| ≤ η`. -/
theorem exists_log_plateau {R η : ℝ} (hR : 0 < R) (hη : 0 < η) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ s, φ s ∈ Icc (0 : ℝ) 1) ∧ (∀ᶠ s in 𝓝 0, φ s = 1) ∧
      (∀ s, R ≤ |s| → φ s = 0) ∧ ∀ s, |s * deriv φ s| ≤ η := by
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((SmoothReparam.contDiff_step 0 1).continuous_deriv (by simp)).continuousOn
  set B := max B₀ 0 with hBdef
  have hB : ∀ t, |deriv (SmoothReparam.step 0 1) t| ≤ B := fun t => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact (hB₀ t ht).trans (le_max_left _ _)
    · rcases not_and_or.1 ht with h | h
      · rw [SmoothReparam.deriv_step_of_le zero_lt_one (not_le.1 h).le, abs_zero]
        exact le_max_right _ _
      · rw [SmoothReparam.deriv_step_of_ge zero_lt_one (not_le.1 h).le, abs_zero]
        exact le_max_right _ _
  set L := 2 * B / η + 1 with hL
  have hL0 : 0 < L := by positivity
  set a := R * Real.exp (-L) with ha
  have ha0 : 0 < a := by positivity
  have haR : a < R := by
    rw [ha]
    exact mul_lt_of_lt_one_right hR (by simpa using hL0)
  let f : ℝ → ℝ := fun s => 1 - SmoothReparam.step 0 1 ((Real.log s - Real.log a) / L)
  have hf : ∀ s, s ≠ 0 → |s| ≤ a → f s = 1 := fun s hs h => by
    simp only [f]
    rw [SmoothReparam.step_of_le zero_lt_one, sub_zero]
    refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) hL0.le
    rw [← Real.log_abs]
    exact Real.log_le_log (abs_pos.2 hs) h
  let φ : ℝ → ℝ := fun s => if s = 0 then 1 else f s
  have hφ0 : ∀ᶠ s in 𝓝 (0 : ℝ), φ s = 1 := by
    filter_upwards [Metric.ball_mem_nhds 0 ha0] with s hs
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs
    simp only [φ]
    split_ifs with h
    · rfl
    · exact hf s h hs.le
  have hφf : ∀ s, s ≠ 0 → φ =ᶠ[𝓝 s] f := fun s hs => by
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht using if_neg ht
  have hfd : ∀ s, s ≠ 0 → HasDerivAt f
      (-(deriv (SmoothReparam.step 0 1) ((Real.log s - Real.log a) / L) * (s⁻¹ / L))) s :=
    fun s hs => ((SmoothReparam.hasDerivAt_step 0 1 _).comp s
      (((Real.hasDerivAt_log hs).sub_const _).div_const L)).const_sub 1
  refine ⟨φ, contDiff_iff_contDiffAt.2 fun s => ?_, fun s => ?_, hφ0, fun s hs => ?_, fun s => ?_⟩
  · rcases eq_or_ne s 0 with rfl | hs
    · exact contDiffAt_const.congr_of_eventuallyEq hφ0
    · exact (contDiffAt_const.sub ((SmoothReparam.contDiff_step 0 1).contDiffAt.comp s
        (((Real.contDiffAt_log.2 hs).sub contDiffAt_const).div_const L))).congr_of_eventuallyEq
          (hφf s hs)
  · simp only [φ]
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨sub_nonneg.2 (SmoothReparam.step_le_one _ _ _),
        sub_le_self _ (SmoothReparam.step_nonneg _ _ _)⟩
  · have hs0 : s ≠ 0 := abs_pos.1 (hR.trans_le hs)
    simp only [φ, if_neg hs0, f]
    rw [SmoothReparam.step_of_ge zero_lt_one, sub_self]
    rw [le_div_iff₀ hL0, one_mul]
    have h := Real.log_le_log hR hs
    rw [Real.log_abs] at h
    rw [ha, Real.log_mul hR.ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith
  · rcases eq_or_ne s 0 with rfl | hs
    · rw [zero_mul, abs_zero]
      exact hη.le
    · rw [(hφf s hs).deriv_eq, (hfd s hs).deriv]
      rw [show s * -(deriv (SmoothReparam.step 0 1) ((Real.log s - Real.log a) / L) * (s⁻¹ / L)) =
        -(deriv (SmoothReparam.step 0 1) ((Real.log s - Real.log a) / L) / L) by field_simp,
        abs_neg, abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
      refine (hB _).trans ?_
      rw [hL, mul_add, mul_div_cancel₀ _ hη.ne', mul_one]
      linarith [le_max_right B₀ 0]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- A compactly supported residual of a germ fixing the hyperplane: `g` minus its stretch. -/
theorem exists_residual {C U : Set V} (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U)
    {W : Set (ℝ × V)} (hW : IsOpen W) {ρ : ℝ} (hρ : 0 < ρ)
    (hρW : Icc (-ρ) ρ ×ˢ C ⊆ W)
    {g : ℝ × V → ℝ × V} (hg : ContDiffOn ℝ ∞ g W) (hfix : ∀ w, (0, w) ∈ W → g (0, w) = (0, w))
    {l : V → ℝ} (hl : ContDiffOn ℝ ∞ l U) (hgl : ∀ w ∈ C, (fderiv ℝ g (0, w) (1, 0)).1 = l w)
    {χ : V → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ0 : ∀ w ∉ C, χ w = 0)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ1 : ∀ᶠ s in 𝓝 0, θ s = 1)
    (hθ0 : ∀ s ∉ Icc (-ρ) ρ, θ s = 0) :
    ∃ r : ℝ × V → ℝ × V, ContDiff ℝ ∞ r ∧ HasCompactSupport r ∧
      (∀ x, θ x.1 * χ x.2 ≠ 0 → x ∈ W) ∧
      (∀ x ∈ W, x.2 ∈ U → r x = (θ x.1 * χ x.2) • (g x - (x.1 * l x.2, x.2))) ∧
      (∀ x, θ x.1 * χ x.2 = 0 → r x = 0) ∧
      (∀ w, r (0, w) = 0) ∧ ∀ w, (fderiv ℝ r (0, w) (1, 0)).1 = 0 := by
  classical
  let r : ℝ × V → ℝ × V := fun x =>
    if x ∈ W ∧ x.2 ∈ U then (θ x.1 * χ x.2) • (g x - (x.1 * l x.2, x.2)) else 0
  have hmem : ∀ x : ℝ × V, θ x.1 * χ x.2 ≠ 0 → x ∈ W := fun x hx =>
    hρW ⟨by_contra fun h => hx (by rw [hθ0 _ h, zero_mul]),
      by_contra fun h => hx (by rw [hχ0 _ h, mul_zero])⟩
  have hrzero : ∀ x, θ x.1 * χ x.2 = 0 → r x = 0 := fun x hx => by
    simp only [r]
    split_ifs
    · rw [hx, zero_smul]
    · rfl
  have hout : ∀ x ∉ Icc (-ρ) ρ ×ˢ C, r x = 0 := fun x hx => hrzero x (by
    rcases not_and_or.1 hx with h | h
    · rw [hθ0 _ h, zero_mul]
    · rw [hχ0 _ h, mul_zero])
  have hopen : IsOpen (W ∩ (Prod.snd ⁻¹' U)) := hW.inter (hU.preimage continuous_snd)
  have hformula : ContDiffOn ℝ ∞
      (fun x : ℝ × V => (θ x.1 * χ x.2) • (g x - (x.1 * l x.2, x.2))) (W ∩ (Prod.snd ⁻¹' U)) :=
    ((hθ.comp contDiff_fst).mul (hχ.comp contDiff_snd)).contDiffOn.smul
      ((hg.mono inter_subset_left).sub ((contDiff_fst.contDiffOn.mul
        (hl.comp contDiff_snd.contDiffOn fun x hx => hx.2)).prodMk contDiff_snd.contDiffOn))
  have hr : ContDiff ℝ ∞ r := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ Icc (-ρ) ρ ×ˢ C
    · have hxo : x ∈ W ∩ (Prod.snd ⁻¹' U) := ⟨hρW hx, hCU hx.2⟩
      refine (hformula.contDiffAt (hopen.mem_nhds hxo)).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hxo] with y hy using if_pos hy
    · refine contDiffAt_const (c := (0 : ℝ × V)) |>.congr_of_eventuallyEq ?_
      filter_upwards [((isCompact_Icc.prod hC).isClosed.isOpen_compl).mem_nhds hx] with y hy
        using hout y hy
  have hrW : ∀ x ∈ W, x.2 ∈ U → r x = (θ x.1 * χ x.2) • (g x - (x.1 * l x.2, x.2)) :=
    fun x hx hxU => if_pos ⟨hx, hxU⟩
  refine ⟨r, hr, HasCompactSupport.intro (isCompact_Icc.prod hC) hout, hmem, hrW, hrzero,
    fun w => ?_, fun w => ?_⟩
  · by_cases hw : ((0 : ℝ), w) ∈ W ∧ w ∈ U
    · rw [hrW _ hw.1 hw.2, hfix w hw.1]
      simp
    · exact if_neg hw
  · by_cases hw : w ∈ C
    · have h0 : ((0 : ℝ), w) ∈ W := hρW ⟨⟨by linarith, hρ.le⟩, hw⟩
      have hline : HasDerivAt (fun s : ℝ => ((s, w) : ℝ × V)) (1, 0) 0 :=
        (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) w)
      have hgd : HasDerivAt (fun s : ℝ => (g (s, w)).1) (l w) 0 := by
        have h := ((hg.contDiffAt (hW.mem_nhds h0)).differentiableAt
          (by simp)).hasFDerivAt.comp_hasDerivAt 0 hline
        rw [← hgl w hw]
        exact (ContinuousLinearMap.fst ℝ ℝ V).hasFDerivAt.comp_hasDerivAt 0 h
      have h1 : HasDerivAt (fun s : ℝ => χ w * ((g (s, w)).1 - s * l w)) 0 0 := by
        simpa using (hgd.sub ((hasDerivAt_id (0 : ℝ)).mul_const (l w))).const_mul (χ w)
      have h2 : HasDerivAt (fun s : ℝ => (r (s, w)).1) 0 0 := by
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [hθ1, (hline.continuousAt).preimage_mem_nhds (hW.mem_nhds h0)] with s hs hsW
        rw [hrW _ hsW (hCU hw)]
        simp [hs]
      have hd : HasFDerivAt r (fderiv ℝ r ((0 : ℝ), w)) ((0 : ℝ), w) :=
        (hr.differentiable (by simp) _).hasFDerivAt
      have h4 := hd.comp_hasDerivAt (0 : ℝ) hline
      have h3 : HasDerivAt (fun s : ℝ => (r (s, w)).1) (fderiv ℝ r (0, w) (1, 0)).1 0 :=
        (ContinuousLinearMap.fst ℝ ℝ V).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h4
      exact h3.unique h2
    · have h : r =ᶠ[𝓝 ((0 : ℝ), w)] fun _ => 0 := by
        filter_upwards [((hC.isClosed.isOpen_compl).preimage continuous_snd).mem_nhds
          (show ((0 : ℝ), w) ∈ Prod.snd ⁻¹' Cᶜ from hw)] with y hy
        exact hrzero y (by rw [hχ0 _ hy, mul_zero])
      rw [h.fderiv_eq, fderiv_fun_const]
      rfl

omit [FiniteDimensional ℝ V] in
/-- Bounds near the hyperplane for a residual. -/
theorem exists_residual_bounds {r : ℝ × V → ℝ × V} (hr : ContDiff ℝ ∞ r) (hrc : HasCompactSupport r)
    (hr0 : ∀ w, r (0, w) = 0) (hrs : ∀ w, (fderiv ℝ r (0, w) (1, 0)).1 = 0) :
    ∃ M : ℝ, 1 ≤ M ∧ (∀ s w, ‖fderiv ℝ r (s, w) (1, 0)‖ ≤ M ∧ ‖r (s, w)‖ ≤ M * |s|) ∧
      ∀ e > (0 : ℝ), ∃ η > (0 : ℝ), ∀ s w, |s| ≤ η →
        |(r (s, w)).1| ≤ e * |s| ∧ |(fderiv ℝ r (s, w) (1, 0)).1| ≤ e ∧
        ∀ v, ‖fderiv ℝ r (s, w) (0, v)‖ ≤ e * ‖v‖ := by
  obtain ⟨M₀, hM₀⟩ := (hr.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hrc.fderiv ℝ)
  refine ⟨max M₀ 1, le_max_right _ _, fun s w => ⟨?_, ?_⟩, fun e he => ?_⟩
  · refine ((fderiv ℝ r (s, w)).le_of_opNorm_le ((hM₀ _).trans (le_max_left M₀ 1)) _).trans ?_
    simp [Prod.norm_def]
  · have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hr.differentiable (by simp) x)
      (fun x _ => (hM₀ x).trans (le_max_left M₀ 1)) (x := ((0 : ℝ), w))
      (y := (s, w)) (mem_univ _) (mem_univ _)
    simpa [hr0, Prod.norm_def] using h
  obtain ⟨η, hη, hunif⟩ := Metric.uniformContinuous_iff.1
    ((hrc.fderiv ℝ).uniformContinuous_of_continuous (hr.continuous_fderiv (by simp))) e he
  have hd : ∀ x : ℝ × V, |x.1| ≤ η / 2 → ‖fderiv ℝ r x - fderiv ℝ r (0, x.2)‖ ≤ e := fun x hx => by
    have h := hunif (a := x) (b := (0, x.2)) (by
      rw [dist_eq_norm]
      simp [Prod.norm_def]
      linarith)
    rw [dist_eq_norm] at h
    exact h.le
  have h0v : ∀ w v, fderiv ℝ r (0, w) (0, v) = 0 := fun w v => by
    have h := ((hr.differentiable (by simp) (0, w)).hasFDerivAt.comp w
      ((hasFDerivAt_const (0 : ℝ) w).prodMk (hasFDerivAt_id w)))
    exact DFunLike.congr_fun (h.unique ((hasFDerivAt_const (0 : ℝ × V) w).congr_of_eventuallyEq
      (Eventually.of_forall hr0))) v
  have h10 : ∀ s w, |s| ≤ η / 2 → |(fderiv ℝ r (s, w) (1, 0)).1| ≤ e := fun s w hs => by
    have h := (fderiv ℝ r (s, w) - fderiv ℝ r (0, w)).le_of_opNorm_le (hd (s, w) hs) (1, 0)
    rw [sub_apply] at h
    simpa [hrs, Prod.norm_def] using (norm_fst_le _).trans h
  refine ⟨η / 2, half_pos hη, fun s w hs => ⟨?_, h10 s w hs, fun v => ?_⟩⟩
  · have h := (convex_Icc (-|s|) |s|).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ => (r (t, w)).1) (C := e) (fun t _ =>
        ((ContinuousLinearMap.fst ℝ ℝ V).hasFDerivAt.comp_hasDerivAt t
          ((hr.differentiable (by simp) (t, w)).hasFDerivAt.comp_hasDerivAt t
            (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t w)))).hasDerivWithinAt)
      (fun t ht => h10 t w ((abs_le.2 ht).trans hs))
      (x := 0) (y := s) ⟨neg_nonpos.2 (abs_nonneg s), abs_nonneg s⟩
      ⟨neg_abs_le s, le_abs_self s⟩
    simpa [hr0] using h
  · have h := (fderiv ℝ r (s, w) - fderiv ℝ r (0, w)).le_of_opNorm_le (hd (s, w) hs) (0, v)
    rw [sub_apply, h0v, sub_zero] at h
    simpa [Prod.norm_def] using h

/-- **Diffeomorphisms of `ℝ × V` from bounds on slopes.**  Along `ℝ` the height increases at least
at the rate `α` and the other component moves at most at the rate `β`; along `V` that component
is close to the identity; and at every height it is either the identity nearby or the height
changes little along `V`. -/
theorem exists_diffeomorph_of_slopes {A : ℝ → V → ℝ} {B : ℝ → V → V}
    (hA : ContDiff ℝ ∞ fun x : ℝ × V => A x.1 x.2) (hB : ContDiff ℝ ∞ fun x : ℝ × V => B x.1 x.2)
    {α β : ℝ} {γ κ : ℝ≥0} (hκ : κ < 1) (hsmall : (γ : ℝ) * β < α * (1 - κ)) (hβ : 0 ≤ β)
    (hAs : ∀ s w, α ≤ deriv (fun t => A t w) s) (hBs : ∀ s w, ‖deriv (fun t => B t w) s‖ ≤ β)
    (hBw : ∀ s, LipschitzWith κ fun w => B s w - w)
    (hmix : ∀ s, LipschitzWith γ (fun w => A s w) ∨ ∀ᶠ t in 𝓝 s, ∀ w, B t w = w)
    {L : Set (ℝ × V)} (hL : IsCompact L) (hfar : ∀ x ∉ L, A x.1 x.2 = x.1 ∧ B x.1 x.2 = x.2) :
    ∃ Γ : (ℝ × V) ≃ₘ⟮𝓘(ℝ, ℝ × V), 𝓘(ℝ, ℝ × V)⟯ (ℝ × V),
      (∀ x, Γ x = (A x.1 x.2, B x.1 x.2)) ∧ ∀ s, Bijective (B s) := by
  let F : ℝ × V → ℝ × V := fun x => (A x.1 x.2, B x.1 x.2)
  have hF : ContDiff ℝ ∞ F := hA.prodMk hB
  have hκ' : (κ : ℝ) < 1 := hκ
  have hα : 0 < α := by
    by_contra h
    nlinarith [mul_nonneg γ.coe_nonneg hβ]
  have hcancel : ∀ d : ℝ, 0 ≤ d → α * (1 - κ) * d ≤ γ * β * d → d = 0 := fun d hd h => by
    by_contra hne
    linarith [mul_lt_mul_of_pos_right hsmall (hd.lt_of_ne' hne)]
  have hline : ∀ s w, HasDerivAt (fun t => A t w) (deriv (fun t => A t w) s) s ∧
      HasDerivAt (fun t => B t w) (deriv (fun t => B t w) s) s := fun s w =>
    ⟨(((hA.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) s).hasDerivAt,
    (((hB.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) s).hasDerivAt⟩
  have hmono : ∀ w, StrictMono fun t => A t w := fun w =>
    strictMono_of_deriv_pos fun t => hα.trans_le (hAs t w)
  have hinjB : ∀ s, Bijective (B s) := fun s => by
    refine ⟨fun w w' h => ?_, fun y => ?_⟩
    · have h2 := (hBw s).norm_sub_le w w'
      rw [h, show B s w' - w - (B s w' - w') = -(w - w') by abel, norm_neg] at h2
      exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (w - w')]))
    · have hT : ContractingWith κ fun w => y - (B s w - w) :=
        ⟨hκ, LipschitzWith.of_dist_le_mul fun u v => by
          rw [dist_sub_left]
          exact (hBw s).dist_le_mul u v⟩
      have h : y - (B s (ContractingWith.fixedPoint _ hT) - ContractingWith.fixedPoint _ hT) =
          ContractingWith.fixedPoint _ hT := hT.fixedPoint_isFixedPt.eq
      exact ⟨ContractingWith.fixedPoint _ hT, by linear_combination (norm := abel) -h⟩
  have hsep : ∀ s s' w w', A s w = A s' w' → B s w = B s' w' →
      LipschitzWith γ (fun v => A s' v) → s = s' ∧ w = w' := by
    intro s s' w w' hA' hB' hlip
    have h1 : ‖B s w - B s' w‖ ≤ β * |s - s'| :=
      convex_univ.norm_image_sub_le_of_norm_deriv_le (f := fun t => B t w)
        (fun t _ => (hline t w).2.differentiableAt) (fun t _ => hBs t w) (mem_univ _) (mem_univ _)
    have h2 := (hBw s').norm_sub_le w w'
    have h3 : (1 - κ) * ‖w - w'‖ ≤ β * |s - s'| := by
      have h4 : ‖w - w'‖ ≤ β * |s - s'| + κ * ‖w - w'‖ := by
        conv_lhs => rw [show w - w' = -(B s w - B s' w) - (B s' w - w - (B s' w' - w')) by
          rw [hB']; abel]
        exact (norm_sub_le _ _).trans (add_le_add (by rwa [norm_neg]) h2)
      linarith
    have h5 : α * |s - s'| ≤ |A s w - A s' w| := by
      have hincr : ∀ a b, a ≤ b → α * (b - a) ≤ A b w - A a w := fun a b hab =>
        mul_sub_le_image_sub_of_le_deriv (fun t => (hline t w).1.differentiableAt)
          (fun t => hAs t w) hab
      rcases le_total s s' with h | h
      · rw [abs_sub_comm s, abs_of_nonneg (sub_nonneg.2 h), abs_sub_comm (A s w)]
        exact (hincr s s' h).trans (le_abs_self _)
      · rw [abs_of_nonneg (sub_nonneg.2 h)]
        exact (hincr s' s h).trans (le_abs_self _)
    have h6 := hlip.norm_sub_le w w'
    rw [Real.norm_eq_abs] at h6
    rw [show A s w - A s' w = -(A s' w - A s' w') by rw [hA']; ring, abs_neg] at h5
    have hss := hcancel _ (abs_nonneg (s - s')) (by
      nlinarith [mul_le_mul_of_nonneg_left h3 γ.coe_nonneg,
        mul_le_mul_of_nonneg_left (h5.trans h6) (by linarith : (0 : ℝ) ≤ 1 - κ)])
    rw [hss, mul_zero] at h3
    exact ⟨sub_eq_zero.1 (abs_eq_zero.1 hss),
      sub_eq_zero.1 (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h3 (by linarith)))⟩
  have hinj : Injective F := by
    rintro ⟨s, w⟩ ⟨s', w'⟩ h
    obtain ⟨hA', hB'⟩ := Prod.mk.inj h
    rcases hmix s' with h' | h'
    · obtain ⟨rfl, rfl⟩ := hsep s s' w w' hA' hB' h'
      rfl
    rcases hmix s with h'' | h''
    · obtain ⟨rfl, rfl⟩ := hsep s' s w' w hA'.symm hB'.symm h''
      rfl
    rw [h''.self_of_nhds w, h'.self_of_nhds w'] at hB'
    dsimp only at hA' hB'
    subst hB'
    exact Prod.ext ((hmono w).injective hA') rfl
  have hd : ∀ x, Bijective (mfderiv 𝓘(ℝ, ℝ × V) 𝓘(ℝ, ℝ × V) F x) := by
    rintro ⟨s, w⟩
    rw [mfderiv_eq_fderiv]
    suffices h : Injective (fderiv ℝ F (s, w)) from
      ⟨h, LinearMap.surjective_of_injective (f := (fderiv ℝ F (s, w)).toLinearMap) h⟩
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, v⟩ h0
    have hdF : HasFDerivAt F (fderiv ℝ F (s, w)) (s, w) :=
      (hF.differentiable (by simp) _).hasFDerivAt
    have h10 : fderiv ℝ F (s, w) (1, 0) =
        (deriv (fun t => A t w) s, deriv (fun t => B t w) s) :=
      (hdF.comp_hasDerivAt s (f := fun t : ℝ => (t, w))
        (HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s w))).unique
        ((hline s w).1.prodMk (hline s w).2)
    rw [show ((a, v) : ℝ × V) = a • ((1 : ℝ), (0 : V)) + (0, v) by simp, map_add, map_smul,
      h10] at h0
    have hw' : HasFDerivAt (fun u => F (s, u))
        ((fderiv ℝ F (s, w)).comp (ContinuousLinearMap.inr ℝ ℝ V)) w :=
      hdF.comp w ((hasFDerivAt_const s w).prodMk (hasFDerivAt_id w))
    have hBv : ‖(fderiv ℝ F (s, w) (0, v)).2 - v‖ ≤ κ * ‖v‖ := by
      have h1 : HasFDerivAt (fun u => B s u - u)
          ((ContinuousLinearMap.snd ℝ ℝ V).comp ((fderiv ℝ F (s, w)).comp
            (ContinuousLinearMap.inr ℝ ℝ V)) - ContinuousLinearMap.id ℝ V) w :=
        hw'.snd.sub (hasFDerivAt_id w)
      simpa using ContinuousLinearMap.le_of_opNorm_le _ (h1.le_of_lipschitz (hBw s)) v
    have e1 : a * deriv (fun t => A t w) s + (fderiv ℝ F (s, w) (0, v)).1 = 0 :=
      congrArg Prod.fst h0
    have e2 : a • deriv (fun t => B t w) s + (fderiv ℝ F (s, w) (0, v)).2 = 0 :=
      congrArg Prod.snd h0
    have hv : (1 - κ) * ‖v‖ ≤ ‖deriv (fun t => B t w) s‖ * |a| := by
      have h2 : ‖v‖ ≤ ‖deriv (fun t => B t w) s‖ * |a| + κ * ‖v‖ := by
        conv_lhs => rw [show v = -(a • deriv (fun t => B t w) s) -
          ((fderiv ℝ F (s, w) (0, v)).2 - v) by rw [eq_neg_of_add_eq_zero_right e2]; abel]
        refine (norm_sub_le _ _).trans (add_le_add ?_ hBv)
        rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_comm]
      linarith
    rcases hmix s with hlip | hid
    · have hAv : |(fderiv ℝ F (s, w) (0, v)).1| ≤ γ * ‖v‖ := by
        simpa using ContinuousLinearMap.le_of_opNorm_le _ (hw'.fst.le_of_lipschitz hlip) v
      have h3 : α * |a| ≤ γ * ‖v‖ := by
        refine le_trans ?_ hAv
        rw [eq_neg_of_add_eq_zero_right e1, abs_neg, abs_mul, mul_comm α]
        exact mul_le_mul_of_nonneg_left ((hAs s w).trans (le_abs_self _)) (abs_nonneg _)
      have ha := hcancel _ (abs_nonneg a) (by
        nlinarith [mul_le_mul_of_nonneg_left (hv.trans
          (mul_le_mul_of_nonneg_right (hBs s w) (abs_nonneg a))) γ.coe_nonneg,
          mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 1 - κ)])
      rw [ha, mul_zero] at hv
      rw [abs_eq_zero.1 ha, norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right hv (by linarith))]
      rfl
    · have hB0 : deriv (fun t => B t w) s = 0 :=
        (hline s w).2.unique ((hasDerivAt_const s w).congr_of_eventuallyEq
          (hid.mono fun t ht => ht w))
      rw [hB0, norm_zero, zero_mul] at hv
      obtain rfl := norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right hv (by linarith : (0 : ℝ) < 1 - κ))
      rw [show fderiv ℝ F (s, w) ((0 : ℝ), (0 : V)) = 0 from map_zero _, Prod.fst_zero,
        add_zero] at e1
      rcases mul_eq_zero.1 e1 with h | h
      · rw [h]
        rfl
      · linarith [hAs s w]
  have hbij : Bijective F := by
    have hrange : range F = F '' L ∪ Lᶜ ∪ F '' L := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨x, rfl⟩
        by_cases hx : x ∈ L
        · exact Or.inr (mem_image_of_mem F hx)
        · exact Or.inl (Or.inr (by rwa [show F x = x from Prod.ext (hfar x hx).1 (hfar x hx).2]))
      · rintro y ((⟨x, -, rfl⟩ | hy) | ⟨x, -, rfl⟩)
        exacts [mem_range_self x, ⟨y, Prod.ext (hfar y hy).1 (hfar y hy).2⟩, mem_range_self x]
    have hclosed : IsClosedMap F := fun T hT => by
      have hT' : F '' T = F '' (T ∩ L) ∪ T ∩ (closure Lᶜ) := by
        have hid : ∀ x ∈ closure Lᶜ, F x = x :=
          closure_minimal (fun x hx => Prod.ext (hfar x hx).1 (hfar x hx).2)
            (isClosed_eq hF.continuous continuous_id)
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨x, hx, rfl⟩
          by_cases hxL : x ∈ L
          · exact Or.inl (mem_image_of_mem F ⟨hx, hxL⟩)
          · right
            rw [hid x (subset_closure hxL)]
            exact ⟨hx, subset_closure hxL⟩
        · rintro y (⟨x, hx, rfl⟩ | hy)
          exacts [mem_image_of_mem F hx.1, ⟨y, hy.1, hid y hy.2⟩]
      rw [hT']
      exact ((hL.inter_left hT).image hF.continuous).isClosed.union (hT.inter isClosed_closure)
    exact ⟨hinj, range_eq_univ.1 (IsClopen.eq_univ ⟨hclosed.isClosed_range,
      (Manifold.isOpenMap_of_bijective_mfderiv (hF.contMDiff.of_le (by simp)) hd).isOpen_range⟩
      (range_nonempty F))⟩
  obtain ⟨Γ, hΓ⟩ := Manifold.exists_diffeomorph_of_bijective_mfderiv (by simp) hF.contMDiff hbij hd
  exact ⟨Γ, fun x => congrFun hΓ x, hinjB⟩

omit [FiniteDimensional ℝ V] in
/-- The slope along `ℝ` of the stretched height stays positive and that of the other component
stays bounded, once the cut-off height `c` is small. -/
theorem slopes_stretch {φ z : ℝ → ℝ} {r : ℝ × V → ℝ × V} {a b φ' z' M e BZ c s : ℝ} {w : V}
    {dr : ℝ × V} (hφ : HasDerivAt φ φ' s) (hφI : φ s ∈ Icc (0 : ℝ) 1) (hz : HasDerivAt z z' s)
    (hzI : z s ∈ Icc (0 : ℝ) 1) (hr : HasDerivAt (fun t => r (t, w)) dr s) (ha : |a| ≤ M)
    (hφa : |s * φ'| * M ≤ 1 / 2) (hb : b = Real.exp (-M))
    (hfar : 2 * c ≤ |s| → z s = 0 ∧ z' = 0) (hc : 0 < c) (hz' : |z'| ≤ BZ / c)
    (hnear : |s| ≤ 2 * c → |(r (s, w)).1| ≤ e * |s| ∧ |dr.1| ≤ e) (he : 0 ≤ e) (hM : 0 ≤ M)
    (hBZ : 0 ≤ BZ) (heb : e * (2 * BZ + 1) ≤ b / 4) (hdr : ‖dr‖ ≤ M)
    (hrM : ‖r (s, w)‖ ≤ M * |s|) :
    b / 4 ≤ deriv (fun t => t * Real.exp (φ t * a) + z t * (r (t, w)).1) s ∧
      ‖deriv (fun t => w + z t • (r (t, w)).2) s‖ ≤ (2 * BZ + 1) * M := by
  have hA : HasDerivAt (fun t => t * Real.exp (φ t * a) + z t * (r (t, w)).1)
      ((1 * Real.exp (φ s * a) + s * (Real.exp (φ s * a) * (φ' * a))) +
        (z' * (r (s, w)).1 + z s * dr.1)) s :=
    ((hasDerivAt_id s).mul (hφ.mul_const a).exp).add
      (hz.mul ((ContinuousLinearMap.fst ℝ ℝ V).hasFDerivAt.comp_hasDerivAt s hr))
  have hB : HasDerivAt (fun t => w + z t • (r (t, w)).2)
      (z s • dr.2 + z' • (r (s, w)).2) s :=
    (hz.smul ((ContinuousLinearMap.snd ℝ ℝ V).hasFDerivAt.comp_hasDerivAt s hr)).const_add w
  rw [hA.deriv, hB.deriv]
  have hexp : b ≤ Real.exp (φ s * a) := by
    rw [hb]
    refine Real.exp_le_exp.2 (abs_le.1 ?_).1
    rw [abs_mul, abs_of_nonneg hφI.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hφI.2).trans ha
  have h1 : |s * φ' * a| ≤ 1 / 2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left ha (abs_nonneg _)).trans hφa
  have hmain : b / 2 ≤ 1 * Real.exp (φ s * a) + s * (Real.exp (φ s * a) * (φ' * a)) := by
    rw [show 1 * Real.exp (φ s * a) + s * (Real.exp (φ s * a) * (φ' * a)) =
      Real.exp (φ s * a) * (1 + s * φ' * a) by ring]
    nlinarith [(abs_le.1 h1).1, Real.exp_pos (φ s * a)]
  rcases le_or_gt (2 * c) |s| with hs | hs
  · obtain ⟨h2, h3⟩ := hfar hs
    rw [h2, h3]
    simp only [zero_mul, zero_smul, add_zero, norm_zero]
    refine ⟨by linarith [hb ▸ Real.exp_pos (-M)], by positivity⟩
  obtain ⟨hr1, hd1⟩ := hnear hs.le
  have hz2 : |z'| * |s| ≤ BZ * 2 :=
    (mul_le_mul hz' hs.le (abs_nonneg _) (by positivity)).trans_eq (by field_simp)
  refine ⟨?_, (norm_add_le _ _).trans ?_⟩
  · have h2 : |z' * (r (s, w)).1| ≤ BZ * 2 * e := by
      rw [abs_mul]
      calc |z'| * |(r (s, w)).1| ≤ |z'| * (e * |s|) := mul_le_mul_of_nonneg_left hr1 (abs_nonneg _)
        _ = |z'| * |s| * e := by ring
        _ ≤ BZ * 2 * e := mul_le_mul_of_nonneg_right hz2 he
    have h3 : |z s * dr.1| ≤ e := by
      rw [abs_mul, abs_of_nonneg hzI.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hzI.2).trans hd1
    linarith [(abs_le.1 h2).1, (abs_le.1 h3).1]
  · have h2 : ‖z' • (r (s, w)).2‖ ≤ BZ * 2 * M := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |z'| * ‖(r (s, w)).2‖ ≤ |z'| * (M * |s|) :=
            mul_le_mul_of_nonneg_left ((norm_snd_le _).trans hrM) (abs_nonneg _)
        _ = |z'| * |s| * M := by ring
        _ ≤ BZ * 2 * M := mul_le_mul_of_nonneg_right hz2 hM
    have h3 : ‖z s • dr.2‖ ≤ M := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hzI.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hzI.2).trans ((norm_snd_le _).trans hdr)
    linarith

/-- **A cut-off stretch.**  For a stretch `exp ℓ` and a residual `r` there is a diffeomorphism with
support in a thin slab which is `(s exp ℓ, w) + r` near the hyperplane; along `V` it adds a multiple
of the residual. -/
theorem exists_diffeomorph_stretch {ℓ : V → ℝ} (hℓ : ContDiff ℝ ∞ ℓ) {C : Set V} (hC : IsCompact C)
    (hℓC : ∀ w ∉ C, ℓ w = 0) {r : ℝ × V → ℝ × V} (hr : ContDiff ℝ ∞ r) (hrc : HasCompactSupport r)
    (hrC : ∀ x : ℝ × V, x.2 ∉ C → r x = 0) (hr0 : ∀ w, r (0, w) = 0)
    (hrs : ∀ w, (fderiv ℝ r (0, w) (1, 0)).1 = 0) {R : ℝ} (hR : 0 < R) :
    ∃ (Γ : (ℝ × V) ≃ₘ⟮𝓘(ℝ, ℝ × V), 𝓘(ℝ, ℝ × V)⟯ (ℝ × V)) (z : ℝ → ℝ),
      (∀ s, z s ∈ Icc (0 : ℝ) 1) ∧
      (∀ᶠ s in 𝓝 0, z s = 1 ∧ ∀ w, Γ (s, w) = (s * Real.exp (ℓ w) + (r (s, w)).1,
        w + (r (s, w)).2)) ∧
      (∀ x ∉ Icc (-(R / 2)) (R / 2) ×ˢ C, Γ x = x) ∧ (∀ w, Γ (0, w) = (0, w)) ∧
      (∀ x, SignType.sign (Γ x).1 = SignType.sign x.1) ∧
      (∀ s, Bijective fun w => (Γ (s, w)).2) ∧
      ∀ s w, (Γ (s, w)).2 = w + z s • (r (s, w)).2 := by
  obtain ⟨M₀, hM₀⟩ := hℓ.continuous.bounded_above_of_compact_support
    (HasCompactSupport.intro hC hℓC)
  obtain ⟨M₁, hM₁⟩ := (hℓ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((HasCompactSupport.intro hC hℓC).fderiv ℝ)
  obtain ⟨M₂, hM₂1, hM₂, hnear⟩ := exists_residual_bounds hr hrc hr0 hrs
  set M : ℝ := max (max M₀ M₁) M₂ with hMdef
  have hM : 1 ≤ M := hM₂1.trans (le_max_right _ _)
  have hℓM : ∀ w, |ℓ w| ≤ M := fun w => (hM₀ w).trans ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨φ, hφ, hφI, hφ1, hφ0, hφd⟩ := exists_log_plateau (half_pos hR)
    (show 0 < 1 / (2 * M) by positivity)
  obtain ⟨Z, hZ, hZI, hZ1, CZ, hCZ, hCZ2, hZ0⟩ := Manifold.exists_contDiff_eq_one_near
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) (isOpen_Ioo (a := (-2 : ℝ)) (b := 2))
    (Icc_subset_Ioo (by norm_num) (by norm_num))
  obtain ⟨BZ₀, hBZ₀⟩ := (hZ.continuous_deriv (by simp)).bounded_above_of_compact_support
    (HasCompactSupport.deriv (HasCompactSupport.intro hCZ hZ0))
  set BZ : ℝ := max BZ₀ 0 with hBZdef
  have hBZ : 0 ≤ BZ := le_max_right _ _
  set b : ℝ := Real.exp (-M) with hb
  have hb0 : 0 < b := Real.exp_pos _
  have hb1 : b ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  set β : ℝ := (2 * BZ + 1) * M with hβ
  have hβ1 : 1 ≤ β := one_le_mul_of_one_le_of_one_le (by linarith) hM
  have hBβ : 2 * BZ + 1 ≤ β := le_mul_of_one_le_right (by linarith) hM
  set e : ℝ := b / (32 * β) with he
  have he0 : 0 < e := by positivity
  have heβ : e * β = b / 32 := by rw [he]; field_simp
  have hees : e ≤ 1 / 32 := (le_mul_of_one_le_right he0.le hβ1).trans (by linarith [heβ])
  obtain ⟨η, hη, hr'⟩ := hnear e he0
  set c : ℝ := min (η / 3) (min (R / 5) (b / (64 * Real.exp M * M * β))) with hcdef
  have hc : 0 < c := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hcη : 2 * c ≤ η := by
    linarith [min_le_left (η / 3) (min (R / 5) (b / (64 * Real.exp M * M * β)))]
  have hcR : 2 * c ≤ R / 2 := by
    linarith [(min_le_right (η / 3) (min (R / 5) (b / (64 * Real.exp M * M * β)))).trans
      (min_le_left _ _)]
  have hcb : c * (64 * Real.exp M * M * β) ≤ b := by
    rw [← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  let z : ℝ → ℝ := fun s => Z (s / c)
  have hz : ContDiff ℝ ∞ z := hZ.comp (contDiff_id.div_const c)
  have hzI : ∀ s, z s ∈ Icc (0 : ℝ) 1 := fun s => hZI _
  have hzfar : ∀ s, 2 * c ≤ |s| → z =ᶠ[𝓝 s] fun _ => 0 := fun s hs => by
    have hsc : s / c ∉ CZ := fun h => by
      have h' := abs_lt.2 (hCZ2 h)
      rw [abs_div, abs_of_pos hc, div_lt_iff₀ hc] at h'
      linarith
    filter_upwards [((hCZ.isClosed.isOpen_compl).preimage
      (continuous_id.div_const c)).mem_nhds hsc] with t ht using hZ0 _ ht
  have hzd : ∀ s, HasDerivAt z (deriv Z (s / c) * c⁻¹) s := fun s => by
    have h := ((hZ.differentiable (by simp)) (s / c)).hasDerivAt.comp s
      ((hasDerivAt_id s).div_const c)
    rwa [one_div] at h
  let A : ℝ → V → ℝ := fun s w => s * Real.exp (φ s * ℓ w) + z s * (r (s, w)).1
  let B : ℝ → V → V := fun s w => w + z s • (r (s, w)).2
  have hA : ContDiff ℝ ∞ fun x : ℝ × V => A x.1 x.2 :=
    (contDiff_fst.mul (Real.contDiff_exp.comp ((hφ.comp contDiff_fst).mul
      (hℓ.comp contDiff_snd)))).add ((hz.comp contDiff_fst).mul hr.fst)
  have hB : ContDiff ℝ ∞ fun x : ℝ × V => B x.1 x.2 :=
    contDiff_snd.add ((hz.comp contDiff_fst).smul hr.snd)
  have hslope : ∀ s w, b / 4 ≤ deriv (fun t => A t w) s ∧ ‖deriv (fun t => B t w) s‖ ≤ β :=
    fun s w => slopes_stretch (c := c) (e := e) (BZ := BZ) ((hφ.differentiable (by simp)) s).hasDerivAt
      (hφI s) (hzd s) (hzI s)
      ((hr.differentiable (by simp) (s, w)).hasFDerivAt.comp_hasDerivAt s
        (HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s w)))
      (hℓM w) ((mul_le_mul_of_nonneg_right (hφd s) (by linarith)).trans_eq (by field_simp)) rfl
      (fun h => ⟨(hzfar s h).self_of_nhds,
        (hzd s).unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq (hzfar s h))⟩) hc
      (by
        rw [abs_mul, abs_inv, abs_of_pos hc, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right ((hBZ₀ _).trans (le_max_left _ _)) hc.le)
      (fun h => ⟨(hr' s w (h.trans hcη)).1, (hr' s w (h.trans hcη)).2.1⟩) he0.le (by linarith) hBZ
      (by nlinarith [mul_le_mul_of_nonneg_left hBβ he0.le])
      ((hM₂ s w).1.trans (le_max_right _ _))
      ((hM₂ s w).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)))
  have hslice : ∀ s w, HasFDerivAt (fun v => r (s, v))
      ((fderiv ℝ r (s, w)).comp (ContinuousLinearMap.inr ℝ ℝ V)) w := fun s w =>
    (hr.differentiable (by simp) (s, w)).hasFDerivAt.comp w
      ((hasFDerivAt_const s w).prodMk (hasFDerivAt_id w))
  have hlip2 : ∀ s, |s| ≤ 2 * c → LipschitzWith e.toNNReal fun w => r (s, w) := fun s hs => by
    refine lipschitzWith_of_nnnorm_fderiv_le (fun w => (hslice s w).differentiableAt) fun w => ?_
    rw [(hslice s w).fderiv, ← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ he0.le]
    exact ContinuousLinearMap.opNorm_le_bound _ he0.le fun v => by
      simpa using (hr' s w (hs.trans hcη)).2.2 v
  have hBw : ∀ s, LipschitzWith e.toNNReal fun w => B s w - w := fun s => by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    simp only [B, dist_eq_norm, add_sub_cancel_left, ← smul_sub]
    rcases le_or_gt (2 * c) |s| with hs | hs
    · rw [(hzfar s hs).self_of_nhds, zero_smul, norm_zero]
      positivity
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hzI s).1]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hzI s).2).trans ?_
      rw [← Prod.snd_sub]
      exact (norm_snd_le _).trans ((hlip2 s hs.le).norm_sub_le u v)
  set γ : ℝ≥0 := (2 * c * Real.exp M * M + e).toNNReal with hγ
  have hAw : ∀ s, |s| ≤ 2 * c → LipschitzWith γ fun w => A s w := fun s hs => by
    have hd : ∀ w, HasFDerivAt (fun v => s * Real.exp (φ s * ℓ v))
        (s • Real.exp (φ s * ℓ w) • φ s • fderiv ℝ ℓ w) w := fun w =>
      (((hℓ.differentiable (by simp)) w).hasFDerivAt.const_mul (φ s)).exp.const_mul s
    have h1 : LipschitzWith (2 * c * Real.exp M * M).toNNReal
        fun w => s * Real.exp (φ s * ℓ w) := by
      refine lipschitzWith_of_nnnorm_fderiv_le (fun w => (hd w).differentiableAt) fun w => ?_
      rw [(hd w).fderiv, ← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by positivity),
        norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), abs_of_nonneg (hφI s).1]
      have h1 : φ s * ‖fderiv ℝ ℓ w‖ ≤ M := (mul_le_of_le_one_left (norm_nonneg _) (hφI s).2).trans
        ((hM₁ w).trans ((le_max_right _ _).trans (le_max_left _ _)))
      have h2 : Real.exp (φ s * ℓ w) ≤ Real.exp M := Real.exp_le_exp.2 <|
        (le_abs_self _).trans <| by
          rw [abs_mul, abs_of_nonneg (hφI s).1]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hφI s).2).trans (hℓM w)
      calc |s| * (Real.exp (φ s * ℓ w) * (φ s * ‖fderiv ℝ ℓ w‖))
          ≤ 2 * c * (Real.exp M * M) := mul_le_mul hs (mul_le_mul h2 h1
            (mul_nonneg (hφI s).1 (norm_nonneg _)) (Real.exp_pos _).le)
            (mul_nonneg (Real.exp_pos _).le (mul_nonneg (hφI s).1 (norm_nonneg _))) (by positivity)
        _ = 2 * c * Real.exp M * M := by ring
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    rw [hγ, Real.coe_toNNReal _ (by positivity), add_mul]
    refine (dist_add_add_le _ _ _ _).trans (add_le_add ?_ ?_)
    · exact (h1.dist_le_mul u v).trans_eq (by rw [Real.coe_toNNReal _ (by positivity)])
    · rw [dist_eq_norm, ← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hzI s).1]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hzI s).2).trans ?_
      rw [← Prod.fst_sub, dist_eq_norm]
      exact (norm_fst_le _).trans (((hlip2 s hs).norm_sub_le u v).trans_eq
        (by rw [Real.coe_toNNReal _ he0.le]))
  have hfar : ∀ x ∉ Icc (-(R / 2)) (R / 2) ×ˢ C, A x.1 x.2 = x.1 ∧ B x.1 x.2 = x.2 := by
    rintro ⟨s, w⟩ hx
    rcases not_and_or.1 hx with h | h
    · have hs : R / 2 ≤ |s| := not_lt.1 fun h' => h ⟨(abs_lt.1 h').1.le, (abs_lt.1 h').2.le⟩
      simp [A, B, hφ0 s hs, (hzfar s (hcR.trans hs)).self_of_nhds]
    · simp [A, B, hℓC w h, hrC (s, w) h]
  obtain ⟨Γ, hΓ, hbij⟩ := exists_diffeomorph_of_slopes hA hB (α := b / 4) (β := β) (γ := γ)
    (κ := e.toNNReal) (by rw [Real.toNNReal_lt_one]; linarith) (by
      rw [hγ, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ he0.le]
      nlinarith [heβ, hcb]) (by linarith) (fun s w => (hslope s w).1) (fun s w => (hslope s w).2) hBw
    (fun s => (le_or_gt |s| (2 * c)).imp (hAw s) fun h => (hzfar s h.le).eventuallyEq_nhds.mono
      fun t ht w => by simp [B, ht.self_of_nhds])
    (isCompact_Icc.prod hC) hfar
  have hA0 : ∀ w, A 0 w = 0 := fun w => by simp [A, hr0]
  have hmono : ∀ w, StrictMono fun t => A t w := fun w =>
    strictMono_of_deriv_pos fun t => lt_of_lt_of_le (by linarith) (hslope t w).1
  refine ⟨Γ, z, hzI, ?_, fun x hx => (hΓ x).trans (Prod.ext (hfar x hx).1 (hfar x hx).2),
    fun w => by simp [hΓ, A, B, hr0], fun x => ?_, fun s => ?_, fun s w => ?_⟩
  · filter_upwards [hφ1, Metric.ball_mem_nhds (0 : ℝ) hc] with s h1 hs
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs
    have hz1 : z s = 1 := hZ1.self_of_nhdsSet _ (abs_le.1 (by
      rw [abs_div, abs_of_pos hc, div_le_one hc]
      exact hs.le))
    exact ⟨hz1, fun w => by simp [hΓ, A, B, h1, hz1]⟩
  · rw [hΓ]
    show SignType.sign (A x.1 x.2) = _
    rcases lt_trichotomy x.1 0 with h | h | h
    · rw [sign_neg h, sign_neg (hA0 x.2 ▸ hmono x.2 h)]
    · rw [h, hA0]
    · rw [sign_pos h, sign_pos (hA0 x.2 ▸ hmono x.2 h)]
  · simp only [hΓ]
    exact hbij s
  · rw [hΓ]

/-- **A germ fixing a hyperplane pointwise extends to a diffeomorphism with small support.** -/
theorem exists_diffeomorph_eq_germ_half {K O : Set V} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) {W : Set (ℝ × V)} (hW : IsOpen W) (hKW : ∀ w ∈ K, ((0 : ℝ), w) ∈ W)
    {g : ℝ × V → ℝ × V} (hg : ContDiffOn ℝ ∞ g W)
    (hfix : ∀ w, (0, w) ∈ W → g (0, w) = (0, w))
    (hpos : ∀ w ∈ K, 0 < (fderiv ℝ g (0, w) (1, 0)).1) {R : ℝ} (hR : 0 < R) :
    ∃ (Γ : (ℝ × V) ≃ₘ⟮𝓘(ℝ, ℝ × V), 𝓘(ℝ, ℝ × V)⟯ (ℝ × V)) (ζ : ℝ → ℝ) (W' : Set V) (ε : ℝ),
      0 < ε ∧ IsOpen W' ∧ K ⊆ W' ∧ W' ⊆ O ∧
      (∀ s w, |s| < ε → w ∈ W' → Γ (s, w) = g (s, w)) ∧
      (∃ C, IsCompact C ∧ C ⊆ Ioo (-R) R ×ˢ O ∧ ∀ x ∉ C, Γ x = x) ∧
      (∀ w, Γ (0, w) = (0, w)) ∧ (∀ x, SignType.sign (Γ x).1 = SignType.sign x.1) ∧
      (∀ s, Bijective fun w => (Γ (s, w)).2) ∧ (∀ s, ζ s ∈ Icc (0 : ℝ) 1) ∧
      ∀ s, ∀ w ∈ W', ((s, w) ∈ W ∨ ζ s = 0) ∧
        (Γ (s, w)).2 = w + ζ s • ((g (s, w)).2 - w) := by
  classical
  -- the stretch on the hyperplane
  set U₀ : Set V := (fun w => ((0 : ℝ), w)) ⁻¹' W ∩ O
  have hU₀o : IsOpen U₀ := (hW.preimage (continuous_const.prodMk continuous_id)).inter hO
  let l : V → ℝ := fun w => (fderiv ℝ g (0, w) (1, 0)).1
  have hl : ContDiffOn ℝ ∞ l U₀ :=
    (((hg.fderiv_of_isOpen hW (m := ∞) (by simp)).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn fun w hw => hw.1).clm_apply
        contDiffOn_const).fst
  set U : Set V := U₀ ∩ l ⁻¹' Ioi 0
  have hU : IsOpen U := hl.continuousOn.isOpen_inter_preimage hU₀o isOpen_Ioi
  obtain ⟨χ, hχ, -, hχ1, C, hC, hCU, hχ0⟩ := Manifold.exists_contDiff_eq_one_near hK hU
    fun w hw => ⟨⟨hKW w hw, hKO hw⟩, hpos w hw⟩
  obtain ⟨ρ, hρ, hρW⟩ : ∃ ρ > (0 : ℝ), Icc (-ρ) ρ ×ˢ C ⊆ W := by
    obtain ⟨u, v, hu, -, h0u, hCv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
      hC hW (by rintro ⟨s, w⟩ ⟨rfl, hw⟩; exact (hCU hw).1.1)
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hu 0 (h0u rfl)
    refine ⟨ρ / 2, by positivity, fun x hx => huv ⟨hball ?_, hCv hx.2⟩⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact lt_of_le_of_lt (abs_le.2 hx.1) (by linarith)
  obtain ⟨θ, hθ, hθI, hθ1, Cθ, -, hCθ, hθ0⟩ := Manifold.exists_contDiff_eq_one_near
    (isCompact_singleton (x := (0 : ℝ))) (isOpen_Ioo (a := -ρ) (b := ρ))
    (singleton_subset_iff.2 ⟨by linarith, hρ⟩)
  rw [nhdsSet_singleton] at hθ1
  obtain ⟨r, hr, hrc, hrmem, hrW, hrzero, hr0, hrs⟩ := exists_residual hC hU hCU hW hρ hρW hg hfix
    (hl.mono inter_subset_left) (fun w _ => rfl) hχ hχ0 hθ hθ1
    fun s hs => hθ0 s fun h => hs (Ioo_subset_Icc_self (hCθ h))
  -- the logarithm of the stretch, cut off
  let ℓ : V → ℝ := fun w => if w ∈ U then χ w * Real.log (l w) else 0
  have hℓC : ∀ w ∉ C, ℓ w = 0 := fun w hw => by
    simp only [ℓ]
    split_ifs
    · rw [hχ0 w hw, zero_mul]
    · rfl
  have hℓ : ContDiff ℝ ∞ ℓ := by
    refine contDiff_iff_contDiffAt.2 fun w => ?_
    by_cases hw : w ∈ C
    · refine (hχ.contDiffAt.mul ((hl.contDiffAt (hU₀o.mem_nhds (hCU hw).1)).log
        (ne_of_gt (hCU hw).2))).congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds (hCU hw)] with y hy using if_pos hy
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hw] with y hy using hℓC y hy
  obtain ⟨Γ, z, hzI, hev, hfar, hΓ0, hsign, hbij, hΓ2⟩ := exists_diffeomorph_stretch hℓ hC hℓC hr
    hrc (fun x hx => hrzero x (by rw [hχ0 _ hx, mul_zero])) hr0 hrs hR
  obtain ⟨W', hW'o, hKW', hW'⟩ := mem_nhdsSet_iff_exists.1 hχ1
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 (hev.and hθ1)
  refine ⟨Γ, fun s => z s * θ s, W' ∩ U, ε, hε, hW'o.inter hU,
    subset_inter hKW' fun w hw => ⟨⟨hKW w hw, hKO hw⟩, hpos w hw⟩, fun w hw => hw.2.1.2,
    fun s w hs hw => ?_, ⟨_, isCompact_Icc.prod hC, ?_, hfar⟩, hΓ0, hsign, hbij,
    fun s => ⟨mul_nonneg (hzI s).1 (hθI s).1, mul_le_one₀ (hzI s).2 (hθI s).1 (hθI s).2⟩,
    fun s w hw => ?_⟩
  · obtain ⟨⟨-, h1⟩, h2⟩ := hεP (y := s) (by simpa using hs)
    have hχw : χ w = 1 := hW' hw.1
    have hsw : (s, w) ∈ W := hrmem (s, w) (by simp [h2, hχw])
    rw [h1 w, show ℓ w = Real.log (l w) by simp only [ℓ, if_pos hw.2, hχw, one_mul],
      Real.exp_log hw.2.2, hrW (s, w) hsw hw.2, h2, hχw]
    simp
  · rintro x ⟨hx1, hx2⟩
    exact ⟨⟨by linarith [hx1.1], by linarith [hx1.2]⟩, (hCU hx2).1.2⟩
  · have hχw : χ w = 1 := hW' hw.1
    refine ⟨(eq_or_ne (θ s) 0).symm.imp (fun h => hrmem (s, w) (by simp [h, hχw]))
      fun h => mul_eq_zero_of_right _ h, ?_⟩
    rw [hΓ2]
    rcases eq_or_ne (θ s) 0 with h | h
    · simp [hrzero (s, w) (by rw [h, zero_mul]), h]
    · have hsw : (s, w) ∈ W := hrmem (s, w) (by simp [h, hχw])
      simp [hrW (s, w) hsw hw.2, hχw, smul_smul]

end DefectTQFT
