/-
Coordinates of a cylinder with a complex structure that tends to the standard one.
-/
import Canon.Lemmas.ContinuousLog.Basic
import Canon.Lemmas.EmbeddedContact.SheetedEnd.PuncturedPlane
import Canon.Lemmas.Lasagna.CoreFilling.FramingPath
import Canon.Lemmas.Topology.CircleLog
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Coordinates of a cylinder

A complex structure on the cylinder that is near the standard one and tends to it at one end has a
global holomorphic coordinate. At that end it is nearly a translation on each window of fixed size.

## Main result

* `EmbeddedContact.Ends.exists_cylinder_coordinate`: the coordinate.
-/

open Complex Filter Function Metric Set Topology
open scoped ContDiff Real

noncomputable section

namespace EmbeddedContact.Ends

/-- The exponential map of the cylinder of circumference one. Plus infinity goes to zero. -/
private def cylinderExp (w : ℂ) : ℂ := exp (-(2 * π * w))

private theorem comap_re_atTop : comap re atTop = comap cylinderExp (𝓝 0) := by
  have h1 : (fun w => ‖cylinderExp w‖) =
      Real.exp ∘ Neg.neg ∘ OrderIso.mulLeft₀ (2 * π) Real.two_pi_pos ∘ re := by
    funext w
    simp [cylinderExp, norm_exp]
  rw [← comap_norm_nhds_zero, comap_comap]
  change _ = comap (fun w => ‖cylinderExp w‖) _
  rw [h1, ← comap_comap, Real.comap_exp_nhds_zero, ← comap_comap, comap_neg_atBot, ← comap_comap,
    OrderIso.comap_atTop]

private theorem two_pi_ne : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'

private theorem cylinderExp_eq_iff {w w' : ℂ} :
    cylinderExp w = cylinderExp w' ↔ ∃ n : ℤ, w = w' + n * I := by
  rw [cylinderExp, cylinderExp, exp_eq_exp_iff_exists_int]
  refine ⟨fun ⟨n, h⟩ => ⟨-n, ?_⟩, fun ⟨n, h⟩ => ⟨-n, ?_⟩⟩
  · refine mul_left_cancel₀ two_pi_ne ?_
    push_cast
    linear_combination -h
  · rw [h]
    push_cast
    ring

private theorem cylinderExp_add (w v : ℂ) :
    cylinderExp (w + v) = cylinderExp w * cylinderExp v := by
  rw [cylinderExp, mul_add, neg_add, exp_add]
  rfl

private theorem contDiff_cylinderExp : ContDiff ℝ ∞ cylinderExp :=
  ((contDiff_const.mul contDiff_id).neg).cexp

private theorem cylinderExp_log {z : ℂ} (hz : z ≠ 0) : cylinderExp (-(log z / (2 * π))) = z := by
  rw [cylinderExp, mul_neg, neg_neg, mul_div_cancel₀ _ two_pi_ne, exp_log hz]

/-- A smooth function on the cylinder is a smooth function on the punctured plane. -/
private theorem exists_comp_cylinderExp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : ℂ → F} (hc : ContDiff ℝ ∞ c) (hp : ∀ w, c (w + I) = c w) :
    ∃ b : ℂ → F, ContDiffOn ℝ ∞ b {0}ᶜ ∧ ∀ w, b (cylinderExp w) = c w := by
  have hb (w : ℂ) : c (-(log (cylinderExp w) / (2 * π))) = c w := by
    obtain ⟨n, hn⟩ := cylinderExp_eq_iff.1 (cylinderExp_log (z := cylinderExp w) (exp_ne_zero _))
    rw [hn]
    exact (show Periodic c I from hp).int_mul n w
  refine ⟨fun z => c (-(log z / (2 * π))), fun z hz => ContDiffAt.contDiffWithinAt ?_, hb⟩
  have h1 : ContDiffAt ℝ ∞ (fun y => c (-(log z / (2 * π)) - log (y / z) / (2 * π))) z := by
    refine hc.contDiffAt.comp z (contDiffAt_const.sub (ContDiffAt.div_const ?_ _))
    exact ContDiffAt.comp z ((contDiffAt_log (by simp [div_self hz])).restrict_scalars ℝ)
      (contDiffAt_id.div_const z)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hz] with y hy
  rw [← hb (_ - _)]
  congr 5
  rw [cylinderExp, mul_sub, neg_sub, sub_eq_neg_add, exp_add, ← cylinderExp, cylinderExp_log hz,
    mul_div_cancel₀ _ two_pi_ne, exp_log (div_ne_zero hy hz), mul_div_cancel₀ _ hz]

private theorem hasFDerivAt_cylinderExp (w : ℂ) :
    HasFDerivAt cylinderExp (.mul ℝ ℂ (-(2 * π) * cylinderExp w)) w := by
  have h1 : HasDerivAt cylinderExp (cylinderExp w * -(2 * π * 1)) w :=
    ((hasDerivAt_id w).const_mul (2 * π : ℂ)).neg.cexp
  refine (h1.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
  ext v
  simp
  all_goals ring

/-- **Coordinates of a cylinder** for a complex structure that tends to the standard one at one end.
There they are nearly translations. -/
theorem exists_cylinder_coordinate {c : ℂ → ℂ →L[ℝ] ℂ} (hc : ContDiff ℝ ∞ c)
    (hp : ∀ w, c (w + I) = c w) (h2 : ∀ w v, c w (c w v) = -v)
    (hb : ∀ w v, ‖c w v - I * v‖ ≤ ‖v‖ / 2)
    (h0 : ∀ ε > 0, ∀ᶠ w in comap re atTop, ∀ v, ‖c w v - I * v‖ ≤ ε * ‖v‖) :
    ∃ g : ℂ → ℂ, ContDiff ℝ ∞ g ∧ Bijective g ∧ (∀ w (n : ℤ), g (w + n * I) = g w + n * I) ∧
      (∀ w v, fderiv ℝ g w (I * v) = c (g w) (fderiv ℝ g w v)) ∧
      comap (fun w => (g w).re) atTop = comap re atTop ∧
      ∀ M, ∀ ε > 0, ∀ᶠ w in comap re atTop, ∀ v, ‖v‖ ≤ M → ‖g (w + v) - g w - v‖ ≤ ε := by
  obtain ⟨b, hb1, hb2⟩ := exists_comp_cylinderExp hc hp
  set A : ℂ → ℂ →L[ℝ] ℂ := update (fun z => (ContinuousLinearMap.mul ℝ ℂ z).comp
    ((b z).comp (.mul ℝ ℂ z⁻¹))) 0 (.mul ℝ ℂ I) with hAdef
  have hE (w : ℂ) : cylinderExp w ≠ 0 := exp_ne_zero _
  have hAE (w v : ℂ) : A (cylinderExp w) v =
      cylinderExp w * c w ((cylinderExp w)⁻¹ * v) := by
    rw [hAdef, update_of_ne (hE w), ← hb2]
    rfl
  have hA0 (v : ℂ) : A 0 v = I * v := by simp [hAdef]
  have hcase (z : ℂ) : z = 0 ∨ ∃ w, cylinderExp w = z := by
    rcases eq_or_ne z 0 with h | h
    exacts [.inl h, .inr ⟨_, cylinderExp_log h⟩]
  have hAn (w v : ℂ) {ε : ℝ} (h : ∀ v, ‖c w v - I * v‖ ≤ ε * ‖v‖) :
      ‖A (cylinderExp w) v - I * v‖ ≤ ε * ‖v‖ := by
    have h1 := mul_le_mul_of_nonneg_left (h ((cylinderExp w)⁻¹ * v)) (norm_nonneg (cylinderExp w))
    rw [← norm_mul, mul_sub, mul_left_comm _ ε, ← norm_mul, mul_left_comm _ I,
      mul_inv_cancel_left₀ (hE w)] at h1
    rwa [hAE]
  have hG := exists_punctured_coordinate (A := A) ?_ ?_ ?_ ?_
  · obtain ⟨G, G0, hG, -, hGA, hGn⟩ := hG
    have hGE (w : ℂ) : G (cylinderExp w) ≠ 0 := G0 ▸ G.injective.ne (hE w)
    have hs (w : ℂ) : ContDiffAt ℝ ∞ (fun w => G (cylinderExp w)) w :=
      ((hG.contDiffAt (isOpen_compl_singleton.mem_nhds (hE w))).comp w
        contDiff_cylinderExp.contDiffAt)
    obtain ⟨l, hl, hlG⟩ := CircleLog.exists_continuous_log (fun w => G (cylinderExp w))
      (G.continuous.comp contDiff_cylinderExp.continuous) hGE
    obtain ⟨g, hgs, hg⟩ : ∃ g : ℂ → ℂ, ContDiff ℝ ∞ g ∧
        ∀ w, cylinderExp (g w) = G (cylinderExp w) := by
      refine ⟨fun w => -(l w / (2 * π)), contDiff_iff_contDiffAt.2 fun w =>
        ((Lasagna.contDiffAt_of_exp_eq hl.continuousAt (hs w) (.of_forall hlG)).div_const _).neg,
        fun w => ?_⟩
      rw [cylinderExp, mul_neg, neg_neg, mul_div_cancel₀ _ two_pi_ne, hlG]
    have hgc := hgs.continuous
    -- nearly a translation
    have hnear (M ε : ℝ) (hε : 0 < ε) : ∀ᶠ w in comap re atTop, ∀ v, ‖v‖ ≤ M →
        ‖g (w + v) - g w - v‖ ≤ ε := by
      set η := min (1 / 2) ε
      have hE0 : Tendsto cylinderExp (comap re atTop) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨comap_re_atTop ▸ tendsto_comap, .of_forall hE⟩
      filter_upwards [hE0.eventually (hGn (Real.exp (2 * π * M)) (η * Real.exp (-(2 * π * M)))
        (by positivity))] with w hw v hv
      set q : ℂ → ℂ := fun v => -(2 * π * (g (w + v) - g w - v)) with hq
      have hqc : Continuous q := continuous_const.mul (((hgc.comp (continuous_const.add
        continuous_id)).sub continuous_const).sub continuous_id) |>.neg
      have h1 (v : ℂ) (hv : ‖v‖ ≤ M) : ‖exp (q v) - 1‖ ≤ η := by
        have hv' := (abs_le.1 ((abs_re_le_norm v).trans hv))
        have hn : ‖cylinderExp v‖ = Real.exp (-(2 * π * v.re)) := by simp [cylinderExp, norm_exp]
        have h4 := hw (cylinderExp v) (by
          rw [hn]
          exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos]))
        have h5 : exp (q v) * (G (cylinderExp w) * cylinderExp v) =
            G (cylinderExp w * cylinderExp v) := by
          rw [← cylinderExp_add, ← hg, ← hg]
          simp only [hq, cylinderExp, ← exp_add]
          congr 1
          ring
        have h6 : (exp (q v) - 1) * (G (cylinderExp w) * cylinderExp v) =
            G (cylinderExp w * cylinderExp v) - G (cylinderExp w) * cylinderExp v := by
          rw [← h5]
          ring
        rw [← h6, norm_mul, norm_mul, hn] at h4
        have h7 := norm_pos_iff.2 (hGE w)
        have h8 : Real.exp (-(2 * π * M)) ≤ Real.exp (-(2 * π * v.re)) :=
          Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
        refine le_of_mul_le_mul_right (h4.trans ?_) (mul_pos h7 (Real.exp_pos _))
        rw [mul_assoc, mul_comm ‖G (cylinderExp w)‖]
        gcongr
      have h3 := ContinuousLog.exists_int_of_exp_eq
          (convex_closedBall (0 : ℂ) M).isPreconnected (φ := q) (ψ := fun v => log (exp (q v)))
          hqc.continuousOn (hqc.cexp.continuousOn.clog fun v hv => ?_)
          (fun v _ => (exp_log (exp_ne_zero _)).symm)
          (mem_closedBall_self ((norm_nonneg v).trans hv))
      · obtain ⟨n, hn⟩ := h3
        have h4 := hn 0 (mem_closedBall_self ((norm_nonneg v).trans hv))
        have h5 := hn v (mem_closedBall_zero_iff.2 hv)
        have h6 : q 0 = 0 := by simp [hq]
        simp only [h6, exp_zero, log_one, zero_add] at h4
        rw [← h4, add_zero] at h5
        have h7 := norm_log_one_add_half_le_self ((h1 v hv).trans (min_le_left _ _))
        rw [add_sub_cancel, ← h5, hq, norm_neg, norm_mul] at h7
        have h8 : ‖(2 * π : ℂ)‖ = 2 * π := by simp [Real.pi_pos.le]
        rw [h8] at h7
        have h9 := (h1 v hv).trans (min_le_right _ _)
        nlinarith [Real.two_le_pi, norm_nonneg (g (w + v) - g w - v)]
      · have h4 := mem_slitPlane_of_norm_lt_one (((h1 v (mem_closedBall_zero_iff.1 hv)).trans
          (min_le_left _ _)).trans_lt one_half_lt_one)
        rwa [add_sub_cancel] at h4
    have hadd (w : ℂ) : g (w + I) = g w + I := by
      obtain ⟨n, hn⟩ := ContinuousLog.exists_int_of_exp_eq isPreconnected_univ
        (φ := fun w => -(2 * π * g (w + I))) (ψ := fun w => -(2 * π * g w))
        (continuous_const.mul (hgc.comp (continuous_add_const I))).neg.continuousOn
        (continuous_const.mul hgc).neg.continuousOn (fun w _ => by
          change cylinderExp _ = cylinderExp _
          rw [hg, hg, (cylinderExp_eq_iff (w' := w)).2 ⟨1, by simp⟩]) (mem_univ 0)
      have h1 (w : ℂ) : g (w + I) = g w - n * I := by
        refine mul_left_cancel₀ two_pi_ne ?_
        linear_combination -hn w (mem_univ w)
      have : (comap re atTop).NeBot := atTop_neBot.comap_of_surj fun x => ⟨x, ofReal_re x⟩
      obtain ⟨w', hw'⟩ := (hnear 1 (1 / 2) (by norm_num)).exists
      have h3 := hw' I norm_I.le
      have h4 : g (w' + I) - g w' - I = ((-(n + 1) : ℤ) : ℂ) * I := by
        rw [h1]
        push_cast
        ring
      rw [h4, norm_mul, norm_I, mul_one, norm_intCast] at h3
      have h5 : |-(n + 1)| < 1 := by
        rw [← Int.cast_lt (R := ℝ)]
        push_cast at h3 ⊢
        linarith
      have h6 : n = -1 := by linarith [Int.abs_lt_one_iff.1 h5]
      rw [h1, h6]
      push_cast
      ring
    have haddn (w : ℂ) (n : ℤ) : g (w + n * I) = g w + n * I := by
      have h1 : Periodic (fun w => g w - w) I := fun w => by
        change g (w + I) - (w + I) = g w - w
        rw [hadd, add_sub_add_right_eq_sub]
      linear_combination h1.int_mul n w
    refine ⟨g, hgs, ⟨fun w w' h => ?_, fun y => ?_⟩, haddn, fun w v => ?_, ?_, hnear⟩
    · obtain ⟨n, rfl⟩ := cylinderExp_eq_iff.1 (G.injective ((hg w).symm.trans (h ▸ hg w')))
      simpa [haddn] using h
    · obtain ⟨w, hw⟩ := (hcase (G.symm (cylinderExp y))).resolve_left fun h => hE y (by
        rw [← G.apply_symm_apply (cylinderExp y), h, G0])
      obtain ⟨n, hn⟩ := cylinderExp_eq_iff.1 (show cylinderExp (g w) = cylinderExp y by
        rw [hg, hw, G.apply_symm_apply])
      refine ⟨w + (-n : ℤ) * I, ?_⟩
      rw [haddn, hn]
      push_cast
      ring
    · have h1 (v : ℂ) : -(2 * π) * cylinderExp (g w) * fderiv ℝ g w v =
          fderiv ℝ G (cylinderExp w) (-(2 * π) * cylinderExp w * v) := by
        have h3 := (hasFDerivAt_cylinderExp (g w)).comp w
          (hgs.differentiable (by simp) w).hasFDerivAt
        have h4 := (((hG.contDiffAt (isOpen_compl_singleton.mem_nhds (hE w))).differentiableAt
          (by simp)).hasFDerivAt).comp w (hasFDerivAt_cylinderExp w)
        exact congr($(h3.unique (h4.congr_of_eventuallyEq (.of_forall hg))) v)
      have h3 := h1 (I * v)
      rw [mul_left_comm _ I, hGA _ (hE w), ← h1, ← hg, hAE] at h3
      have h4 : (cylinderExp (g w))⁻¹ * (-(2 * π) * cylinderExp (g w) * fderiv ℝ g w v) =
          (-(2 * π) : ℝ) • fderiv ℝ g w v := by
        rw [real_smul]
        field_simp [hE (g w)]
        push_cast
        ring
      rw [h4, map_smul, real_smul] at h3
      refine mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.2 two_pi_ne) (hE (g w))) (h3.trans ?_)
      push_cast
      ring
    · change comap (re ∘ g) _ = _
      rw [← comap_comap, comap_re_atTop, comap_comap, show cylinderExp ∘ g = G ∘ cylinderExp from
        funext hg, ← comap_comap, G.comap_nhds_eq, G.symm_apply_eq.2 G0.symm]
  · refine ContDiffOn.congr (f := fun z => (ContinuousLinearMap.mul ℝ ℂ z).comp
      ((b z).comp (.mul ℝ ℂ z⁻¹))) ?_ fun z hz => update_of_ne hz _ _
    exact (ContinuousLinearMap.contDiff _).contDiffOn.clm_comp (hb1.clm_comp
      ((ContinuousLinearMap.contDiff (.mul ℝ ℂ)).comp_contDiffOn
        (contDiffOn_inv ℝ)))
  · intro z v
    rcases hcase z with rfl | ⟨w, rfl⟩
    · rw [hA0, hA0, ← mul_assoc, I_mul_I, neg_one_mul]
    · rw [hAE, hAE, inv_mul_cancel_left₀ (hE w), h2, mul_neg, mul_inv_cancel_left₀ (hE w)]
  · intro z v
    rcases hcase z with rfl | ⟨w, rfl⟩
    · rw [hA0, sub_self, norm_zero]
      positivity
    · rw [div_eq_inv_mul]
      exact hAn w v fun v => (hb w v).trans_eq (div_eq_inv_mul _ _)
  · intro ε hε
    have h1 := h0 ε hε
    rw [comap_re_atTop, eventually_comap] at h1
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z h3 hz v
    obtain rfl | ⟨w, rfl⟩ := hcase z
    · exact absurd rfl hz
    · exact hAn w v (h3 w rfl)

end EmbeddedContact.Ends
