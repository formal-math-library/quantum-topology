/-
Filling in a puncture of an embedded punctured disc of the plane smoothly.
-/
import Canon.Lemmas.Jordan.SmoothDisc
import Canon.Bridge.Proofs.Surface.PunctureNormal.CircleExtension
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Filling in a puncture

An orientation-preserving smooth embedding of a punctured disc of the plane which is continuous
at the centre, the origin, and fixes it agrees near a smaller circle with a smooth embedding of
the whole disc bounded by this circle, with the same image and still fixing the origin.

Route: the image of the circle is a smooth Jordan curve, so it bounds a smooth disc
(`PlaneCurve.exists_smoothDisc`), turned by a Möbius map to send the origin to the origin; read
in the disc the map of the circle extends by `Canon.exists_diffeomorph_eqOn_circle`.

## Main results

* `Canon.exists_smooth_filling`: the filling.
-/

open Complex Set Filter Function Topology Metric
open scoped ContDiff ComplexConjugate

noncomputable section

namespace Canon

/-- The disc automorphism which sends the origin to `w`, read in the plane. -/
private def discShift (w z : ℂ) : ℂ :=
  (z + w) / (1 + conj w * z)

private theorem denom_ne_zero {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) : 1 + conj w * z ≠ 0 := by
  intro h
  have h1 : ‖conj w * z‖ = 1 := by
    rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
  rw [norm_mul, RCLike.norm_conj] at h1
  nlinarith [norm_nonneg w, norm_nonneg z]

private theorem discShift_neg {w z : ℂ} (hw : ‖w‖ < 1) (hz : 1 + conj w * z ≠ 0) :
    discShift (-w) (discShift w z) = z := by
  have h1 : (1 : ℂ) - conj w * w ≠ 0 := by
    intro h
    have h1 : (1 : ℝ) - ‖w‖ ^ 2 = 0 := by
      rw [← Complex.normSq_eq_norm_sq]
      have := congrArg Complex.re h
      simpa [normSq_apply] using this
    nlinarith [norm_nonneg w]
  have h2 : (z + w) / (1 + conj w * z) + -w = z * (1 - conj w * w) / (1 + conj w * z) := by
    rw [div_add' _ _ _ hz]
    ring
  have h3 : 1 + -conj w * ((z + w) / (1 + conj w * z)) =
      (1 - conj w * w) / (1 + conj w * z) := by
    rw [mul_div_assoc', add_div' _ _ _ hz]
    ring
  simp only [discShift, map_neg]
  rw [h2, h3, div_div_div_cancel_right₀ hz, mul_div_cancel_right₀ z h1]

private theorem normSq_discShift_sub (w z : ℂ) :
    normSq (1 + conj w * z) - normSq (z + w) = (1 - normSq z) * (1 - normSq w) := by
  simp [normSq_apply]
  ring

private theorem norm_discShift {w z : ℂ} (hw : ‖w‖ < 1) (hz : 1 + conj w * z ≠ 0) :
    (‖discShift w z‖ < 1 ↔ ‖z‖ < 1) ∧ (‖discShift w z‖ = 1 ↔ ‖z‖ = 1) := by
  have hd : 0 < normSq (1 + conj w * z) := normSq_pos.2 hz
  have hw' : 0 < 1 - normSq w := by
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  have key := normSq_discShift_sub w z
  have e : ∀ x : ℂ, ‖x‖ = Real.sqrt (normSq x) := fun x => rfl
  have hN : normSq (discShift w z) = normSq (z + w) / normSq (1 + conj w * z) := map_div₀ _ _ _
  constructor
  · rw [e, e z, Real.sqrt_lt' one_pos, Real.sqrt_lt' one_pos, hN, div_lt_iff₀ hd]
    constructor <;> intro h <;> nlinarith
  · rw [e, e z, Real.sqrt_eq_one, Real.sqrt_eq_one, hN, div_eq_one_iff_eq hd.ne']
    constructor <;> intro h
    · rcases mul_eq_zero.1 (show (1 - normSq z) * (1 - normSq w) = 0 by linarith) with h' | h'
      · linarith
      · linarith
    · rw [h, sub_self, zero_mul] at key
      linarith

private theorem exists_positive_param {β₀ : ℂ → ℂ} {O : Set ℂ} (hsm : ContDiff ℝ ∞ β₀)
    (hO : IsOpen O) (hball : closedBall 0 1 ⊆ O) (hinj : InjOn β₀ O)
    (hd : ∀ z ∈ O, Injective (fderiv ℝ β₀ z)) :
    ∃ (β : ℂ → ℂ) (δ : ℝ), 0 < δ ∧ ContDiff ℝ ∞ β ∧ InjOn β (ball 0 (1 + δ)) ∧
      (∀ z ∈ ball (0 : ℂ) (1 + δ), 0 < (fderiv ℝ β z).det) ∧
      β '' sphere 0 1 = β₀ '' sphere 0 1 ∧ β '' ball 0 1 = β₀ '' ball 0 1 := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hO hball
  rw [thickening_closedBall hδ zero_le_one, add_comm] at hsub
  have hne : ∀ z ∈ ball (0 : ℂ) (1 + δ), (fderiv ℝ β₀ z).det ≠ 0 := fun z hz h => by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h)
    exact hv0 (hd z (hsub hz) (hv.trans (map_zero (fderiv ℝ β₀ z)).symm))
  have hcont : ContinuousOn (fun z => (fderiv ℝ β₀ z).det) (ball 0 (1 + δ)) :=
    (ContinuousLinearMap.continuous_det.comp (hsm.continuous_fderiv (by simp))).continuousOn
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 + δ) := mem_ball_self (by linarith)
  rcases lt_or_gt_of_ne (hne 0 h0) with hneg | hpos
  · have hall : ∀ z ∈ ball (0 : ℂ) (1 + δ), (fderiv ℝ β₀ z).det < 0 := fun z hz => by
      by_contra hcon
      obtain ⟨x, hx, hx0⟩ := (convex_ball (0 : ℂ) (1 + δ)).isPreconnected.intermediate_value
        h0 hz hcont (show (0 : ℝ) ∈ Icc _ _ from ⟨hneg.le, le_of_not_gt hcon⟩)
      exact hne x hx hx0
    have hm : ∀ z r, conj z ∈ ball (0 : ℂ) r ↔ z ∈ ball (0 : ℂ) r := fun z r => by
      simp [mem_ball_zero_iff]
    refine ⟨β₀ ∘ conjCLE, δ, hδ, hsm.comp conjCLE.contDiff, fun a ha b hb h =>
      conjCLE.injective (hinj (hsub ((hm a _).2 ha)) (hsub ((hm b _).2 hb)) h),
      fun z hz => ?_, ?_, ?_⟩
    · rw [fderiv_comp z (hsm.differentiable (by simp) _) conjCLE.differentiableAt,
        ContinuousLinearEquiv.fderiv, ContinuousLinearMap.det,
        ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      refine mul_pos_of_neg_of_neg (hall _ ((hm z _).2 hz)) ?_
      show LinearMap.det conjAe.toLinearMap < 0
      simp
    · rw [image_comp]
      congr 1
      refine Subset.antisymm (image_subset_iff.2 fun z hz => by simpa using hz) fun z hz => ?_
      exact ⟨conj z, by simpa using hz, by simp⟩
    · rw [image_comp]
      congr 1
      refine Subset.antisymm (image_subset_iff.2 fun z hz => by simpa using hz) fun z hz => ?_
      exact ⟨conj z, by simpa using hz, by simp⟩
  · refine ⟨β₀, δ, hδ, hsm, hinj.mono hsub, fun z hz => ?_, rfl, rfl⟩
    by_contra hcon
    obtain ⟨x, hx, hx0⟩ := (convex_ball (0 : ℂ) (1 + δ)).isPreconnected.intermediate_value
      hz h0 hcont (show (0 : ℝ) ∈ Icc _ _ from ⟨le_of_not_gt hcon, hpos.le⟩)
    exact hne x hx hx0

/-- **Filling in a puncture.** An orientation-preserving embedding of a punctured disc which is
continuous at the origin and fixes it agrees near a smaller circle with a smooth embedding of
the disc inside it, with the same image and fixing the origin. -/
theorem exists_smooth_filling {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : ContDiffOn ℝ ∞ g (ball 0 R \ {0})) (hc : ContinuousAt g 0) (hg0 : g 0 = 0)
    (hinj : InjOn g (ball 0 R)) (hpos : ∀ z ∈ ball (0 : ℂ) R \ {0}, 0 < (fderiv ℝ g z).det) :
    ∃ r η : ℝ, 0 < η ∧ η < r ∧ r + η < R ∧ ∃ q : ℂ → ℂ, ContDiffOn ℝ ∞ q (ball 0 (r + η)) ∧
      InjOn q (ball 0 (r + η)) ∧ (∀ z ∈ ball (0 : ℂ) (r + η), 0 < (fderiv ℝ q z).det) ∧
      q 0 = 0 ∧ (∀ z : ℂ, r - η < ‖z‖ → ‖z‖ < r + η → q z = g z) ∧
      q '' ball 0 r = g '' ball 0 r := by
  set r := R / 2 with hr
  have hr0 : 0 < r := by positivity
  have hopen : IsOpen (ball (0 : ℂ) R \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hdiff : ∀ {w}, w ∈ ball (0 : ℂ) R \ {0} → DifferentiableAt ℝ g w := fun hw =>
    (hg.contDiffAt (hopen.mem_nhds hw)).differentiableAt (by simp)
  have hcont : ∀ z ∈ ball (0 : ℂ) R, ContinuousAt g z := fun z hz => by
    rcases eq_or_ne z 0 with rfl | hne
    · exact hc
    · exact (hdiff ⟨hz, hne⟩).continuousAt
  have hscale : ∀ {z : ℂ}, ‖z‖ ≤ 1 → r • z ∈ ball (0 : ℂ) R := fun {z} hz => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le]
    nlinarith [norm_nonneg z]
  have hne0 : ∀ {z : ℂ}, ‖z‖ = 1 → r • z ∈ ball (0 : ℂ) R \ {0} := fun {z} hz =>
    ⟨hscale hz.le, smul_ne_zero hr0.ne' (norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero))⟩
  have hcball : ContinuousOn (fun z : ℂ => g (r • z)) (closedBall 0 1) := fun z hz =>
    ((hcont _ (hscale (mem_closedBall_zero_iff.1 hz))).comp
      (continuous_const_smul r).continuousAt).continuousWithinAt
  have hiball : InjOn (fun z : ℂ => g (r • z)) (closedBall 0 1) := fun a ha b hb h =>
    smul_right_injective ℂ hr0.ne'
      (hinj (hscale (mem_closedBall_zero_iff.1 ha)) (hscale (mem_closedBall_zero_iff.1 hb)) h)
  have hins := Jordan.inside_image_sphere hcball hiball
  -- the image of the circle is a smooth curve
  let γ : Circle → ℂ := fun ζ => g (r • (ζ : ℂ))
  have hγr : range γ = (fun z : ℂ => g (r • z)) '' sphere 0 1 := by
    rw [← Jordan.range_coe_circle, ← range_comp]
    rfl
  have hγc : Continuous γ := hcball.comp_continuous continuous_subtype_val fun ζ =>
    mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le
  have hγi : Injective γ := fun a b h => Circle.coe_injective
    (hiball (mem_closedBall_zero_iff.2 (Circle.norm_coe a).le)
      (mem_closedBall_zero_iff.2 (Circle.norm_coe b).le) h)
  have hbij : ∀ z ∈ ball (0 : ℂ) R \ {0}, Bijective (fderiv ℝ g z) := fun z hz =>
    ((fderiv ℝ g z).toLinearMap.equivOfDetNeZero (hpos z hz).ne').bijective
  obtain ⟨hVo, hV⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv hopen hg
    (hinj.mono sdiff_subset) hbij
  set W : Set ℂ := ball (0 : ℂ) R \ {0}
  have hleft : ∀ {z}, z ∈ W → invFunOn g W (g z) = z := fun {z} hz =>
    (hinj.mono sdiff_subset).leftInvOn_invFunOn hz
  have hcurve : ∀ p ∈ range γ, PlaneCurve.IsCurveAt (range γ) p := by
    rintro _ ⟨ζ, rfl⟩
    have hζ : r • (ζ : ℂ) ∈ W := hne0 (Circle.norm_coe ζ)
    refine ⟨g '' W, fun w => ‖invFunOn g W w‖ ^ 2 - r ^ 2, hVo, mem_image_of_mem g hζ,
      (hV.norm_sq ℝ).sub contDiffOn_const, ?_, ?_⟩
    · intro h0
      have hd : DifferentiableAt ℝ (invFunOn g W) (g (r • (ζ : ℂ))) :=
        (hV.contDiffAt (hVo.mem_nhds (mem_image_of_mem g hζ))).differentiableAt (by simp)
      have h1 : HasFDerivAt (fun z => ‖invFunOn g W (g z)‖ ^ 2 - r ^ 2)
          ((fderiv ℝ (fun w => ‖invFunOn g W w‖ ^ 2 - r ^ 2) (g (r • (ζ : ℂ)))).comp
            (fderiv ℝ g (r • (ζ : ℂ)))) (r • (ζ : ℂ)) :=
        ((hd.norm_sq ℝ).sub_const (r ^ 2)).hasFDerivAt.comp _ (hdiff hζ).hasFDerivAt
      have h2 : HasFDerivAt (fun z => ‖invFunOn g W (g z)‖ ^ 2 - r ^ 2)
          (2 • innerSL ℝ (r • (ζ : ℂ))) (r • (ζ : ℂ)) :=
        ((hasStrictFDerivAt_norm_sq _).hasFDerivAt.sub_const (r ^ 2)).congr_of_eventuallyEq
          (eventually_of_mem (hopen.mem_nhds hζ) fun z hz => by simp only [hleft hz])
      have h3 := congrArg (fun L : ℂ →L[ℝ] ℝ => L (r • (ζ : ℂ))) (h1.unique h2)
      simp only [ContinuousLinearMap.comp_apply] at h3
      rw [show fderiv ℝ (fun w => ‖invFunOn g W w‖ ^ 2 - r ^ 2) (g (r • (ζ : ℂ))) = 0 from h0] at h3
      simp [real_inner_self_eq_norm_sq, norm_smul, hr0.ne'] at h3
    · ext w
      simp only [mem_inter_iff, mem_ofPred_eq, and_congr_left_iff]
      rintro ⟨z, hz, rfl⟩
      rw [hleft hz]
      constructor
      · rintro ⟨ζ', hζ'⟩
        rw [← hinj (hne0 (Circle.norm_coe ζ')).1 hz.1 hζ', norm_smul, Circle.norm_coe,
          Real.norm_of_nonneg hr0.le, mul_one, sub_self]
      · intro h
        have hn : ‖z‖ = r := (pow_left_inj₀ (norm_nonneg z) hr0.le two_ne_zero).1 (sub_eq_zero.1 h)
        refine ⟨⟨r⁻¹ • z, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
        · rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, hn, inv_mul_cancel₀ hr0.ne']
        · simp [γ, smul_smul, hr0.ne']
  obtain ⟨β₀, O, hβ₀, hO, hball, hβi, hβd, hβs, hβb, -⟩ :=
    PlaneCurve.exists_smoothDisc hγc hγi hcurve
  obtain ⟨β₁, δ₁, hδ₁, hβ₁, hβ₁i, hβ₁d, hs₁, hb₁⟩ :=
    exists_positive_param hβ₀ hO hball hβi hβd
  have hb : β₁ '' ball 0 1 = (fun z : ℂ => g (r • z)) '' ball 0 1 := by
    rw [hb₁, hβb, hγr, hins]
  have hs : β₁ '' sphere 0 1 = (fun z : ℂ => g (r • z)) '' sphere 0 1 := by rw [hs₁, hβs, hγr]
  -- the centre is moved to the preimage of the origin
  obtain ⟨w, hw, hw0⟩ : (0 : ℂ) ∈ β₁ '' ball 0 1 :=
    hb ▸ ⟨0, mem_ball_self one_pos, by simp [hg0]⟩
  rw [mem_ball_zero_iff] at hw
  have hdenC : Continuous fun z : ℂ => 1 + conj w * z :=
    continuous_const.add (continuous_const.mul continuous_id)
  let V : Set ℂ := {z | 1 + conj w * z ≠ 0}
  have hVopen : IsOpen V := isOpen_ne.preimage hdenC
  have hMcont : ContinuousOn (discShift w) V :=
    ((continuous_id.add continuous_const).continuousOn).div hdenC.continuousOn fun z hz => hz
  have hVball : IsOpen (V ∩ discShift w ⁻¹' ball 0 (1 + δ₁)) :=
    hMcont.isOpen_inter_preimage hVopen isOpen_ball
  have hMle : ∀ {z : ℂ}, ‖z‖ ≤ 1 → ‖discShift w z‖ ≤ 1 := fun {z} hz => by
    rcases hz.lt_or_eq with h | h
    · exact ((norm_discShift hw (denom_ne_zero hw hz)).1.2 h).le
    · exact ((norm_discShift hw (denom_ne_zero hw hz)).2.2 h).le
  obtain ⟨δ, hδ, hδsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hVball
    fun z hz => ⟨denom_ne_zero hw (mem_closedBall_zero_iff.1 hz), mem_ball_zero_iff.2
      ((hMle (mem_closedBall_zero_iff.1 hz)).trans_lt (by linarith))⟩
  rw [thickening_closedBall hδ zero_le_one, add_comm] at hδsub
  set D : Set ℂ := ball 0 (1 + δ)
  let β : ℂ → ℂ := β₁ ∘ discShift w
  have hMsm : ∀ z ∈ D, ContDiffAt ℂ ∞ (discShift w) z := fun z hz =>
    (contDiffAt_id.add contDiffAt_const).div (contDiffAt_const.add
      (contDiffAt_const.mul contDiffAt_id)) (hδsub hz).1
  have hβsm : ContDiffOn ℝ ∞ β D := fun z hz =>
    (hβ₁.contDiffAt.comp z ((hMsm z hz).restrict_scalars ℝ)).contDiffWithinAt
  have hMinj : InjOn (discShift w) D := fun a ha b hb h => by
    rw [← discShift_neg hw (hδsub ha).1, h, discShift_neg hw (hδsub hb).1]
  have hβinj : InjOn β D := fun a ha b hb h =>
    hMinj ha hb (hβ₁i (hδsub ha).2 (hδsub hb).2 h)
  have hβdet : ∀ z ∈ D, 0 < (fderiv ℝ β z).det := fun z hz => by
    have hd := (hMsm z hz).differentiableAt (by simp)
    rw [fderiv_comp z (hβ₁.differentiable (by simp) _) (hd.restrictScalars ℝ),
      hd.fderiv_restrictScalars ℝ, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp]
    refine mul_pos (hβ₁d _ (hδsub hz).2) ?_
    have hne : deriv (discShift w) z ≠ 0 := by
      have h : HasDerivAt (discShift w)
          ((1 * (1 + conj w * z) - (z + w) * (conj w * 1)) / (1 + conj w * z) ^ 2) z :=
        ((hasDerivAt_id z).add_const w).div (((hasDerivAt_id z).const_mul _).const_add 1)
          (hδsub hz).1
      rw [h.deriv, div_ne_zero_iff]
      refine ⟨fun h0 => ?_, pow_ne_zero _ (hδsub hz).1⟩
      have := congrArg Complex.re h0
      simp at this
      nlinarith [norm_nonneg w, Complex.normSq_eq_norm_sq w, normSq_apply w]
    have hL : fderiv ℂ (discShift w) z =
        ContinuousLinearMap.toSpanSingleton ℂ (deriv (discShift w) z) :=
      hd.hasDerivAt.hasFDerivAt.fderiv
    show 0 < ((fderiv ℂ (discShift w) z).restrictScalars ℝ).det
    rw [hL, det_clm_complex]
    have hp := normSq_pos.2 hne
    rw [normSq_apply] at hp
    simp
    linarith
  have himage : ∀ A : Set ℂ, (∀ z, ‖z‖ ≤ 1 → (discShift w z ∈ A ↔ z ∈ A)) →
      A ⊆ closedBall 0 1 → β '' A = β₁ '' A := fun A hA hsub => by
    rw [image_comp]
    congr 1
    refine Subset.antisymm (image_subset_iff.2 fun z hz =>
      (hA z (mem_closedBall_zero_iff.1 (hsub hz))).2 hz) fun z hz => ?_
    have hz1 := mem_closedBall_zero_iff.1 (hsub hz)
    have hw' : ‖-w‖ < 1 := by rwa [norm_neg]
    have hd' := denom_ne_zero hw' hz1
    have hle : ‖discShift (-w) z‖ ≤ 1 := by
      rcases hz1.lt_or_eq with h | h
      · exact ((norm_discShift hw' hd').1.2 h).le
      · exact ((norm_discShift hw' hd').2.2 h).le
    have he : discShift w (discShift (-w) z) = z := by
      simpa using discShift_neg hw' hd'
    exact ⟨_, (hA _ hle).1 (by rwa [he]), he⟩
  have hβball : β '' ball 0 1 = (fun z : ℂ => g (r • z)) '' ball 0 1 := by
    rw [himage _ (fun z hz => by
      simp only [mem_ball_zero_iff]
      exact (norm_discShift hw (denom_ne_zero hw hz)).1) ball_subset_closedBall, hb]
  have hβsph : β '' sphere 0 1 = (fun z : ℂ => g (r • z)) '' sphere 0 1 := by
    rw [himage _ (fun z hz => by
      simp only [mem_sphere_zero_iff_norm]
      exact (norm_discShift hw (denom_ne_zero hw hz)).2) sphere_subset_closedBall, hs]
  have hβ0 : β 0 = 0 := by simp [β, discShift, hw0]
  -- the map of the circle read in the disc
  have h1D : closedBall (0 : ℂ) 1 ⊆ D := closedBall_subset_ball (by linarith)
  obtain ⟨hBo, hB⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_ball hβsm hβinj
    fun z hz => ((fderiv ℝ β z).toLinearMap.equivOfDetNeZero (hβdet z hz).ne').bijective
  set B : ℂ → ℂ := invFunOn β D
  have hBl : ∀ {z}, z ∈ D → B (β z) = z := fun {z} hz => hβinj.leftInvOn_invFunOn hz
  let h : ℂ → ℂ := fun z => B (g (r • z))
  let U₀ : Set ℂ := (fun z : ℂ => r • z) ⁻¹' W
  have hU₀ : IsOpen U₀ := hopen.preimage (continuous_const_smul r)
  have hgr : ∀ z ∈ U₀, ContDiffAt ℝ ∞ (fun z : ℂ => g (r • z)) z := fun z hz =>
    (hg.contDiffAt (hopen.mem_nhds hz)).comp z (contDiff_const_smul r).contDiffAt
  let U : Set ℂ := U₀ ∩ (fun z : ℂ => g (r • z)) ⁻¹' (β '' D)
  have hU : IsOpen U := ContinuousOn.isOpen_inter_preimage
    (fun z hz => (hgr z hz).continuousAt.continuousWithinAt) hU₀ hBo
  have hsU : sphere (0 : ℂ) 1 ⊆ U := fun z hz => by
    obtain ⟨y, hy, hyz⟩ := hβsph.symm ▸ mem_image_of_mem (fun z : ℂ => g (r • z)) hz
    exact ⟨hne0 (mem_sphere_zero_iff_norm.1 hz),
      y, h1D (sphere_subset_closedBall hy), hyz⟩
  have hsm : ContDiffOn ℝ ∞ h U := fun z hz => by
    have hBz : ContDiffAt ℝ ∞ B (g (r • z)) := hB.contDiffAt (hBo.mem_nhds hz.2)
    exact (hBz.comp z (hgr z hz.1)).contDiffWithinAt
  have hmaps : MapsTo h (sphere (0 : ℂ) 1) (sphere 0 1) := fun z hz => by
    obtain ⟨y, hy, hyz⟩ := hβsph.symm ▸ mem_image_of_mem (fun z : ℂ => g (r • z)) hz
    show B (g (r • z)) ∈ sphere (0 : ℂ) 1
    rwa [show g (r • z) = β y from hyz.symm, hBl (h1D (sphere_subset_closedBall hy))]
  have hhinj : InjOn h (sphere (0 : ℂ) 1) := fun a ha b hb hab => by
    have e : ∀ {z}, z ∈ sphere (0 : ℂ) 1 → β (h z) = g (r • z) := fun {z} hz =>
      invFunOn_eq (hsU hz).2
    exact hiball (sphere_subset_closedBall ha) (sphere_subset_closedBall hb)
      (show g (r • a) = g (r • b) by rw [← e ha, ← e hb, hab])
  have hdet : ∀ z : ℂ, ‖z‖ = 1 → 0 < (fderiv ℝ h z).det := fun z hz => by
    have hzU := hsU (mem_sphere_zero_iff_norm.2 hz)
    have hdh : DifferentiableAt ℝ h z :=
      (hsm.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
    have hmem : h z ∈ D := invFunOn_mem hzU.2
    have e : fderiv ℝ (fun z : ℂ => g (r • z)) z = (fderiv ℝ β (h z)).comp (fderiv ℝ h z) := by
      rw [← fderiv_comp z
        ((hβsm.contDiffAt (isOpen_ball.mem_nhds hmem)).differentiableAt (by simp)) hdh]
      refine Filter.EventuallyEq.fderiv_eq (eventually_of_mem (hU.mem_nhds hzU) fun y hy => ?_)
      exact (invFunOn_eq hy.2).symm
    have e2 : fderiv ℝ (fun z : ℂ => g (r • z)) z =
        (fderiv ℝ g (r • z)).comp (r • ContinuousLinearMap.id ℝ ℂ) :=
      ((hdiff hzU.1).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul r)).fderiv
    have h3 := congrArg ContinuousLinearMap.det (e.symm.trans e2)
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      ContinuousLinearMap.coe_smul, LinearMap.det_smul, ContinuousLinearMap.coe_id,
      LinearMap.det_id, mul_one] at h3
    refine pos_of_mul_pos_right (lt_of_lt_of_eq ?_ h3.symm) (hβdet _ hmem).le
    exact mul_pos (hpos _ hzU.1) (by positivity)
  have hin : ∀ z : ℂ, ‖z‖ = 1 → ∀ᶠ t : ℝ in 𝓝[<] 1, ‖h (t • z)‖ ≤ 1 := fun z hz => by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with t ht
    have htz : t • z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_smul, hz, mul_one, Real.norm_of_nonneg ht.1.le]
      exact ht.2
    obtain ⟨y, hy, hyz⟩ := hβball.symm ▸ mem_image_of_mem (fun z : ℂ => g (r • z)) htz
    show ‖B (g (r • t • z))‖ ≤ 1
    rw [show g (r • t • z) = β y from hyz.symm, hBl (h1D (ball_subset_closedBall hy))]
    exact (mem_ball_zero_iff.1 hy).le
  obtain ⟨G, η₀, hη₀, hG, hG0, hGd, hGball⟩ :=
    exists_diffeomorph_eqOn_circle hU hsU hsm hmaps hhinj hdet hin
  have hGclosed : G '' closedBall 0 1 = closedBall 0 1 := by
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact (G.toHomeomorph.image_closure _).trans (congrArg closure hGball)
  obtain ⟨η₁, hη₁, hGsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    (isOpen_ball.preimage G.continuous)
    (fun z hz => h1D (hGclosed ▸ mem_image_of_mem G hz) : closedBall (0 : ℂ) 1 ⊆ G ⁻¹' D)
  rw [thickening_closedBall hη₁ zero_le_one, add_comm] at hGsub
  obtain ⟨η₂, hη₂, hann⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hU hsU
  have hm : ∀ z : ℂ, z ≠ 0 → |‖z‖ - 1| < η₂ → z ∈ U := fun z hz h => hann <| by
    refine mem_thickening_iff.2 ⟨(‖z‖⁻¹ : ℝ) • z, by simp [norm_smul, hz], ?_⟩
    rw [dist_eq_norm, show z - (‖z‖⁻¹ : ℝ) • z = (1 - ‖z‖⁻¹) • z by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs, ← abs_norm z, ← abs_mul, sub_mul, one_mul, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
    exact h
  set m := min (min η₀ η₁) (min η₂ (1 / 2))
  have hm0 : 0 < m := lt_min (lt_min hη₀ hη₁) (lt_min hη₂ (by norm_num))
  have hmη : m ≤ η₀ ∧ m ≤ η₁ ∧ m ≤ η₂ ∧ m ≤ 1 / 2 :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨r, r * m, mul_pos hr0 hm0, by nlinarith [hmη.2.2.2], by nlinarith [hmη.2.2.2],
    fun z => β (G (r⁻¹ • z)), ?_⟩
  have hdiv : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) (r + r * m) → G (r⁻¹ • z) ∈ D := fun {z} hz => by
    refine hGsub (mem_ball_zero_iff.2 ?_)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_lt_iff₀ hr0]
    have := mem_ball_zero_iff.1 hz
    nlinarith [hmη.2.1]
  have hGs : ContDiff ℝ ∞ fun z : ℂ => G (r⁻¹ • z) := G.contDiff.comp (contDiff_const_smul _)
  refine ⟨fun z hz => ((hβsm.contDiffAt (isOpen_ball.mem_nhds (hdiv hz))).comp z
      hGs.contDiffAt).contDiffWithinAt, fun a ha b hb hab => ?_, fun z hz => ?_, ?_,
    fun z hz1 hz2 => ?_, ?_⟩
  · exact smul_right_injective ℂ (inv_ne_zero hr0.ne')
      (G.injective (hβinj (hdiv ha) (hdiv hb) hab))
  · rw [show (fun z => β (G (r⁻¹ • z))) = β ∘ fun z => G (r⁻¹ • z) from rfl, fderiv_comp z
      ((hβsm.contDiffAt (isOpen_ball.mem_nhds (hdiv hz))).differentiableAt (by simp))
      (hGs.differentiable (by simp) z),
      show fderiv ℝ (fun z : ℂ => G (r⁻¹ • z)) z =
          (fderiv ℝ G (r⁻¹ • z)).comp (r⁻¹ • ContinuousLinearMap.id ℝ ℂ) from
        ((G.contDiff.differentiable (by simp) _).hasFDerivAt.comp z
          ((hasFDerivAt_id z).const_smul r⁻¹)).fderiv]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      ContinuousLinearMap.coe_smul, LinearMap.det_smul, ContinuousLinearMap.coe_id,
      LinearMap.det_id, mul_one]
    exact mul_pos (hβdet _ (hdiv hz)) (mul_pos (hGd _) (by positivity))
  · simp [hG0, hβ0]
  · have hn : ‖r⁻¹ • z‖ = ‖z‖ / r := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_eq_div]
    have habs : |‖r⁻¹ • z‖ - 1| < m := by
      rw [hn, div_sub_one hr0.ne', abs_div, abs_of_pos hr0, div_lt_iff₀ hr0]
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    have hz0 : r⁻¹ • z ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at habs
      norm_num at habs
      linarith [hmη.2.2.2]
    show β (G (r⁻¹ • z)) = g z
    rw [hG _ (habs.trans_le hmη.1)]
    have := invFunOn_eq (hm _ hz0 (habs.trans_le hmη.2.2.1)).2
    simpa [h, smul_smul, hr0.ne'] using this
  · have e : (fun z : ℂ => r⁻¹ • z) '' ball 0 r = ball 0 1 := by
      rw [image_smul, _root_.smul_ball (inv_ne_zero hr0.ne'), smul_zero, norm_inv,
        Real.norm_of_nonneg hr0.le, inv_mul_cancel₀ hr0.ne']
    have e' : (fun z : ℂ => r • z) '' ball 0 1 = ball 0 r := by
      rw [image_smul, _root_.smul_ball hr0.ne', smul_zero, Real.norm_of_nonneg hr0.le, mul_one]
    show (fun z => β (G (r⁻¹ • z))) '' ball 0 r = _
    rw [← image_image β, ← image_image G, e, hGball, hβball, ← e', ← image_comp]
    rfl

end Canon
