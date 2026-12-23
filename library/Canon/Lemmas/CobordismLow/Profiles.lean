import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Order.IntermediateValue

/-!
# Profiles, cut-offs and diffeomorphisms of the plane

A profile is a smooth function of the height that is constant far below and far above. Framed
2-bordisms are glued, sheared and slid along profiles, and moved by diffeomorphisms of the plane of
heights and times that fix the outside of a compact set.

## Main results

* `CobordismLow.exists_profile`: profiles through prescribed constants with a plateau in between.
* `CobordismLow.exists_bump`: cut-offs.
* `CobordismLow.exists_homeomorph_shear`, `CobordismLow.exists_timeSlide`,
  `CobordismLow.exists_heightSlide`: shears and slides of the plane.
-/

open Set Filter Real Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

open SmoothReparam (step step_of_le step_of_ge step_nonneg step_le_one contDiff_step monotone_step)

/-- A smooth monotone step: `c` up to `a`, `d` from `b` on, and between the two in the middle. -/
theorem exists_step {a b c d : ℝ} (hab : a < b) (hcd : c ≤ d) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ Monotone f ∧ (∀ s, s ≤ a → f s = c) ∧
      (∀ s, b ≤ s → f s = d) ∧ ∀ s, c ≤ f s ∧ f s ≤ d := by
  refine ⟨fun s ↦ c + (d - c) * step a b s,
    contDiff_const.add (contDiff_const.mul (contDiff_step a b)), fun x y h ↦ ?_, fun s hs ↦ ?_,
    fun s hs ↦ ?_, fun s ↦ ⟨?_, ?_⟩⟩
  · dsimp only
    gcongr
    exact monotone_step hab h
  · simp [step_of_le hab hs]
  · simp [step_of_ge hab hs]
  · nlinarith [step_nonneg a b s]
  · nlinarith [step_le_one a b s]

/-- A profile: smooth, `L` far below, `L'` far above, `D` between `a` and `b`, nowhere below the
constant at the end of the same side, nor below the smaller constant, nor above `D`. -/
theorem exists_profile {L L' a b D : ℝ} (hab : a ≤ b) (hL : L ≤ D) (hL' : L' ≤ D) :
    ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧ (∀ s, s ≤ a - 1 → c s = L) ∧ (∀ s, b + 1 ≤ s → c s = L') ∧
      (∀ s ∈ Icc a b, c s = D) ∧ (∀ s, s ≤ a → L ≤ c s) ∧ (∀ s, b ≤ s → L' ≤ c s) ∧
      ∀ s, min L L' ≤ c s ∧ c s ≤ D := by
  obtain ⟨f, hf, -, hfl, hfr, hfb⟩ := exists_step (show a - 1 < a by linarith) hL
  obtain ⟨g, hg, -, hgl, hgr, hgb⟩ :=
    exists_step (show b < b + 1 by linarith) (neg_le_neg hL')
  refine ⟨fun s ↦ f s + (-g s - D), hf.add (hg.neg.sub contDiff_const), fun s hs ↦ ?_,
    fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_, fun s ↦ ⟨?_, ?_⟩⟩
  · linarith [hfl s hs, hgl s (by linarith)]
  · linarith [hgr s hs, hfr s (by linarith)]
  · linarith [hfr s hs.1, hgl s hs.2]
  · linarith [(hfb s).1, hgl s (hs.trans hab)]
  · linarith [(hgb s).2, hfr s (hab.trans hs)]
  · rcases le_total s a with hs | hs
    · linarith [min_le_left L L', (hfb s).1, hgl s (hs.trans hab)]
    · linarith [min_le_right L L', (hgb s).2, hfr s hs]
  · linarith [(hfb s).2, (hgb s).1]

/-- A continuous function that is constant far below and far above is bounded. -/
theorem exists_abs_le_of_eq_const {c : ℝ → ℝ} (hc : Continuous c) {K L L' : ℝ}
    (hl : ∀ s, s ≤ -K → c s = L) (hr : ∀ s, K ≤ s → c s = L') : ∃ D, ∀ s, |c s| ≤ D := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := -|K|) (b := |K|)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C (max |L| |L'|), fun s ↦ ?_⟩
  rcases le_or_gt s (-|K|) with h | h
  · rw [hl s (h.trans (neg_le_neg (le_abs_self K)))]
    exact (le_max_left _ _).trans (le_max_right _ _)
  rcases le_or_gt |K| s with h' | h'
  · rw [hr s ((le_abs_self K).trans h')]
    exact (le_max_right _ _).trans (le_max_right _ _)
  · exact (hC s ⟨h.le, h'.le⟩).trans (le_max_left _ _)

/-- The slope of a profile vanishes far below and far above and is bounded. -/
theorem exists_abs_deriv_le_of_eq_const {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) {K L L' : ℝ}
    (hl : ∀ s, s ≤ -K → c s = L) (hr : ∀ s, K ≤ s → c s = L') :
    (∀ s, s < -K → deriv c s = 0) ∧ (∀ s, K < s → deriv c s = 0) ∧
      ∃ C, ∀ s, |deriv c s| ≤ C := by
  have hl' : ∀ s, s < -K → deriv c s = 0 := fun s hs ↦ by
    rw [EventuallyEq.deriv_eq (f := fun _ ↦ L) ((eventually_lt_nhds hs).mono fun x hx ↦
      hl x hx.le), deriv_const]
  have hr' : ∀ s, K < s → deriv c s = 0 := fun s hs ↦ by
    rw [EventuallyEq.deriv_eq (f := fun _ ↦ L') ((eventually_gt_nhds hs).mono fun x hx ↦
      hr x hx.le), deriv_const]
  exact ⟨hl', hr', exists_abs_le_of_eq_const (K := K + 1) (hc.continuous_deriv (by simp))
    (fun s hs ↦ hl' s (by linarith)) fun s hs ↦ hr' s (by linarith)⟩

/-- A bump on the line: `1` on `[a, b]`, `0` outside `(a', b')`, with values in `[0, 1]`. -/
theorem exists_bump {a' a b b' : ℝ} (ha : a' < a) (hb : b < b') :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ s ∈ Icc a b, f s = 1) ∧ (∀ s, s ≤ a' → f s = 0) ∧
      (∀ s, b' ≤ s → f s = 0) ∧ ∀ s, 0 ≤ f s ∧ f s ≤ 1 := by
  refine ⟨fun s ↦ step a' a s * (1 - step b b' s),
    (contDiff_step a' a).mul (contDiff_const.sub (contDiff_step b b')), fun s hs ↦ ?_,
    fun s hs ↦ ?_, fun s hs ↦ ?_, fun s ↦ ⟨?_, ?_⟩⟩
  · simp [step_of_ge ha hs.1, step_of_le hb hs.2]
  · simp [step_of_le ha hs]
  · simp [step_of_ge hb hs]
  · exact mul_nonneg (step_nonneg _ _ _) (sub_nonneg.2 (step_le_one _ _ _))
  · exact mul_le_one₀ (step_le_one _ _ _) (sub_nonneg.2 (step_le_one _ _ _))
      (sub_le_self _ (step_nonneg _ _ _))

/-- A bounded smooth shear of the plane whose slope stays above `-1` is a diffeomorphism, and the
slope of its inverse is positive. -/
theorem exists_homeomorph_shear {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {C : ℝ}
    (hb : ∀ p, |g p| ≤ C) (hd : ∀ p, -1 < fderiv ℝ g p (0, 1)) :
    ∃ θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ θ.symm ∧
      (∀ p, 0 < (fderiv ℝ θ.symm p (0, 1)).2) ∧ ∀ p, θ p = (p.1, p.2 + g p) := by
  set h : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2 + g p)
  have hh : ContDiff ℝ ∞ h := contDiff_fst.prodMk (contDiff_snd.add hg)
  have hsl : ∀ s t, HasDerivAt (fun t ↦ t + g (s, t)) (1 + fderiv ℝ g (s, t) (0, 1)) t :=
    fun s t ↦ (hasDerivAt_id t).add
      ((hg.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t s).prodMk (hasDerivAt_id t)))
  have hmono : ∀ s, StrictMono fun t ↦ t + g (s, t) := fun s ↦
    strictMono_of_deriv_pos fun t ↦ by rw [(hsl s t).deriv]; linarith [hd (s, t)]
  have hsurj : ∀ s, Function.Surjective fun t ↦ t + g (s, t) := fun s ↦
    Continuous.surjective (continuous_iff_continuousAt.2 fun t ↦ (hsl s t).continuousAt)
      (tendsto_atTop_mono (fun t ↦ show t - C ≤ t + g (s, t) by
        linarith [(abs_le.1 (hb (s, t))).1]) (tendsto_atTop_add_const_right _ (-C) tendsto_id))
      (tendsto_atBot_mono (fun t ↦ show t + g (s, t) ≤ t + C by
        linarith [(abs_le.1 (hb (s, t))).2]) (tendsto_atBot_add_const_right _ C tendsto_id))
  have hbij : Function.Bijective h := by
    refine ⟨fun p q hpq ↦ ?_, fun p ↦ ?_⟩
    · obtain ⟨s, t⟩ := p
      obtain ⟨s', t'⟩ := q
      simp only [h, Prod.mk.injEq] at hpq
      obtain ⟨rfl, h2⟩ := hpq
      exact Prod.ext rfl ((hmono s).injective h2)
    · obtain ⟨t, ht⟩ := hsurj p.1 p.2
      exact ⟨(p.1, t), Prod.ext rfl ht⟩
  have hD : ∀ p, ∃ e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), HasFDerivAt h (e : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) p := by
    intro p
    have hG := (hg.differentiable (by simp) p).hasFDerivAt
    set G := fderiv ℝ g p
    set A : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ + G)
    have hker : LinearMap.ker (A : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) = ⊥ := by
      refine LinearMap.ker_eq_bot'.2 fun v hv ↦ ?_
      obtain ⟨a, b⟩ := v
      have h1 : a = 0 := congrArg Prod.fst hv
      have h2 : b + G (a, b) = 0 := congrArg Prod.snd hv
      subst h1
      have hG' : G (0, b) = b * G (0, 1) := by
        rw [← smul_eq_mul, ← map_smul]; simp
      have hb0 : b * (1 + G (0, 1)) = 0 := by rw [hG'] at h2; linear_combination h2
      rcases mul_eq_zero.1 hb0 with hb0 | hb0
      · simp [hb0]
      · linarith [hd p]
    exact ⟨(LinearEquiv.ofBijective (A : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) ⟨LinearMap.ker_eq_bot.1 hker,
      LinearMap.surjective_of_injective (LinearMap.ker_eq_bot.1 hker)⟩).toContinuousLinearEquiv,
      (hasFDerivAt_fst (p := p)).prodMk ((hasFDerivAt_snd (p := p)).add hG)⟩
  choose e he using hD
  have hopen : IsOpenMap h := isOpenMap_iff_nhds_le.2 fun p ↦
    ((hh.contDiffAt.hasStrictFDerivAt' (he p) (by simp)).map_nhds_eq_of_equiv).ge
  let θ := (Equiv.ofBijective h hbij).toHomeomorphOfContinuousOpen hh.continuous hopen
  have hθ' := θ.contDiff_symm he hh
  refine ⟨θ, hh, hθ', fun p ↦ ?_, fun _ ↦ rfl⟩
  have hcomp := (hh.differentiable (by simp) (θ.symm p)).hasFDerivAt.comp p
    (hθ'.differentiable (by simp) p).hasFDerivAt
  have hid : HasFDerivAt (h ∘ θ.symm) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
    (hasFDerivAt_id p).congr_of_eventuallyEq (Eventually.of_forall θ.apply_symm_apply)
  have hv := DFunLike.congr_fun (hcomp.unique hid) (0, 1)
  have hD := ((hasFDerivAt_fst (𝕜 := ℝ) (p := θ.symm p)).prodMk
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := θ.symm p)).add
      (hg.differentiable (by simp) (θ.symm p)).hasFDerivAt)).fderiv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id_eq] at hv
  rw [show fderiv ℝ h (θ.symm p) = _ from hD] at hv
  generalize fderiv ℝ θ.symm p (0, 1) = v at hv ⊢
  obtain ⟨v₁, v₂⟩ := v
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', Prod.mk.injEq,
    add_apply, ContinuousLinearMap.coe_snd'] at hv
  obtain ⟨rfl, hv⟩ := hv
  have hG : fderiv ℝ g (θ.symm p) (0, v₂) = v₂ * fderiv ℝ g (θ.symm p) (0, 1) := by
    rw [← smul_eq_mul, ← map_smul]; simp
  simp only at hv ⊢
  rw [hG] at hv
  nlinarith [hd (θ.symm p)]

/-- A slide in time: a diffeomorphism of the plane that keeps the height, moves the points at
times between `a + w` and `R` later by `δ ≥ 0`, moves every point later by at most `δ`, and fixes
those before `a`, those after some `R'`, and the heights at which `δ` vanishes. -/
theorem exists_timeSlide {δ a : ℝ → ℝ} (hδ : ContDiff ℝ ∞ δ) (ha : ContDiff ℝ ∞ a) {D w R : ℝ}
    (hδ0 : ∀ s, 0 ≤ δ s) (hδD : ∀ s, δ s ≤ D) (hw : 0 < w) (haR : ∀ s, a s + w ≤ R) :
    ∃ (θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (R' : ℝ), ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ θ.symm ∧
      (∀ p, (θ p).1 = p.1) ∧ (∀ p, δ p.1 = 0 → θ p = p) ∧ (∀ p, p.2 ≤ a p.1 → θ p = p) ∧
      (∀ p, a p.1 + w ≤ p.2 → p.2 ≤ R → θ p = (p.1, p.2 + δ p.1)) ∧
      (∀ p, R' ≤ p.2 → θ p = p) ∧ (∀ p, 0 < (fderiv ℝ θ.symm p (0, 1)).2) ∧
      ∀ p, p.2 ≤ (θ p).2 ∧ (θ p).2 ≤ p.2 + δ p.1 := by
  have hD : 0 ≤ D := (hδ0 0).trans (hδD 0)
  set W : ℝ := D * 2 + 1
  have hW : 0 < W := by positivity
  set g : ℝ × ℝ → ℝ := fun p ↦
    δ p.1 * (smoothTransition ((p.2 - a p.1) / w) - smoothTransition ((p.2 - R) / W))
  have hg : ContDiff ℝ ∞ g := (hδ.comp contDiff_fst).mul
    ((smoothTransition.contDiff.comp
      ((contDiff_snd.sub (ha.comp contDiff_fst)).div_const _)).sub
      (smoothTransition.contDiff.comp ((contDiff_snd.sub contDiff_const).div_const _)))
  have hb : ∀ p, |g p| ≤ D := by
    intro p
    change |δ p.1 * _| ≤ D
    rw [abs_mul, abs_of_nonneg (hδ0 _)]
    exact (mul_le_of_le_one_right (hδ0 _) (abs_le.2 ⟨by
      linarith [smoothTransition.nonneg ((p.2 - a p.1) / w),
        smoothTransition.le_one ((p.2 - R) / W)], by
      linarith [smoothTransition.le_one ((p.2 - a p.1) / w),
        smoothTransition.nonneg ((p.2 - R) / W)]⟩)).trans (hδD _)
  have hd : ∀ p, -1 < fderiv ℝ g p (0, 1) := by
    rintro ⟨s, t⟩
    have h1 : HasDerivAt (fun t ↦ g (s, t)) (fderiv ℝ g (s, t) (0, 1)) t :=
      (hg.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
    have hT : ∀ x, HasDerivAt smoothTransition (deriv smoothTransition x) x := fun x ↦
      ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt
    have hT0 : ∀ x, 0 ≤ deriv smoothTransition x := fun x ↦ smoothTransition.monotone.deriv_nonneg
    have h2 : HasDerivAt (fun t ↦ g (s, t))
        (δ s * (deriv smoothTransition ((t - a s) / w) * (1 / w) -
          deriv smoothTransition ((t - R) / W) * (1 / W))) t :=
      (((hT _).comp t (h := fun x ↦ (x - a s) / w)
          (((hasDerivAt_id t).sub_const (a s)).div_const w)).sub
        ((hT _).comp t (h := fun x ↦ (x - R) / W)
          (((hasDerivAt_id t).sub_const R).div_const W))).const_mul (δ s)
    rw [h1.unique h2]
    have hA : 0 ≤ δ s * (deriv smoothTransition ((t - a s) / w) * (1 / w)) := by
      have := hδ0 s; have := hT0 ((t - a s) / w); positivity
    have hB : δ s * (deriv smoothTransition ((t - R) / W) * (1 / W)) < 1 := by
      calc δ s * (deriv smoothTransition ((t - R) / W) * (1 / W))
          ≤ D * (2 * (1 / W)) := mul_le_mul (hδD _)
            (mul_le_mul_of_nonneg_right (deriv_smoothTransition_le_two _) (by positivity))
            (mul_nonneg (hT0 _) (by positivity)) hD
        _ < 1 := by rw [← mul_assoc, mul_one_div, div_lt_one hW]; linarith
    linarith [mul_sub (δ s) (deriv smoothTransition ((t - a s) / w) * (1 / w))
      (deriv smoothTransition ((t - R) / W) * (1 / W))]
  obtain ⟨θ, hθ, hθ', hslope, hθp⟩ := exists_homeomorph_shear hg hb hd
  have hle : ∀ p : ℝ × ℝ, 0 ≤ g p ∧ g p ≤ δ p.1 := by
    refine fun p ↦ ⟨mul_nonneg (hδ0 _) (sub_nonneg.2 ?_), mul_le_of_le_one_right (hδ0 _) (by
      linarith [smoothTransition.le_one ((p.2 - a p.1) / w),
        smoothTransition.nonneg ((p.2 - R) / W)])⟩
    rcases le_or_gt p.2 R with h | h
    · rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hW.le)]
      exact smoothTransition.nonneg _
    · rw [smoothTransition.one_of_one_le
        (show 1 ≤ (p.2 - a p.1) / w from (one_le_div hw).2 (by linarith [haR p.1]))]
      exact smoothTransition.le_one _
  refine ⟨θ, R + W, hθ, hθ', fun p ↦ by rw [hθp], fun p hp ↦ ?_, fun p hp ↦ ?_,
    fun p hp hp' ↦ ?_, fun p hp ↦ ?_, hslope, fun p ↦ by
      rw [hθp]; exact ⟨le_add_of_nonneg_right (hle p).1, by
        simpa using (hle p).2⟩⟩ <;> rw [hθp] <;> simp only [g]
  · simp [hp]
  · rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le),
      smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith [haR p.1]) hW.le)]
    simp
  · rw [smoothTransition.one_of_one_le ((one_le_div hw).2 (by linarith)),
      smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hW.le)]
    simp
  · rw [smoothTransition.one_of_one_le ((one_le_div hw).2 (by linarith [haR p.1])),
      smoothTransition.one_of_one_le ((one_le_div hW).2 (by linarith))]
    simp

/-- A slide in height: a diffeomorphism of the plane that keeps the time, moves the points at
heights between `a + w` and `R` up by `δ ≥ 0`, moves every point up by at most `δ`, and fixes
those below `a`, those above some `R'`, and the times at which `δ` vanishes. -/
theorem exists_heightSlide {δ a : ℝ → ℝ} (hδ : ContDiff ℝ ∞ δ) (ha : ContDiff ℝ ∞ a) {D w R : ℝ}
    (hδ0 : ∀ t, 0 ≤ δ t) (hδD : ∀ t, δ t ≤ D) (hw : 0 < w) (haR : ∀ t, a t + w ≤ R) :
    ∃ (θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (R' : ℝ), ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ θ.symm ∧
      (∀ p, (θ p).2 = p.2) ∧ (∀ p, δ p.2 = 0 → θ p = p) ∧ (∀ p, p.1 ≤ a p.2 → θ p = p) ∧
      (∀ p, a p.2 + w ≤ p.1 → p.1 ≤ R → θ p = (p.1 + δ p.2, p.2)) ∧
      (∀ p, R' ≤ p.1 → θ p = p) ∧ (∀ p, 0 < (fderiv ℝ θ.symm p (1, 0)).1) ∧
      ∀ p, p.1 ≤ (θ p).1 ∧ (θ p).1 ≤ p.1 + δ p.2 := by
  obtain ⟨θ, R', hθ, hθ', h1, h2, h3, h4, h5, h6, h7⟩ := exists_timeSlide hδ ha hδ0 hδD hw haR
  have hswap : ContDiff ℝ ∞ (Prod.swap : ℝ × ℝ → ℝ × ℝ) := contDiff_snd.prodMk contDiff_fst
  refine ⟨(Homeomorph.prodComm ℝ ℝ).trans (θ.trans (Homeomorph.prodComm ℝ ℝ)), R',
    hswap.comp (hθ.comp hswap), hswap.comp (hθ'.comp hswap), fun p ↦ h1 p.swap,
    fun p hp ↦ (congrArg Prod.swap (h2 p.swap hp)).trans p.swap_swap,
    fun p hp ↦ (congrArg Prod.swap (h3 p.swap hp)).trans p.swap_swap,
    fun p hp hp' ↦ congrArg Prod.swap (h4 p.swap hp hp'),
    fun p hp ↦ (congrArg Prod.swap (h5 p.swap hp)).trans p.swap_swap, fun p ↦ ?_,
    fun p ↦ h7 p.swap⟩
  let e : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  have hd : HasFDerivAt (e ∘ θ.symm ∘ e)
      ((e : (ℝ × ℝ) →L[ℝ] ℝ × ℝ).comp
        ((fderiv ℝ θ.symm (e p)).comp (e : (ℝ × ℝ) →L[ℝ] ℝ × ℝ))) p :=
    e.hasFDerivAt.comp p
      (((hθ'.differentiable (by simp) (e p)).hasFDerivAt).comp p e.hasFDerivAt)
  have key := h6 p.swap
  rw [show fderiv ℝ
      ((Homeomorph.prodComm ℝ ℝ).trans (θ.trans (Homeomorph.prodComm ℝ ℝ))).symm p = _
    from hd.fderiv]
  exact key

/-- If the inverse of a diffeomorphism of the plane that keeps the time increases along the lines
of constant time, then so does the diffeomorphism. -/
theorem slope_pos_of_symm {θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hθ : ContDiff ℝ ∞ θ)
    (hθ' : ContDiff ℝ ∞ θ.symm) (h2 : ∀ p, (θ p).2 = p.2)
    (h : ∀ p, 0 < (fderiv ℝ θ.symm p (1, 0)).1) (p : ℝ × ℝ) : 0 < (fderiv ℝ θ p (1, 0)).1 := by
  have hA := (hθ.differentiable (by simp) p).hasFDerivAt
  have hc := (hθ'.differentiable (by simp) (θ p)).hasFDerivAt.comp p hA
  have hid : HasFDerivAt (θ.symm ∘ θ) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
    (hasFDerivAt_id p).congr_of_eventuallyEq (Eventually.of_forall θ.symm_apply_apply)
  have hv := DFunLike.congr_fun (hc.unique hid) (1, 0)
  have hs : HasFDerivAt (fun q ↦ (θ q).2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hasFDerivAt_snd (p := p)).congr_of_eventuallyEq (Eventually.of_forall h2)
  have hu : (fderiv ℝ θ p (1, 0)).2 = 0 := DFunLike.congr_fun (hA.snd.unique hs) (1, 0)
  generalize hw : fderiv ℝ θ p (1, 0) = w at hu
  obtain ⟨u, z⟩ := w
  simp only at hu
  subst hu
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id_eq, hw] at hv
  rw [show ((u, 0) : ℝ × ℝ) = u • (1, 0) by simp, map_smul] at hv
  have hv1 : u * (fderiv ℝ θ.symm (θ p) (1, 0)).1 = 1 := congrArg Prod.fst hv
  rcases lt_or_ge 0 u with h0 | h0
  · exact h0
  · nlinarith [h (θ p)]

end CobordismLow
