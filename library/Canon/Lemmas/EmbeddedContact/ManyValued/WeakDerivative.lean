/-
Continuous functions on a disc with square integrable weak derivatives.
-/
import Canon.Lemmas.Analysis.DiracSystem.SquareMean
import Canon.Lemmas.Analysis.NahmPole.SmoothApproximation
import Canon.Lemmas.MeasurableRiemannMapping.Principal
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Green

/-!
# Weak derivatives of continuous functions on a disc

Products of continuous functions with square integrable weak derivatives are such functions, by the
rule of Leibniz.

## Main definitions

* `EmbeddedContact.IsWeakDeriv`: weak derivatives along a vector.

## Main results

* `EmbeddedContact.IsWeakDeriv.mul`, `EmbeddedContact.IsWeakDeriv.pow`: the rule of Leibniz.
-/

open Complex MeasureTheory Metric Set Filter Topology
open StableMappingClass.Moduli
open scoped ContDiff ComplexConjugate RealInnerProductSpace

noncomputable section

namespace EmbeddedContact

variable {ρ : ℝ} {v : ℂ} {u w p q : ℂ → ℂ}

/-- The function `u` is continuous on the closed disc with the radius `ρ` and has the square
integrable weak derivative `p` along `v` in the open one. -/
structure IsWeakDeriv (ρ : ℝ) (v : ℂ) (u p : ℂ → ℂ) : Prop where
  continuousOn : ContinuousOn u (closedBall 0 ρ)
  memLp : MemLp p 2 (volume.restrict (ball 0 ρ))
  integral_eq (φ : ℂ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ ball 0 ρ) : ∫ x, u x * fderiv ℝ φ x v = -∫ x, p x * φ x

namespace IsWeakDeriv

/-- A square integrable function on a disc times a test function. -/
theorem memLp_mul (hp : MemLp p 2 (volume.restrict (ball 0 ρ))) {φ : ℂ → ℂ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ ball 0 ρ) :
    MemLp (fun x => p x * φ x) 2 volume := by
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hc
  have h : MemLp (fun x => p x * φ x) 2 (volume.restrict (ball 0 ρ)) :=
    hp.of_le_mul (c := C) (hp.aestronglyMeasurable.mul hφ.aestronglyMeasurable)
      (.of_forall fun x => by
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  rw [← memLp_indicator_iff_restrict measurableSet_ball] at h
  refine (memLp_congr_ae (.of_forall fun x => ?_)).1 h
  by_cases hx : x ∈ ball 0 ρ
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun h => hx (hs h), mul_zero]

/-- A square integrable function on a disc times a test function is integrable. -/
theorem integrable_mul (hp : MemLp p 2 (volume.restrict (ball 0 ρ))) {φ : ℂ → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ ball 0 ρ) :
    Integrable fun x => p x * φ x := by
  have h := (memLp_mul hp hφ hc hs).restrict (tsupport φ)
  have : IsFiniteMeasure (volume.restrict (tsupport φ)) :=
    isFiniteMeasure_restrict.2 hc.isCompact.measure_lt_top.ne
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 (h.integrable one_le_two)
  exact subset_tsupport _ (right_ne_zero_of_mul hx)

/-- A bounded continuous function times a square integrable one. -/
theorem memLp_mul_of_continuousOn (hu : ContinuousOn u (closedBall 0 ρ))
    (hp : MemLp p 2 (volume.restrict (ball 0 ρ))) :
    MemLp (fun x => u x * p x) 2 (volume.restrict (ball 0 ρ)) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn hu
  refine hp.of_le_mul (c := C) (((hu.mono ball_subset_closedBall).aestronglyMeasurable
    measurableSet_ball).mul hp.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x (ball_subset_closedBall hx)) (norm_nonneg _)

/-- The function times a test function has a weak derivative on the plane. -/
theorem hasWeakDeriv_mul (h : IsWeakDeriv ρ v u p) {X : ℂ → ℂ} (hX : ContDiff ℝ ∞ X)
    (hXc : HasCompactSupport X) (hXρ : tsupport X ⊆ ball 0 ρ) :
    MemLp (fun x => p x * X x + u x * fderiv ℝ X x v) 2 volume ∧
      DiracSystem.HasWeakDeriv volume (fun x => u x * X x) v fun x =>
        p x * X x + u x * fderiv ℝ X x v := by
  have hXv : ContDiff ℝ ∞ fun x => fderiv ℝ X x v := DiracSystem.contDiff_fderiv_apply hX v
  have hXvc : HasCompactSupport fun x => fderiv ℝ X x v := hXc.fderiv_apply ℝ v
  have hXvρ : tsupport (fun x => fderiv ℝ X x v) ⊆ ball 0 ρ :=
    (tsupport_fderiv_apply_subset_tsupport X v).trans hXρ
  have hu := h.continuousOn.mono ball_subset_closedBall
  refine ⟨(memLp_mul h.memLp hX.continuous hXc hXρ).add
    ((continuous_mul_of_tsupport_subset isOpen_ball hu hXv.continuous
      hXvρ).memLp_of_hasCompactSupport hXvc.mul_left), fun ψ hψ hψc => ?_⟩
  have hφ : ContDiff ℝ ∞ fun x => X x * conj (ψ x) := hX.mul (conjCLE.contDiff.comp hψ)
  have hφs : tsupport (fun x => X x * conj (ψ x)) ⊆ ball 0 ρ :=
    (tsupport_mul_subset_left (f := X)).trans hXρ
  have h1 := h.integral_eq _ hφ hXc.mul_right hφs
  have hd : ∀ x, fderiv ℝ (fun x => X x * conj (ψ x)) x v =
      X x * conj (fderiv ℝ ψ x v) + fderiv ℝ X x v * conj (ψ x) := fun x => by
    have h2 : HasFDerivAt (fun x => X x * conj (ψ x)) _ x :=
      (hX.differentiable (by simp) x).hasFDerivAt.mul
        (conjCLE.hasFDerivAt.comp x (hψ.differentiable (by simp) x).hasFDerivAt)
    rw [h2.fderiv]
    simp [mul_comm]
  have hψ' := (DiracSystem.contDiff_fderiv_apply hψ v).continuous
  have i1 : Integrable fun x => u x * (X x * conj (fderiv ℝ ψ x v)) :=
    integrable_mul_of_tsupport_subset isOpen_ball hu (hX.continuous.mul (continuous_conj.comp hψ'))
      hXc.mul_right ((tsupport_mul_subset_left (f := X)).trans hXρ)
  have i2 : Integrable fun x => u x * (fderiv ℝ X x v * conj (ψ x)) :=
    integrable_mul_of_tsupport_subset isOpen_ball hu
      (hXv.continuous.mul (continuous_conj.comp hψ.continuous)) hXvc.mul_right
      ((tsupport_mul_subset_left (f := fun x => fderiv ℝ X x v)).trans hXvρ)
  have i3 := integrable_mul h.memLp hφ.continuous hXc.mul_right hφs
  simp only [hd, mul_add] at h1
  have hre : ∀ {f : ℂ → ℂ}, Integrable f → ∫ x, (f x).re = (∫ x, f x).re := fun hf =>
    reCLM.integral_comp_comm hf
  have h2 : ∫ x, u x * (X x * conj (fderiv ℝ ψ x v)) =
      -∫ x, (p x * (X x * conj (ψ x)) + u x * (fderiv ℝ X x v * conj (ψ x))) := by
    rw [integral_add i1 i2] at h1
    rw [integral_add i3 i2]
    linear_combination h1
  have h3 := congrArg re h2
  rw [neg_re, ← hre i1, ← hre (by exact i3.add i2)] at h3
  simpa only [Complex.inner, add_mul, mul_assoc] using h3

/-- Near a compact set the function extends to the plane. -/
theorem exists_hasWeakDeriv (h : IsWeakDeriv ρ v u p) (hρ : 0 < ρ) {S : Set ℂ} (hS : IsClosed S)
    (hSρ : S ⊆ ball 0 ρ) : ∃ (K : Set ℂ) (b b' : ℂ → ℂ), IsCompact K ∧ MemLp b 2 volume ∧
      (∀ x ∉ K, b x = 0) ∧ MemLp b' 2 volume ∧ DiracSystem.HasWeakDeriv volume b v b' ∧
      ∀ x ∈ S, b x = u x ∧ b' x = p x := by
  obtain ⟨r, hr, hSr⟩ := exists_pos_lt_subset_ball hρ hS hSρ
  set χ : ContDiffBump (0 : ℂ) := ⟨r, (r + ρ) / 2, hr.1, by linarith [hr.2]⟩
  set X : ℂ → ℂ := fun x => (χ x : ℂ)
  have hX : ContDiff ℝ ∞ X := ofRealCLM.contDiff.comp χ.contDiff
  have hXc : HasCompactSupport X := χ.hasCompactSupport.comp_left ofReal_zero
  have hXρ : tsupport X ⊆ ball 0 ρ := by
    refine (closure_mono (Function.support_comp_subset ofReal_zero χ)).trans ?_
    rw [← tsupport, χ.tsupport_eq]
    exact closedBall_subset_ball (by simp only [χ]; linarith [hr.2])
  have hX1 : ∀ x ∈ ball (0 : ℂ) r, X x = 1 ∧ fderiv ℝ X x v = 0 := fun x hx => by
    have h1 : X =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [isOpen_ball.mem_nhds hx] with z hz
      simp only [X]
      rw [χ.one_of_mem_closedBall (ball_subset_closedBall hz), ofReal_one]
    exact ⟨h1.eq_of_nhds, by rw [h1.fderiv_eq]; simp⟩
  obtain ⟨h1, h2⟩ := h.hasWeakDeriv_mul hX hXc hXρ
  exact ⟨tsupport X, _, _, hXc, (continuous_mul_of_tsupport_subset isOpen_ball
    (h.continuousOn.mono ball_subset_closedBall) hX.continuous
      hXρ).memLp_of_hasCompactSupport hXc.mul_left,
    fun x hx => by simp only [image_eq_zero_of_notMem_tsupport hx, mul_zero], h1, h2,
    fun x hx => by simp [hX1 x (hSr hx)]⟩

/-- Integration against a square integrable function passes to limits in square mean. -/
private theorem tendsto_integral_mul {f : ℕ → ℂ → ℂ} (hu : MemLp u 2 volume)
    (hw : MemLp w 2 volume) (hf : ∀ n, MemLp (f n) 2 volume)
    (h : Tendsto (fun n => ∫ x, ‖f n x - w x‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x * u x) atTop (𝓝 (∫ x, w x * u x)) := by
  have hl : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hw.toLp w)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hs := h.sqrt
    rw [Real.sqrt_zero] at hs
    refine hs.congr fun n => ?_
    rw [← DiracSystem.norm_toLp_sub_sq (hf n) hw, Real.sqrt_sq (norm_nonneg _)]
  have he : ∀ {g : ℂ → ℂ} (hg : MemLp g 2 volume), ∫ x, hg.toLp g x * u x = ∫ x, g x * u x :=
    fun hg => integral_congr_ae (hg.coeFn_toLp.mono fun x hx => by simp only [hx])
  simpa only [he] using MeasurableRiemann.tendsto_integral_coe_mul hu hl

/-- **The rule of Leibniz.** -/
theorem mul (h : IsWeakDeriv ρ v u p) (h' : IsWeakDeriv ρ v w q) :
    IsWeakDeriv ρ v (fun x => u x * w x) fun x => p x * w x + u x * q x where
  continuousOn := h.continuousOn.mul h'.continuousOn
  memLp := by
    have := memLp_mul_of_continuousOn h'.continuousOn h.memLp
    simp only [mul_comm (w _)] at this
    exact this.add (memLp_mul_of_continuousOn h.continuousOn h'.memLp)
  integral_eq φ hφ hc hs := by
    rcases le_or_gt ρ 0 with hρ | hρ
    · rw [ball_eq_empty.2 hρ, subset_empty_iff, tsupport_eq_empty_iff] at hs
      simp [hs]
    obtain ⟨K, b, b', hK, hb, hb0, hb', hd, hbw⟩ := h'.exists_hasWeakDeriv hρ
      (isClosed_tsupport φ) hs
    obtain ⟨f, hf, hfs, hf0, hf1⟩ := NahmPole.exists_smooth_approx one_pos (v := fun _ : Unit => v)
      hb hb0 (g := fun _ => b') (fun _ => hb') (fun _ => hd)
    have hfc : ∀ n, HasCompactSupport (f n) := fun n =>
      hK.cthickening.of_isClosed_subset (isClosed_tsupport _) (hfs n)
    have hu := h.continuousOn.mono ball_subset_closedBall
    have hφ' := DiracSystem.contDiff_fderiv_apply hφ v
    have hφ's := (tsupport_fderiv_apply_subset_tsupport φ v).trans hs
    have hφ'c := hc.fderiv_apply ℝ v
    have m1 : MemLp (fun x => u x * fderiv ℝ φ x v) 2 volume :=
      (continuous_mul_of_tsupport_subset isOpen_ball hu hφ'.continuous
        hφ's).memLp_of_hasCompactSupport hφ'c.mul_left
    have m2 : MemLp (fun x => u x * φ x) 2 volume :=
      (continuous_mul_of_tsupport_subset isOpen_ball hu hφ.continuous
        hs).memLp_of_hasCompactSupport hc.mul_left
    have m3 := memLp_mul h.memLp hφ.continuous hc hs
    have mf : ∀ n, MemLp (f n) 2 volume := fun n =>
      (hf n).continuous.memLp_of_hasCompactSupport (hfc n)
    have mf' : ∀ n, MemLp (fun x => fderiv ℝ (f n) x v) 2 volume := fun n =>
      (DiracSystem.contDiff_fderiv_apply (hf n) v).continuous.memLp_of_hasCompactSupport
        ((hfc n).fderiv_apply ℝ v)
    have t1 := tendsto_integral_mul m1 hb mf hf0
    have t2 := tendsto_integral_mul m2 hb' mf' (hf1 ())
    have t3 := tendsto_integral_mul m3 hb mf hf0
    have hadd : ∀ {a a' c c' : ℂ → ℂ}, MemLp a 2 volume → MemLp a' 2 volume → MemLp c 2 volume →
        MemLp c' 2 volume → (∫ x, a x * c x) + ∫ x, a' x * c' x = ∫ x, (a x * c x + a' x * c' x) :=
      fun ha ha' hc hc' => (integral_add (ha.integrable_mul hc) (ha'.integrable_mul hc')).symm
    have key : ∀ n, (∫ x, f n x * (u x * fderiv ℝ φ x v)) + ∫ x, fderiv ℝ (f n) x v * (u x * φ x) =
        -∫ x, f n x * (p x * φ x) := fun n => by
      have h1 := h.integral_eq (fun x => f n x * φ x) ((hf n).mul hφ) hc.mul_left
        ((tsupport_mul_subset_right (f := f n)).trans hs)
      have hd : ∀ x, fderiv ℝ (fun x => f n x * φ x) x v =
          f n x * fderiv ℝ φ x v + fderiv ℝ (f n) x v * φ x := fun x => by
        rw [fderiv_fun_mul ((hf n).differentiable (by simp) x) (hφ.differentiable (by simp) x)]
        simp [mul_comm]
      rw [hadd (mf n) (mf' n) m1 m2]
      simp only [hd] at h1
      simpa only [mul_add, mul_left_comm (u _), mul_left_comm (p _)] using h1
    have h1 := tendsto_nhds_unique (t1.add t2) (by simpa only [key] using t3.neg)
    have h2 : ∀ x, b x * (u x * fderiv ℝ φ x v) = u x * w x * fderiv ℝ φ x v := fun x => by
      by_cases hx : x ∈ tsupport φ
      · rw [(hbw x hx).1]
        ring
      · simp [fderiv_of_notMem_tsupport ℝ hx]
    have h3 : ∀ x, b x * (p x * φ x) + b' x * (u x * φ x) = (p x * w x + u x * q x) * φ x :=
      fun x => by
        by_cases hx : x ∈ tsupport φ
        · rw [(hbw x hx).1, (hbw x hx).2]
          ring
        · simp [image_eq_zero_of_notMem_tsupport hx]
    have h4 := hadd hb hb' m3 m2
    simp only [h2] at h1
    simp only [h3] at h4
    rw [← h4]
    linear_combination h1

/-- Constants have the weak derivative zero. -/
theorem const (c : ℂ) : IsWeakDeriv ρ v (fun _ => c) fun _ => 0 where
  continuousOn := continuousOn_const
  memLp := MemLp.zero'
  integral_eq φ hφ hc _ := by
    rw [integral_const_mul, integral_fderiv_apply_eq_zero (hφ.of_le (by simp)) hc]
    simp

/-- Powers. -/
theorem pow (h : IsWeakDeriv ρ v u p) (m : ℕ) :
    IsWeakDeriv ρ v (fun x => u x ^ m) fun x => m * u x ^ (m - 1) * p x := by
  induction m with
  | zero => simpa using const (ρ := ρ) (v := v) 1
  | succ m ih =>
    convert ih.mul h using 2 with x x
    · rw [pow_succ]
    · rcases m with _ | m
      · simp
      · simp only [Nat.add_sub_cancel]
        push_cast
        ring

/-- A continuous function times the derivative of a test function is integrable. -/
theorem integrable_mul_fderiv (h : IsWeakDeriv ρ v u p) {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ ball 0 ρ) :
    Integrable fun x => u x * fderiv ℝ φ x v :=
  integrable_mul_of_tsupport_subset isOpen_ball (h.continuousOn.mono ball_subset_closedBall)
    (DiracSystem.contDiff_fderiv_apply hφ v).continuous (hc.fderiv_apply ℝ v)
    ((tsupport_fderiv_apply_subset_tsupport φ v).trans hs)

/-- Differences. -/
theorem sub (h : IsWeakDeriv ρ v u p) (h' : IsWeakDeriv ρ v w q) :
    IsWeakDeriv ρ v (fun x => u x - w x) fun x => p x - q x where
  continuousOn := h.continuousOn.sub h'.continuousOn
  memLp := h.memLp.sub h'.memLp
  integral_eq φ hφ hc hs := by
    simp only [sub_mul]
    rw [integral_sub (h.integrable_mul_fderiv hφ hc hs) (h'.integrable_mul_fderiv hφ hc hs),
      integral_sub (integrable_mul h.memLp hφ.continuous hc hs)
        (integrable_mul h'.memLp hφ.continuous hc hs), h.integral_eq φ hφ hc hs,
      h'.integral_eq φ hφ hc hs]
    ring

/-- The weak derivative `∂̄`. -/
theorem integral_mul_wirtingerBar (h : IsWeakDeriv ρ 1 u p) (h' : IsWeakDeriv ρ I u q) {φ : ℂ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ ball 0 ρ) :
    ∫ x, u x * wirtingerBar φ x = -∫ x, (p x + I * q x) / 2 * φ x := by
  have h1 : ∀ x, u x * wirtingerBar φ x =
      2⁻¹ * (u x * fderiv ℝ φ x 1) + 2⁻¹ * I * (u x * fderiv ℝ φ x I) := fun x => by
    rw [wirtingerBar]
    ring
  have h2 : ∀ x, (p x + I * q x) / 2 * φ x = 2⁻¹ * (p x * φ x) + 2⁻¹ * I * (q x * φ x) :=
    fun x => by ring
  simp only [h1, h2]
  rw [integral_add ((h.integrable_mul_fderiv hφ hc hs).const_mul _)
      ((h'.integrable_mul_fderiv hφ hc hs).const_mul _),
    integral_add ((integrable_mul h.memLp hφ.continuous hc hs).const_mul _)
      ((integrable_mul h'.memLp hφ.continuous hc hs).const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, h.integral_eq φ hφ hc hs,
    h'.integral_eq φ hφ hc hs]
  ring

end IsWeakDeriv

end EmbeddedContact
