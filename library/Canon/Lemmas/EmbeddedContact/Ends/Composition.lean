/-
Functions of height and angle after a map close to a translation.
-/
import Canon.Lemmas.EmbeddedContact.Ends.HasDecay

/-!
# Composition and decay

The exponential decay of a function of height and angle can be tested after composition with a map
close to a translation.  Composition with a smooth function which is periodic in the angle keeps
decaying functions.

## Main results

* `EmbeddedContact.Ends.HasDecay.of_comp`: from the composite to the function.
* `EmbeddedContact.Ends.HasDecay.comp_periodic`: composition with a periodic function.
-/

open Filter Topology Asymptotics Set
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

/-- A property holds far out if it holds on a half-plane. -/
theorem eventually_comap_fst {P : ℝ × ℝ → Prop} :
    (∀ᶠ z in comap Prod.fst atTop, P z) ↔ ∃ s₀ : ℝ, ∀ z, s₀ < z.1 → P z := by
  refine ((atTop_basis_Ioi (α := ℝ)).comap (Prod.fst : ℝ × ℝ → ℝ)).eventually_iff.trans ?_
  simp

section Translation

variable {δ a₀ : ℝ} {ψ : ℝ × ℝ → ℝ × ℝ} (hψ : HasDecay δ fun z => ψ z - (z + (a₀, 0)))
include hψ

/-- A map close to a translation is differentiable far out, with a derivative close to one. -/
private theorem eventually_hasFDerivAt : ∀ᶠ z in comap Prod.fst atTop,
    HasFDerivAt ψ (fderiv ℝ (fun z => ψ z - (z + (a₀, 0))) z + 1) z := by
  filter_upwards [hψ.eventually_contDiffAt] with z hz
  have h1 := (hz.differentiableAt (by simp)).hasFDerivAt.add
    ((hasFDerivAt_id z).add_const (a₀, (0 : ℝ)))
  exact h1.congr_of_eventuallyEq (.of_forall fun y => by simp)

/-- The derivative of a map close to a translation. -/
theorem HasDecay.fderiv_sub_one : HasDecay δ fun z => _root_.fderiv ℝ ψ z - 1 :=
  hψ.fderiv.congr ((eventually_hasFDerivAt hψ).mono fun _ h => sub_eq_of_eq_add h.fderiv)

/-- The derivative of a map close to a translation is invertible far out. -/
theorem HasDecay.eventually_isUnit_fderiv (hδ : 0 < δ) : ∀ᶠ z in comap Prod.fst atTop,
    DifferentiableAt ℝ ψ z ∧ IsUnit (_root_.fderiv ℝ ψ z) := by
  filter_upwards [eventually_hasFDerivAt hψ, (hψ.fderiv_sub_one.tendsto
    hδ).norm.eventually_lt_const (show ‖(0 : ℝ × ℝ →L[ℝ] ℝ × ℝ)‖ < 1 by simp)] with z h hz
  have h1 := isUnit_one_sub_of_norm_lt_one ((norm_neg _).trans_lt hz)
  rw [sub_neg_eq_add, add_sub_cancel] at h1
  exact ⟨h.differentiableAt, h1⟩

/-- A map close to a translation moves heights by about the same amount. -/
theorem HasDecay.eventually_abs_fst_sub_le (hδ : 0 < δ) :
    ∀ᶠ z in comap Prod.fst atTop, |(ψ z).1 - (z.1 + a₀)| ≤ 1 := by
  filter_upwards [(hψ.tendsto hδ).norm.eventually_le_const
    (show ‖(0 : ℝ × ℝ)‖ < 1 by simp)] with z hz
  exact (norm_fst_le (ψ z - (z + (a₀, 0)))).trans hz

/-- A map close to a translation takes points far out to such points. -/
theorem HasDecay.tendsto_comap_fst (hδ : 0 < δ) :
    Tendsto ψ (comap Prod.fst atTop) (comap Prod.fst atTop) := by
  refine tendsto_comap_iff.2 (tendsto_atTop_mono' _ ((hψ.eventually_abs_fst_sub_le hδ).mono
    fun z hz => ?_) (tendsto_atTop_add_const_right _ (a₀ - 1) Filter.tendsto_comap))
  have h1 := (abs_le.1 hz).1
  simp only [Function.comp_apply]
  linarith

/-- Composition with a map close to a translation. -/
theorem HasDecay.comp_translation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {δ' : ℝ} (hf : HasDecay δ' f) (hδ : 0 ≤ δ) : HasDecay δ' fun z => f (ψ z) :=
  hf.comp (((hψ.mono hδ).add (hasDecay_const (a₀, 0))).congr
    (.of_forall fun z => by beta_reduce; rw [← sub_sub, sub_add_cancel]))

end Translation

/-- The derivatives of a function of height and angle from those of a composite. -/
private theorem isBigO_of_comp (n : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {δ δ' a₀ : ℝ} (hδ' : 0 < δ') {ψ : ℝ × ℝ → ℝ × ℝ}
    (hψ : HasDecay δ' fun z => ψ z - (z + (a₀, 0)))
    (hs : ∀ s₀ : ℝ, ∀ᶠ y in comap Prod.fst atTop, ∃ z : ℝ × ℝ, s₀ < z.1 ∧ ψ z = y)
    {f : ℝ × ℝ → F} {σ₀ : ℝ} (hfs : ContDiffOn ℝ ∞ f {y | σ₀ < y.1})
    (hf : HasDecay δ fun z => f (ψ z)) :
    iteratedFDeriv ℝ n f =O[comap Prod.fst atTop] fun y => Real.exp (-δ * y.1) := by
  have h0 := hψ.eventually_abs_fst_sub_le hδ'
  induction n generalizing F with
  | zero =>
    obtain ⟨C, hC⟩ := hf.isBigO_zero.bound
    obtain ⟨s₁, hs₁⟩ := eventually_comap_fst.1 (hC.and h0)
    refine .of_bound (|C| * Real.exp (|δ| * (1 + |a₀|))) ?_
    filter_upwards [hs s₁] with y ⟨z, hz, hzy⟩
    obtain ⟨h1, h2⟩ := hs₁ z hz
    rw [Real.norm_eq_abs, Real.abs_exp, hzy] at h1
    rw [hzy] at h2
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Real.abs_exp, mul_assoc, ← Real.exp_add]
    refine h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg C)))
    have h4 : |y.1 - z.1| ≤ 1 + |a₀| := by
      have := abs_add_le (y.1 - (z.1 + a₀)) a₀
      rw [show y.1 - (z.1 + a₀) + a₀ = y.1 - z.1 by ring] at this
      linarith
    have h5 : δ * (y.1 - z.1) ≤ |δ| * (1 + |a₀|) :=
      (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left h4 (abs_nonneg δ)))
    linarith
  | succ n ih =>
    have hf' : HasDecay δ fun z => fderiv ℝ f (ψ z) := by
      refine (hf.fderiv.add ((hf.fderiv.bilin (hψ.fderiv_sub_one.ringInverse hδ')
        (.compL ℝ (ℝ × ℝ) (ℝ × ℝ) F)).mono (le_add_of_nonneg_right hδ'.le))).congr ?_
      filter_upwards [hψ.eventually_isUnit_fderiv hδ', h0,
        eventually_lt_fst (σ₀ + 1 + |a₀|)] with z ⟨h2, h3⟩ h4 h5
      have h6 : σ₀ < (ψ z).1 := by linarith [(abs_le.1 h4).1, neg_abs_le a₀]
      have h7 : fderiv ℝ (fun z => f (ψ z)) z = fderiv ℝ f (ψ z) ∘L fderiv ℝ ψ z :=
        (((hfs.contDiffAt ((isOpen_lt_fst σ₀).mem_nhds h6)).differentiableAt
          (by simp)).hasFDerivAt.comp z h2.hasFDerivAt).fderiv
      refine ContinuousLinearMap.ext fun v => ?_
      have h8 : fderiv ℝ ψ z (Ring.inverse (fderiv ℝ ψ z) v) = v :=
        DFunLike.congr_fun (Ring.mul_inverse_cancel _ h3) v
      simp [h7, h8]
    exact isBigO_iteratedFDeriv_succ .rfl
      (ih (hfs.fderiv_of_isOpen (isOpen_lt_fst σ₀) (by simp)) hf')

/-- **Functions of height and angle.**  Let `ψ` be close to a translation far out and onto there.
If a function decays after composition with `ψ`, it decays. -/
theorem HasDecay.of_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {δ δ' a₀ : ℝ}
    (hδ' : 0 < δ') {ψ : ℝ × ℝ → ℝ × ℝ} (hψ : HasDecay δ' fun z => ψ z - (z + (a₀, 0)))
    (hs : ∀ s₀ : ℝ, ∀ᶠ y in comap Prod.fst atTop, ∃ z : ℝ × ℝ, s₀ < z.1 ∧ ψ z = y)
    {f : ℝ × ℝ → F} {σ₀ : ℝ} (hfs : ContDiffOn ℝ ∞ f {y | σ₀ < y.1})
    (hf : HasDecay δ fun z => f (ψ z)) : HasDecay δ f :=
  ⟨⟨σ₀, hfs⟩, fun n => isBigO_of_comp n hδ' hψ hs hfs hf⟩

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A smooth function of an angle and a vector which vanishes at the vector zero is bounded by the
vector. -/
private theorem exists_norm_le {Φ : ℝ × F → G} (hΦ : ContDiff ℝ ∞ Φ)
    (hp : ∀ t x, Φ (t + 1, x) = Φ (t, x)) (h0 : ∀ t, Φ (t, 0) = 0) (R : ℝ) :
    ∃ C, ∀ t x, ‖x‖ ≤ R → ‖Φ (t, x)‖ ≤ C * ‖x‖ := by
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_closedBall (0 : F) R)).exists_bound_of_continuousOn
      (hΦ.continuous_fderiv (by simp)).continuousOn
  refine ⟨C, fun t x hx => ?_⟩
  have h1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖Φ (t, x)‖ ≤ C * ‖x‖ := by
    have hR : 0 ≤ R := (norm_nonneg x).trans hx
    have h2 := (convex_closedBall (0 : F) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun y => Φ (t, y)) (f' := fun y => fderiv ℝ Φ (t, y) ∘L .inr ℝ ℝ F) (C := C)
      (fun y _ => ((hΦ.differentiable (by simp) (t, y)).hasFDerivAt.comp y
        (hasFDerivAt_prodMk_right t y)).hasFDerivWithinAt) (fun y hy => ?_)
      (Metric.mem_closedBall_self hR) (mem_closedBall_zero_iff.2 hx)
    · simpa [h0] using h2
    · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (ContinuousLinearMap.norm_inr_le_one _ _ _)).trans (hC (t, y) ⟨ht, hy⟩)
  have h2 : Function.Periodic (fun t => Φ (t, x)) 1 := fun t => hp t x
  obtain ⟨s, hs, hst⟩ := h2.exists_mem_Ico₀ one_pos t
  exact (congrArg norm hst).trans_le (h1 s (Ico_subset_Icc_self hs))

/-- The derivatives of a composite with a periodic function. -/
private theorem isBigO_comp_periodic (n : ℕ) {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {δ : ℝ} (hδ : 0 ≤ δ)
    {Φ : ℝ × F → G} (hΦ : ContDiff ℝ ∞ Φ) (hp : ∀ t x, Φ (t + 1, x) = Φ (t, x))
    (h0 : ∀ t, Φ (t, 0) = 0) {r : ℝ × ℝ → F} (hr : HasDecay δ r) :
    iteratedFDeriv ℝ n (fun z => Φ (z.2, r z)) =O[comap Prod.fst atTop]
      fun z => Real.exp (-δ * z.1) := by
  induction n generalizing F G with
  | zero =>
    obtain ⟨C, hC⟩ := hr.isBigO_zero.bound
    obtain ⟨A, hA⟩ := exists_norm_le hΦ hp h0 |C|
    refine .of_bound (|A| * |C|) ?_
    filter_upwards [hC, eventually_lt_fst 0] with z hz hz0
    rw [Real.norm_eq_abs, Real.abs_exp] at hz
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Real.abs_exp]
    have h2 : Real.exp (-δ * z.1) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h3 : ‖r z‖ ≤ |C| * Real.exp (-δ * z.1) :=
      hz.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
    refine (hA z.2 (r z) (h3.trans (mul_le_of_le_one_right (abs_nonneg C) h2))).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_abs_self A) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left h3 (abs_nonneg A))
  | succ n ih =>
    let Ψ : ℝ × F × (ℝ × ℝ →L[ℝ] F) → (ℝ × ℝ →L[ℝ] G) := fun p =>
      fderiv ℝ Φ (p.1, p.2.1) ∘L (.inl ℝ ℝ F ∘L .snd ℝ ℝ ℝ + .inr ℝ ℝ F ∘L p.2.2)
    have hΨ : ContDiff ℝ ∞ Ψ :=
      ((hΦ.fderiv_right (m := ∞) (by simp)).comp (contDiff_fst.prodMk contDiff_snd.fst)).clm_comp
        (contDiff_const.add (contDiff_const.clm_comp contDiff_snd.snd))
    have hd (t x) : fderiv ℝ Φ (t + 1, x) = fderiv ℝ Φ (t, x) := by
      have h1 : (fun p => Φ (p + (1, 0))) = Φ :=
        funext fun ⟨s, y⟩ => by rw [Prod.mk_add_mk, add_zero, hp]
      have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := Φ) (x := (t, x)) (1, 0)
      rw [h1, Prod.mk_add_mk, add_zero] at h2
      exact h2.symm
    refine isBigO_iteratedFDeriv_succ ?_ (ih hΨ (fun t x => by simp only [Ψ, hd]) (fun t => ?_)
      (hr.prodMk hr.fderiv))
    · filter_upwards [hr.eventually_contDiffAt] with z hz
      have h3 := ((hΦ.differentiable (by simp) (z.2, r z)).hasFDerivAt.comp z
        (hasFDerivAt_snd.prodMk (hz.differentiableAt (by simp)).hasFDerivAt)).fderiv
      exact h3.trans (congrArg (fderiv ℝ Φ (z.2, r z) ∘L ·)
        (ContinuousLinearMap.ext fun v => Prod.ext (by simp) (by simp)))
    · have h2 : HasFDerivAt (fun s : ℝ => Φ (s, (0 : F))) (fderiv ℝ Φ (t, 0) ∘L .inl ℝ ℝ F) t :=
        (hΦ.differentiable (by simp) (t, 0)).hasFDerivAt.comp t (hasFDerivAt_prodMk_left t 0)
      simp only [h0] at h2
      have h3 := h2.unique (hasFDerivAt_const (0 : G) t)
      refine ContinuousLinearMap.ext fun v => ?_
      simpa [Ψ] using DFunLike.congr_fun h3 v.2

/-- **Composites with a periodic function.**  A smooth function of an angle and a vector which
vanishes at the vector zero takes decaying vectors to decaying ones. -/
theorem HasDecay.comp_periodic {δ : ℝ} {r : ℝ × ℝ → F} (hr : HasDecay δ r) (hδ : 0 ≤ δ)
    {Φ : ℝ × F → G} (hΦ : ContDiff ℝ ∞ Φ) (hp : ∀ t x, Φ (t + 1, x) = Φ (t, x))
    (h0 : ∀ t, Φ (t, 0) = 0) : HasDecay δ fun z => Φ (z.2, r z) where
  exists_contDiffOn := hr.exists_contDiffOn.imp fun _ h =>
    hΦ.comp_contDiffOn (contDiff_snd.contDiffOn.prodMk h)
  isBigO n := isBigO_comp_periodic n hδ hΦ hp h0 hr

end EmbeddedContact.Ends
