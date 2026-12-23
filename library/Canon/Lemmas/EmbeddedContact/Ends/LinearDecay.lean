/-
Decay of the derivatives of solutions of linear equations on half-cylinders.
-/
import Canon.Lemmas.EmbeddedContact.Ends.HasDecay
import Canon.Lemmas.EmbeddedContact.Ends.LoopOperator
import Canon.Lemmas.EmbeddedContact.Ends.Slices
import Canon.Lemmas.SpectralFlow.InteriorEstimate

/-!
# Decay of derivatives

A solution of `∂f/∂s + i ∂f/∂t + A f = g` on a half-cylinder whose slices decay exponentially in the
square mean decays with all derivatives, if `g` does and the derivatives of `A` are bounded.

## Main results

* `EmbeddedContact.Ends.hasDecay_of_slice`: the decay.
-/

open Complex Filter Topology Asymptotics Set SpectralFlow
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Ends

variable {s₀ δ : ℝ} {f g : ℝ × ℝ → ℂ}

/-! ### Decay in the norm of loops -/

/-- The derivatives of `f` up to the order `n` decay in the norm of loops. -/
def SliceDecay (δ : ℝ) : ℕ → (ℝ × ℝ → ℂ) → Prop
  | 0, f => (fun s => slice f s) =O[atTop] fun s => Real.exp (-δ * s)
  | n + 1, f => SliceDecay δ n f ∧ SliceDecay δ n (fun z => fderiv ℝ f z (1, 0)) ∧
      SliceDecay δ n fun z => fderiv ℝ f z (0, 1)

theorem fderiv_eq_of_lt (h : ∀ z, s₀ < z.1 → f z = g z) {z : ℝ × ℝ} (hz : s₀ < z.1) :
    fderiv ℝ f z = fderiv ℝ g z :=
  EventuallyEq.fderiv_eq (eventually_of_mem ((isOpen_lt_fst s₀).mem_nhds hz) h)

theorem SliceDecay.congr {n : ℕ} (hf : SliceDecay δ n f) (h : ∀ z, s₀ < z.1 → g z = f z) :
    SliceDecay δ n g := by
  induction n generalizing f g with
  | zero =>
    exact IsBigO.congr' hf ((eventually_gt_atTop s₀).mono fun s hs =>
      slice_congr fun t => (h (s, t) hs).symm) .rfl
  | succ n ih =>
    exact ⟨ih hf.1 h, ih hf.2.1 fun z hz => by rw [fderiv_eq_of_lt h hz],
      ih hf.2.2 fun z hz => by rw [fderiv_eq_of_lt h hz]⟩

theorem SliceDecay.of_le {n m : ℕ} (hf : SliceDecay δ n f) (h : m ≤ n) : SliceDecay δ m f := by
  induction h with
  | refl => exact hf
  | step _ ih => exact ih hf.1

theorem SliceDecay.add {n : ℕ} (hf : SliceDecay δ n f) (hg : SliceDecay δ n g)
    (hfp : IsPeriodicOn (Ioi s₀) f) (hgp : IsPeriodicOn (Ioi s₀) g) :
    SliceDecay δ n fun z => f z + g z := by
  induction n generalizing f g with
  | zero =>
    exact (IsBigO.add hf hg).congr' ((eventually_gt_atTop s₀).mono fun s hs =>
      (slice_add hfp hgp isOpen_Ioi hs).symm) .rfl
  | succ n ih =>
    have h : ∀ v z, s₀ < z.1 →
        fderiv ℝ (fun z => f z + g z) z v = fderiv ℝ f z v + fderiv ℝ g z v := fun v z hz => by
      rw [fderiv_fun_add (hfp.differentiableAt isOpen_Ioi hz)
        (hgp.differentiableAt isOpen_Ioi hz)]
      rfl
    exact ⟨ih hf.1 hg.1 hfp hgp,
      (ih hf.2.1 hg.2.1 (hfp.fderiv isOpen_Ioi _) (hgp.fderiv isOpen_Ioi _)).congr (h _),
      (ih hf.2.2 hg.2.2 (hfp.fderiv isOpen_Ioi _) (hgp.fderiv isOpen_Ioi _)).congr (h _)⟩

/-- A bound far out holds on whole slices. -/
theorem HasDecay.exists_forall_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} (hf : HasDecay δ f) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ s in atTop, ∀ t, ‖f (s, t)‖ ≤ C * Real.exp (-δ * s) := by
  obtain ⟨C, hC0, hC⟩ := hf.isBigO_zero.exists_nonneg
  refine ⟨C, hC0, (eventually_comap.1 hC.bound).mono fun s hs t => ?_⟩
  simpa [Real.abs_exp] using hs (s, t) rfl

theorem fderiv_clm_apply_eq {A : ℝ × ℝ → ℂ →L[ℝ] ℂ} (hA : IsPeriodicOn (Ioi s₀) A)
    (hf : IsPeriodicOn (Ioi s₀) f) {z : ℝ × ℝ} (hz : s₀ < z.1) (v : ℝ × ℝ) :
    fderiv ℝ (fun z => A z (f z)) z v = fderiv ℝ A z v (f z) + A z (fderiv ℝ f z v) := by
  rw [((hA.differentiableAt isOpen_Ioi hz).hasFDerivAt.clm_apply
    (hf.differentiableAt isOpen_Ioi hz).hasFDerivAt).fderiv]
  simp [add_comm]

theorem SliceDecay.clm {n : ℕ} {A : ℝ × ℝ → ℂ →L[ℝ] ℂ} (hf : SliceDecay δ n f)
    (hA : HasDecay 0 A) (hAp : IsPeriodicOn (Ioi s₀) A) (hfp : IsPeriodicOn (Ioi s₀) f) :
    SliceDecay δ n fun z => A z (f z) := by
  induction n generalizing f A with
  | zero =>
    obtain ⟨C, hC0, hC⟩ := hA.exists_forall_norm_le
    refine IsBigO.trans (.of_bound C ?_) hf
    filter_upwards [hC, eventually_gt_atTop s₀] with s hs hs'
    refine norm_le_mul_norm hC0 fun t => ?_
    rw [slice_apply (hAp.clm_apply hfp) isOpen_Ioi hs', slice_apply hfp isOpen_Ioi hs']
    refine ((A (s, t)).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    simpa using hs t
  | succ n ih =>
    have h : ∀ v, SliceDecay δ n (fun z => fderiv ℝ f z v) →
        SliceDecay δ n fun z => fderiv ℝ (fun z => A z (f z)) z v := fun v hv =>
      ((ih hf.1 (hA.fderiv.clm (.apply ℝ _ v)) (hAp.fderiv isOpen_Ioi v) hfp).add
        (ih hv hA hAp (hfp.fderiv isOpen_Ioi v)) ((hAp.fderiv isOpen_Ioi v).clm_apply hfp)
        (hAp.clm_apply (hfp.fderiv isOpen_Ioi v))).congr fun z hz =>
          fderiv_clm_apply_eq hAp hfp hz v
    exact ⟨ih hf.1 hA hAp hfp, h _ hf.2.1, h _ hf.2.2⟩

theorem HasDecay.sliceDecay (hg : HasDecay δ g) (hgp : IsPeriodicOn (Ioi s₀) g) (n : ℕ) :
    SliceDecay δ n g := by
  induction n generalizing g with
  | zero =>
    obtain ⟨C, hC0, hC⟩ := hg.exists_forall_norm_le
    refine .of_bound C ?_
    filter_upwards [hC, eventually_gt_atTop s₀] with s hs hs'
    refine norm_le_of_forall_le fun t => ?_
    rw [slice_apply hgp isOpen_Ioi hs', Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hs t
  | succ n ih =>
    exact ⟨ih hg hgp, ih (hg.fderiv.clm (.apply ℝ _ _)) (hgp.fderiv isOpen_Ioi _),
      ih (hg.fderiv.clm (.apply ℝ _ _)) (hgp.fderiv isOpen_Ioi _)⟩

/-- Decay in the norm of loops with all derivatives is decay with all derivatives. -/
theorem hasDecay_of_sliceDecay (hfp : IsPeriodicOn (Ioi s₀) f) (hf : ∀ n, SliceDecay δ n f) :
    HasDecay δ f := by
  refine ⟨⟨s₀, hfp.contDiffOn⟩, fun n => ?_⟩
  induction n generalizing f with
  | zero =>
    have h0 := ((hf 0).norm_left.const_mul_left 2).add ((hf 1).2.2.norm_left.const_mul_left 2)
    refine .trans (.of_bound 1 ?_) (h0.comp_tendsto tendsto_comap)
    filter_upwards [eventually_lt_fst s₀] with z hz
    have h1 := norm_apply_le (slice f z.1) z.2
    rw [slice_apply hfp isOpen_Ioi hz, loopDeriv_slice hfp isOpen_Ioi hz] at h1
    rw [norm_iteratedFDeriv_zero, one_mul]
    exact h1.trans (le_abs_self _)
  | succ n ih =>
    have hD : ∀ v, IsPeriodicOn (Ioi s₀) (fun z => fderiv ℝ f z v) := fun v =>
      hfp.fderiv isOpen_Ioi v
    have h1 := ih (hD (1, 0)) fun n => (hf (n + 1)).2.1
    have h2 := ih (hD (0, 1)) fun n => (hf (n + 1)).2.2
    let L₁ : ℂ →L[ℝ] ℝ × ℝ →L[ℝ] ℂ := ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ (.fst ℝ ℝ ℝ)
    let L₂ : ℂ →L[ℝ] ℝ × ℝ →L[ℝ] ℂ := ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ (.snd ℝ ℝ ℝ)
    have hL : fderiv ℝ f = fun z => L₁ (fderiv ℝ f z (1, 0)) + L₂ (fderiv ℝ f z (0, 1)) := by
      funext z
      ext <;> simp [L₁, L₂]
    refine isBigO_iteratedFDeriv_succ (.of_forall fun z => congrFun hL z) ?_
    have hn : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
    have hc : ∀ (L : ℂ →L[ℝ] ℝ × ℝ →L[ℝ] ℂ) (v z : ℝ × ℝ), s₀ < z.1 →
        ContDiffAt ℝ ∞ (fun z => L (fderiv ℝ f z v)) z := fun L v z hz =>
      L.contDiff.contDiffAt.comp z ((hD v).contDiffAt isOpen_Ioi hz)
    have e : ∀ (L : ℂ →L[ℝ] ℝ × ℝ →L[ℝ] ℂ) (v : ℝ × ℝ),
        iteratedFDeriv ℝ n (fun z => fderiv ℝ f z v) =O[comap Prod.fst atTop]
          (fun z => Real.exp (-δ * z.1)) →
        iteratedFDeriv ℝ n (fun z => L (fderiv ℝ f z v)) =O[comap Prod.fst atTop]
          fun z => Real.exp (-δ * z.1) := fun L v h =>
      .trans (.of_bound ‖L‖ ((eventually_lt_fst s₀).mono fun z hz =>
        L.norm_iteratedFDeriv_comp_left ((hD v).contDiffAt isOpen_Ioi hz) hn)) h
    refine ((e L₁ _ h1).add (e L₂ _ h2)).congr' ?_ .rfl
    filter_upwards [eventually_lt_fst s₀] with z hz
    exact (fun_iteratedFDeriv_add_apply ((hc L₁ _ z hz).of_le hn) ((hc L₂ _ z hz).of_le hn)).symm

/-! ### The equation -/

/-- The operator `-i d/dt` on loops. -/
def loopTurn : Module.End ℝ loops := -(loopI ∘ₗ loopDeriv)

theorem isSymmetric_loopTurn : loopTurn.IsSymmetric := fun f g => by
  change ⟪-loopI (loopDeriv f), g⟫ = ⟪f, -loopI (loopDeriv g)⟫
  rw [inner_neg_left, inner_neg_right, inner_loopI, inner_loopDeriv, loopDeriv_loopI, neg_neg]

theorem isPeriodicOn_turn (hf : IsPeriodicOn (Ioi s₀) f) :
    IsPeriodicOn (Ioi s₀) fun z => -I * fderiv ℝ f z (0, 1) :=
  (isPeriodicOn_const (-I • ContinuousLinearMap.id ℝ ℂ)).clm_apply (hf.fderiv isOpen_Ioi (0, 1))

theorem loopTurn_slice (hf : IsPeriodicOn (Ioi s₀) f) {s : ℝ} (hs : s₀ < s) :
    loopTurn (slice f s) = slice (fun z => -I * fderiv ℝ f z (0, 1)) s := by
  refine Subtype.ext (funext fun t => ?_)
  rw [slice_apply (isPeriodicOn_turn hf) isOpen_Ioi hs, neg_mul,
    ← slice_apply (hf.fderiv isOpen_Ioi (0, 1)) isOpen_Ioi hs, ← loopDeriv_slice hf isOpen_Ioi hs]
  rfl

theorem continuousAt_loopTurn_slice (hf : IsPeriodicOn (Ioi s₀) f) {s : ℝ} (hs : s₀ < s) :
    ContinuousAt (fun s => loopTurn (slice f s)) s :=
  ((continuousOn_slice (isPeriodicOn_turn hf) isOpen_Ioi).continuousAt (Ioi_mem_nhds hs)).congr
    ((eventually_gt_nhds hs).mono fun _ hσ => (loopTurn_slice hf hσ).symm)

variable {A : ℝ × ℝ → ℂ →L[ℝ] ℂ}

/-- The derivative in the height solves an equation of the same kind. -/
theorem equation_fderiv (hAp : IsPeriodicOn (Ioi s₀) A) (hfp : IsPeriodicOn (Ioi s₀) f)
    (he : ∀ z, s₀ < z.1 → fderiv ℝ f z (1, 0) + I * fderiv ℝ f z (0, 1) + A z (f z) = g z)
    {z : ℝ × ℝ} (hz : s₀ < z.1) :
    fderiv ℝ (fun z => fderiv ℝ f z (1, 0)) z (1, 0) +
      I * fderiv ℝ (fun z => fderiv ℝ f z (1, 0)) z (0, 1) + A z (fderiv ℝ f z (1, 0)) =
        fderiv ℝ g z (1, 0) + (-fderiv ℝ A z (1, 0)) (f z) := by
  have h1 := ((hfp.fderiv isOpen_Ioi (1, 0)).differentiableAt isOpen_Ioi hz).hasFDerivAt
  have h2 := ((hfp.fderiv isOpen_Ioi (0, 1)).differentiableAt isOpen_Ioi hz).hasFDerivAt.const_mul I
  have h3 := ((hAp.clm_apply hfp).differentiableAt isOpen_Ioi hz).hasFDerivAt
  have h4 := ((h1.add h2).add h3).fderiv
  have h5 : fderiv ℝ g z = _ := (fderiv_eq_of_lt (fun z hz => (he z hz).symm) hz).trans h4
  rw [h5, fderiv_fderiv_comm hfp isOpen_Ioi hz (1, 0) (0, 1)]
  simp only [add_apply, smul_apply, fderiv_clm_apply_eq hAp hfp hz, smul_eq_mul, neg_apply]
  ring

/-- A loop whose slices decay is bounded on pieces of the same length. -/
theorem SliceDecay.exists_bound (hf : SliceDecay δ 0 f) : ∃ C, 0 ≤ C ∧ ∀ᶠ c in atTop,
    ∀ s ∈ Icc (c - 2) (c + 2), ‖slice f s‖ ≤ C * Real.exp (-δ * c) := by
  obtain ⟨C, hC0, hC⟩ := IsBigO.exists_nonneg hf
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 hC.bound
  refine ⟨C * Real.exp (|δ| * 2), by positivity, (eventually_ge_atTop (s₁ + 2)).mono
    fun c hc s hs => (hs₁ s (by linarith [hs.1])).trans ?_⟩
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0
  have h1 : |s - c| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2]
  have h2 := (neg_abs_le (δ * (s - c))).trans' (neg_le_neg ((abs_mul δ (s - c)).trans_le
    (mul_le_mul_of_nonneg_left h1 (abs_nonneg δ))))
  linarith

/-- The derivative in the height decays in the norm of loops. -/
theorem SliceDecay.fderiv_height (hA : HasDecay 0 A) (hAp : IsPeriodicOn (Ioi s₀) A)
    (hfp : IsPeriodicOn (Ioi s₀) f) (hgp : IsPeriodicOn (Ioi s₀) g)
    (he : ∀ z, s₀ < z.1 → fderiv ℝ f z (1, 0) + I * fderiv ℝ f z (0, 1) + A z (f z) = g z)
    (hf : SliceDecay δ 0 f) (hg : SliceDecay δ 1 g) :
    SliceDecay δ 0 fun z => fderiv ℝ f z (1, 0) := by
  have hD : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℝ × ℝ → F},
      IsPeriodicOn (Ioi s₀) k → IsPeriodicOn (Ioi s₀) fun z => fderiv ℝ k z (1, 0) :=
    fun hk => hk.fderiv isOpen_Ioi _
  have hAn := hAp.neg
  have hAd := (hD hAp).neg
  have h₀p := hgp.add (hAn.clm_apply hfp)
  have h₁p := (hD hgp).add (hAd.clm_apply hfp)
  have h₀ : SliceDecay δ 0 fun z => g z + (-A z) (f z) :=
    hg.1.add (hf.clm hA.neg hAn hfp) hgp (hAn.clm_apply hfp)
  have h₁ : SliceDecay δ 0 fun z => fderiv ℝ g z (1, 0) + (-fderiv ℝ A z (1, 0)) (f z) :=
    hg.2.1.add (hf.clm (hA.fderiv.clm (.apply ℝ _ (1, 0))).neg hAd hfp) (hD hgp)
      (hAd.clm_apply hfp)
  obtain ⟨C, hC0, hC⟩ := hf.exists_bound
  obtain ⟨C₀, hC₀0, hC₀⟩ := h₀.exists_bound
  obtain ⟨C₁, hC₁0, hC₁⟩ := h₁.exists_bound
  obtain ⟨L, hL0, hL⟩ := hA.exists_forall_norm_le
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 hL
  refine .of_bound (12 * (3 + L) * (C + C₀ + C₁)) ?_
  filter_upwards [hC, hC₀, hC₁, eventually_gt_atTop (s₀ + 2), eventually_ge_atTop (s₁ + 2)] with
    c e e₀ e₁ hc hc'
  have hlt : ∀ s ∈ Icc (c - 2) (c + 2), s₀ < s := fun s hs => by linarith [hs.1]
  have hE := (Real.exp_pos (-δ * c)).le
  rw [Real.norm_of_nonneg hE, mul_assoc]
  refine norm_deriv_le isSymmetric_loopTurn (w := slice f)
    (η := slice fun z => g z + (-A z) (f z))
    (η₁ := slice fun z => fderiv ℝ g z (1, 0) + (-fderiv ℝ A z (1, 0)) (f z) +
      (-A z) (fderiv ℝ f z (1, 0))) hL0
    (fun s hs => hasDerivAt_slice hfp isOpen_Ioi (hlt s hs)) (fun s hs => ?_) (fun s hs => ?_)
    (fun s hs => continuousAt_loopTurn_slice hfp (hlt s hs))
    (fun s hs => continuousAt_loopTurn_slice (hD hfp) (hlt s hs))
    ((continuousOn_slice h₀p isOpen_Ioi).mono hlt)
    ((continuousOn_slice (h₁p.add (hAn.clm_apply (hD hfp))) isOpen_Ioi).mono hlt)
    (fun s hs => (e s hs).trans ?_) (fun s hs => (e₀ s hs).trans ?_) fun s hs => ?_
  · refine Subtype.ext (funext fun t => ?_)
    rw [loopTurn_slice hfp (hlt s hs), slice_apply (hD hfp) isOpen_Ioi (hlt s hs)]
    change _ = (slice _ s : ℝ → ℂ) t + (slice _ s : ℝ → ℂ) t
    rw [slice_apply (isPeriodicOn_turn hfp) isOpen_Ioi (hlt s hs),
      slice_apply h₀p isOpen_Ioi (hlt s hs), ← he (s, t) (hlt s hs), neg_apply]
    ring
  · refine (hasDerivAt_slice (hD hfp) isOpen_Ioi (hlt s hs)).congr_deriv
      (Subtype.ext (funext fun t => ?_))
    rw [loopTurn_slice (hD hfp) (hlt s hs), slice_apply (hD (hD hfp)) isOpen_Ioi (hlt s hs)]
    change _ = (slice _ s : ℝ → ℂ) t + (slice _ s : ℝ → ℂ) t
    rw [slice_apply (isPeriodicOn_turn (hD hfp)) isOpen_Ioi (hlt s hs),
      slice_apply (h₁p.add (hAn.clm_apply (hD hfp))) isOpen_Ioi (hlt s hs),
      ← equation_fderiv hAp hfp he (z := (s, t)) (hlt s hs), neg_apply]
    ring
  · gcongr
    linarith
  · gcongr
    linarith
  · rw [slice_add h₁p (hAn.clm_apply (hD hfp)) isOpen_Ioi (hlt s hs)]
    refine (norm_add_le _ _).trans (add_le_add ((e₁ s hs).trans (by gcongr; linarith))
      (norm_le_mul_norm hL0 fun t => ?_))
    rw [slice_apply (hAn.clm_apply (hD hfp)) isOpen_Ioi (hlt s hs),
      slice_apply (hD hfp) isOpen_Ioi (hlt s hs), neg_apply, norm_neg]
    refine ((A (s, t)).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    simpa using hs₁ s (by linarith [hs.1]) t

/-- Decay in the norm of loops up to a given order. -/
theorem SliceDecay.of_equation (hA : HasDecay 0 A) (hAp : IsPeriodicOn (Ioi s₀) A) (n : ℕ)
    (hfp : IsPeriodicOn (Ioi s₀) f) (hgp : IsPeriodicOn (Ioi s₀) g)
    (he : ∀ z, s₀ < z.1 → fderiv ℝ f z (1, 0) + I * fderiv ℝ f z (0, 1) + A z (f z) = g z)
    (hf : SliceDecay δ 0 f) (hg : SliceDecay δ n g) : SliceDecay δ n f := by
  induction n generalizing f g with
  | zero => exact hf
  | succ n ih =>
    have hn := ih hfp hgp he hf hg.1
    have hAd := (hAp.fderiv isOpen_Ioi (1, 0)).neg
    have hfd := hfp.fderiv isOpen_Ioi (1, 0)
    have h₁ := ih hfd ((hgp.fderiv isOpen_Ioi (1, 0)).add (hAd.clm_apply hfp))
      (fun z hz => equation_fderiv hAp hfp he hz)
      (hf.fderiv_height hA hAp hfp hgp he (hg.of_le (Nat.le_add_left 1 n)))
      (hg.2.1.add (hn.clm (hA.fderiv.clm (.apply ℝ _ (1, 0))).neg hAd hfp)
        (hgp.fderiv isOpen_Ioi (1, 0)) (hAd.clm_apply hfp))
    refine ⟨hn, h₁, ?_⟩
    have hneg := isPeriodicOn_const (J := Ioi s₀) (-ContinuousLinearMap.id ℝ ℂ)
    have h₂ := ((h₁.add (hn.clm hA hAp hfp) hfd (hAp.clm_apply hfp)).add
      (hg.1.clm (hasDecay_const _) hneg hgp) (hfd.add (hAp.clm_apply hfp)) (hneg.clm_apply hgp)).clm
        (hasDecay_const (I • ContinuousLinearMap.id ℝ ℂ)) (isPeriodicOn_const _)
        ((hfd.add (hAp.clm_apply hfp)).add (hneg.clm_apply hgp))
    refine h₂.congr (s₀ := s₀) fun z hz => ?_
    change _ = I * (fderiv ℝ f z (1, 0) + A z (f z) + -g z)
    rw [← he z hz]
    linear_combination (fderiv ℝ f z (0, 1)) * I_mul_I

/-- **Decay with all derivatives** of solutions whose slices decay in the square mean. -/
theorem hasDecay_of_slice (hA : HasDecay 0 A) (hAp : IsPeriodicOn (Ioi s₀) A) (hg : HasDecay δ g)
    (hfp : IsPeriodicOn (Ioi s₀) f) (hgp : IsPeriodicOn (Ioi s₀) g)
    (he : ∀ z, s₀ < z.1 → fderiv ℝ f z (1, 0) + I * fderiv ℝ f z (0, 1) + A z (f z) = g z)
    (hf : (fun s => slice f s) =O[atTop] fun s => Real.exp (-δ * s)) : HasDecay δ f :=
  hasDecay_of_sliceDecay hfp fun n => SliceDecay.of_equation hA hAp n hfp hgp he hf
    (hg.sliceDecay hgp n)

end EmbeddedContact.Ends
