/-
Linear differential equations in time whose coefficient decays with all derivatives.
-/
import Canon.Lemmas.Analysis.ExponentialSmoothDecay
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Linear equations with decaying coefficients

Let `k` solve `k' = -b k` in a Banach algebra, for times on a half line and parameters in an open
set, with `k` and its inverse bounded.  If `b` decays exponentially with all its derivatives, all
derivatives of `k` are bounded, and `k` tends to a smooth function of the parameters, with all
derivatives at the rate of `b`.

## Main results

* `SmoothDecay.hasDerivAt_fderiv_time`: differentials commute with the derivative in time.
* `SmoothDecay.decayBound_of_linear`: all derivatives of the solution are bounded.
* `SmoothDecay.exists_limit_of_linear`: the limit.
-/

open Set Filter
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace SmoothDecay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Set E}

section Time

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The differential of a smooth map, along the time. -/
theorem hasDerivAt_fderiv_time (hQ : IsOpen Q) {f f' : ℝ × E → V}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0 ×ˢ Q))
    (hd : ∀ t > 0, ∀ x ∈ Q, HasDerivAt (fun s => f (s, x)) (f' (t, x)) t) {t : ℝ} (ht : 0 < t)
    {x : E} (hx : x ∈ Q) :
    HasDerivAt (fun s => fderiv ℝ f (s, x)) (fderiv ℝ f' (t, x)) t := by
  have hU : IsOpen (Ioi (0 : ℝ) ×ˢ Q) := isOpen_Ioi.prod hQ
  have hn : Ioi (0 : ℝ) ×ˢ Q ∈ 𝓝 (t, x) := hU.mem_nhds ⟨ht, hx⟩
  have hline : ∀ s y, HasDerivAt (fun r : ℝ => (r, (y : E))) ((1 : ℝ), (0 : E)) s := fun s y =>
    (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
  have hdf : ContDiffOn ℝ ∞ (fderiv ℝ f) (Ioi 0 ×ˢ Q) := hf.fderiv_of_isOpen hU le_rfl
  have hdd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (t, x)) (t, x) :=
    ((hdf.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have e : f' =ᶠ[𝓝 (t, x)] fun p => fderiv ℝ f p (1, 0) := by
    filter_upwards [hn] with p hp
    exact (hd p.1 hp.1 p.2 hp.2).unique
      (((hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        p.1 (hline p.1 p.2))
  have h1 : fderiv ℝ f' (t, x) = fderiv ℝ (fderiv ℝ f) (t, x) (1, 0) := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [e.fderiv_eq]
    have h2 : HasFDerivAt (fun p => fderiv ℝ f p ((1 : ℝ), (0 : E)))
        ((ContinuousLinearMap.apply ℝ V ((1 : ℝ), (0 : E))).comp
          (fderiv ℝ (fderiv ℝ f) (t, x))) (t, x) :=
      (ContinuousLinearMap.apply ℝ V ((1 : ℝ), (0 : E))).hasFDerivAt.comp (t, x) hdd
    rw [h2.fderiv]
    exact ((hf.contDiffAt hn).isSymmSndFDerivAt (by
      simpa using (WithTop.coe_le_coe.2 le_top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ∞))).eq v (1, 0)
  rw [h1]
  exact hdd.comp_hasDerivAt t (hline t x)

end Time

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
  {k l b : ℝ × E → 𝔸} {r : ℝ}

/-- **Solutions of decaying linear equations are bounded with all derivatives.** -/
theorem decayBound_of_linear (hQ : IsOpen Q) (hk : ContDiffOn ℝ ∞ k (Ioi 0 ×ˢ Q))
    (hl : ContDiffOn ℝ ∞ l (Ioi 0 ×ˢ Q)) (hb : ContDiffOn ℝ ∞ b (Ioi 0 ×ˢ Q))
    (hkl : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Q, k p * l p = 1) (hlk : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Q, l p * k p = 1)
    {C : ℝ} (hk0 : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Q, ‖k p‖ ≤ C) (hl0 : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Q, ‖l p‖ ≤ C)
    (hkd : ∀ t > 0, ∀ x ∈ Q, HasDerivAt (fun s => k (s, x)) (-(b (t, x) * k (t, x))) t)
    (hld : ∀ t > 0, ∀ x ∈ Q, HasDerivAt (fun s => l (s, x)) (l (t, x) * b (t, x)) t)
    (hr : 0 < r) (h : ∀ m, DecayBound Q m r b) (m : ℕ) :
    ∀ j ≤ m, DecayBound Q j 0 k ∧ DecayBound Q j 0 l := by
  have hU : IsOpen (Ioi (0 : ℝ) ×ˢ Q) := isOpen_Ioi.prod hQ
  have hzero : ∀ f : ℝ × E → 𝔸, (∀ p ∈ Ioi (0 : ℝ) ×ˢ Q, ‖f p‖ ≤ C) → DecayBound Q 0 0 f :=
    fun f hf K hKQ _ => ⟨C, fun t ht x hx => by
      simpa using hf (t, x) ⟨one_pos.trans_le ht, hKQ hx⟩⟩
  induction m with
  | zero =>
    intro j hj
    obtain rfl := Nat.le_zero.1 hj
    exact ⟨hzero k hk0, hzero l hl0⟩
  | succ m ih =>
    intro j hj
    rcases Nat.lt_or_ge j (m + 1) with hlt | hge
    · exact ih j (Nat.lt_succ_iff.1 hlt)
    obtain rfl := le_antisymm hj hge
    let B₁ : 𝔸 →L[ℝ] (ℝ × E →L[ℝ] 𝔸) →L[ℝ] (ℝ × E →L[ℝ] 𝔸) :=
      (ContinuousLinearMap.compL ℝ (ℝ × E) 𝔸 𝔸).comp (ContinuousLinearMap.mul ℝ 𝔸)
    let B₂ : 𝔸 →L[ℝ] (ℝ × E →L[ℝ] 𝔸) →L[ℝ] (ℝ × E →L[ℝ] 𝔸) :=
      (ContinuousLinearMap.compL ℝ (ℝ × E) 𝔸 𝔸).comp (ContinuousLinearMap.mul ℝ 𝔸).flip
    have e₁ : ∀ a L v, B₁ a L v = a * L v := fun _ _ _ => rfl
    have e₂ : ∀ a L v, B₂ a L v = L v * a := fun _ _ _ => rfl
    have dk := hk.fderiv_of_isOpen hU (m := ∞) le_rfl
    have db := hb.fderiv_of_isOpen hU (m := ∞) le_rfl
    have dl := hl.fderiv_of_isOpen hU (m := ∞) le_rfl
    have hdb : ∀ i, DecayBound Q i r (fderiv ℝ b) := fun i K hKQ hK => by
      obtain ⟨c, hc⟩ := h (i + 1) K hKQ hK
      exact ⟨c, fun t ht x hx => norm_iteratedFDeriv_fderiv.trans_le (hc t ht x hx)⟩
    -- the logarithmic differential of the solution
    set W : ℝ × E → (ℝ × E →L[ℝ] 𝔸) := fun p => B₁ (l p) (fderiv ℝ k p) with hW
    have hWs : ContDiffOn ℝ ∞ W (Ioi 0 ×ˢ Q) :=
      (B₁.contDiff.comp_contDiffOn hl).clm_apply dk
    set W' : ℝ × E → (ℝ × E →L[ℝ] 𝔸) := fun p => B₁ (-l p) (B₂ (k p) (fderiv ℝ b p)) with hW'
    have hWd : ∀ t > 0, ∀ x ∈ Q, HasDerivAt (fun s => W (s, x)) (W' (t, x)) t := by
      intro t ht x hx
      have hn : Ioi (0 : ℝ) ×ˢ Q ∈ 𝓝 (t, x) := hU.mem_nhds ⟨ht, hx⟩
      have h1 := hasDerivAt_fderiv_time hQ hk (f' := fun p => -(b p * k p)) hkd ht hx
      have h2 := (B₁.hasFDerivAt.comp_hasDerivAt t (hld t ht x hx)).clm_apply h1
      refine h2.congr_deriv ?_
      have hbd := ((hb.contDiffAt hn).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasFDerivAt
      have hkd' := ((hk.contDiffAt hn).differentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasFDerivAt
      have e : fderiv ℝ (fun p => -(b p * k p)) (t, x) = _ := (hbd.mul' hkd').neg.fderiv
      rw [e]
      refine ContinuousLinearMap.ext fun v => ?_
      simp [hW', e₁, e₂, mul_assoc]
    have hW'b : ∀ i ≤ m, DecayBound Q i r W' := fun i hi => by
      refine DecayBound.bilinear hQ B₁ hl.neg ((B₂.contDiff.comp_contDiffOn hk).clm_apply db)
        (fun i' hi' => ?_) fun i' hi' => DecayBound.bilinear hQ B₂ hk db
          (fun i'' hi'' => (ih i'' ((hi''.trans hi').trans hi)).1) fun i'' _ => hdb i''
      exact ((ih i' (hi'.trans hi)).2.clm_comp hQ hl (-ContinuousLinearMap.id ℝ 𝔸)).congr hQ
        fun p _ => rfl
    have hWb : ∀ i ≤ m, DecayBound Q i 0 W := fun i hi =>
      decayBound_zero_of_timeDeriv hQ hWs hWd hr (hW'b i hi)
    constructor
    · refine DecayBound.of_fderiv ((DecayBound.bilinear hQ B₁ hk hWs (fun i hi => (ih i hi).1)
        hWb).congr hQ fun p hp => ContinuousLinearMap.ext fun v => ?_)
      simp [hW, e₁, ← mul_assoc, hkl p hp]
    · refine DecayBound.of_fderiv ((DecayBound.bilinear hQ B₂ hl.neg hWs (fun i hi => ?_)
        hWb).congr hQ fun p hp => ContinuousLinearMap.ext fun v => ?_)
      · exact ((ih i hi).2.clm_comp hQ hl (-ContinuousLinearMap.id ℝ 𝔸)).congr hQ fun p _ => rfl
      · have hn : Ioi (0 : ℝ) ×ˢ Q ∈ 𝓝 p := hU.mem_nhds hp
        have h1 := ((hl.contDiffAt hn).differentiableAt
          (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasFDerivAt
        have h2 := ((hk.contDiffAt hn).differentiableAt
          (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasFDerivAt
        have h3 : HasFDerivAt (fun p => l p * k p) (0 : ℝ × E →L[ℝ] 𝔸) p :=
          (hasFDerivAt_const (1 : 𝔸) p).congr_of_eventuallyEq (by
            filter_upwards [hn] with q hq using hlk q hq)
        have h4 := congrArg (fun L : ℝ × E →L[ℝ] 𝔸 => L v * l p) ((h1.mul' h2).unique h3)
        simp only [add_apply, smul_apply, smul_eq_mul, op_smul_eq_mul, zero_apply, zero_mul,
          add_mul, mul_assoc, hkl p hp, mul_one] at h4
        simpa [hW, e₁, e₂, mul_assoc] using eq_neg_of_add_eq_zero_right h4

/-- **The limit of a decaying linear equation**: it is smooth, and all derivatives tend to it at the
rate of the coefficient. -/
theorem exists_limit_of_linear [FiniteDimensional ℝ E] (hQ : IsOpen Q)
    (hk : ContDiffOn ℝ ∞ k (Ioi 0 ×ˢ Q))
    (hl : ContDiffOn ℝ ∞ l (Ioi 0 ×ˢ Q)) (hb : ContDiffOn ℝ ∞ b (Ioi 0 ×ˢ Q))
    (hkl : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Q, k p * l p = 1) (hlk : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Q, l p * k p = 1)
    {C : ℝ} (hk0 : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Q, ‖k p‖ ≤ C) (hl0 : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Q, ‖l p‖ ≤ C)
    (hkd : ∀ t > 0, ∀ x ∈ Q, HasDerivAt (fun s => k (s, x)) (-(b (t, x) * k (t, x))) t)
    (hld : ∀ t > 0, ∀ x ∈ Q, HasDerivAt (fun s => l (s, x)) (l (t, x) * b (t, x)) t)
    (hr : 0 < r) (h : ∀ m, DecayBound Q m r b) :
    ∃ e : E → 𝔸, ContDiffOn ℝ ∞ e Q ∧ ∀ m, DecayBound Q m r fun p => k p - e p.2 := by
  have hk' := fun m => (decayBound_of_linear hQ hk hl hb hkl hlk hk0 hl0 hkd hld hr h m m le_rfl).1
  refine exists_limit hQ hk (f' := fun p => -(b p * k p)) hkd hr fun m => ?_
  refine (DecayBound.bilinear hQ (-(ContinuousLinearMap.mul ℝ 𝔸).flip) hk hb (fun i _ => hk' i)
    fun i _ => h i).congr hQ fun p _ => ?_
  simp

end SmoothDecay

end
