/-
Sums, products, derivatives and compositions of functions that decay exponentially.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Functions that decay exponentially with all derivatives

The functions of height and angle that decay exponentially with all derivatives are closed under
sums, products and derivatives.  With the rate zero these are the functions all of whose derivatives
are bounded at large heights.

## Main results

* `EmbeddedContact.Ends.HasDecay.bilin`: products; the rates add.
* `EmbeddedContact.Ends.HasDecay.exists_sub_const`, `EmbeddedContact.Ends.HasDecay.of_fderiv`: from
  the derivative to the function.
* `EmbeddedContact.Ends.HasDecay.comp`: compositions.
* `EmbeddedContact.Ends.HasDecay.ringInverse`: inverses.
-/

open Filter Topology Asymptotics Set
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {δ δ' : ℝ} {f f' : ℝ × ℝ → F}
  {g : ℝ × ℝ → G}

theorem eventually_lt_fst (s₀ : ℝ) : ∀ᶠ z : ℝ × ℝ in comap Prod.fst atTop, s₀ < z.1 :=
  tendsto_comap.eventually (eventually_gt_atTop s₀)

theorem isOpen_lt_fst (s₀ : ℝ) : IsOpen {z : ℝ × ℝ | s₀ < z.1} :=
  isOpen_lt continuous_const continuous_fst

theorem lt_fst_subset {s₀ s₁ : ℝ} (h : s₀ ≤ s₁) : {z : ℝ × ℝ | s₁ < z.1} ⊆ {z | s₀ < z.1} :=
  fun _ hz => h.trans_lt hz

/-- Properties that hold far out hold near each point far out. -/
theorem eventually_eventually_nhds {p : ℝ × ℝ → Prop} (h : ∀ᶠ z in comap Prod.fst atTop, p z) :
    ∀ᶠ z in comap Prod.fst atTop, ∀ᶠ y in 𝓝 z, p y := by
  obtain ⟨s₀, hs⟩ := eventually_atTop.1 (eventually_comap.1 h)
  filter_upwards [eventually_lt_fst s₀] with z hz
  filter_upwards [(isOpen_lt_fst s₀).mem_nhds hz] with y hy using hs y.1 (le_of_lt hy) y rfl

/-- A smaller rate is a larger bound. -/
theorem isBigO_exp (h : δ' ≤ δ) : (fun z : ℝ × ℝ => Real.exp (-δ * z.1)) =O[comap Prod.fst atTop]
    fun z => Real.exp (-δ' * z.1) := by
  refine .of_bound 1 ((eventually_lt_fst 0).mono fun z hz => ?_)
  rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.2 (by nlinarith)

theorem HasDecay.eventually_contDiffAt (h : HasDecay δ f) :
    ∀ᶠ z in comap Prod.fst atTop, ContDiffAt ℝ ∞ f z := by
  obtain ⟨s₀, hs⟩ := h.exists_contDiffOn
  exact (eventually_lt_fst s₀).mono fun z hz => hs.contDiffAt ((isOpen_lt_fst s₀).mem_nhds hz)

theorem HasDecay.isBigO_zero (h : HasDecay δ f) :
    f =O[comap Prod.fst atTop] fun z => Real.exp (-δ * z.1) :=
  isBigO_norm_left.1 ((h.isBigO 0).norm_left.congr_left fun _ => norm_iteratedFDeriv_zero)

/-- A function that decays tends to zero. -/
theorem HasDecay.tendsto (h : HasDecay δ f) (hδ : 0 < δ) :
    Tendsto f (comap Prod.fst atTop) (𝓝 0) :=
  h.isBigO_zero.trans_tendsto (Real.tendsto_exp_atBot.comp
    (tendsto_comap.const_mul_atTop_of_neg (neg_lt_zero.2 hδ)))

protected theorem HasDecay.mono (h : HasDecay δ f) (hδ : δ' ≤ δ) : HasDecay δ' f :=
  ⟨h.exists_contDiffOn, fun n => (h.isBigO n).trans (isBigO_exp hδ)⟩

/-- Equality far out suffices. -/
protected theorem HasDecay.congr (h : HasDecay δ f) (hf : f' =ᶠ[comap Prod.fst atTop] f) :
    HasDecay δ f' := by
  obtain ⟨s₀, hs⟩ := h.exists_contDiffOn
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (eventually_comap.1 hf)
  refine ⟨⟨max s₀ s₁, (hs.mono (lt_fst_subset (le_max_left _ _))).congr fun z hz =>
    hs₁ z.1 (lt_fst_subset (le_max_right _ _) hz).le z rfl⟩, fun n => (h.isBigO n).congr' ?_ .rfl⟩
  filter_upwards [eventually_eventually_nhds hf] with z hz
  exact ((show f' =ᶠ[𝓝 z] f from hz).iteratedFDeriv ℝ n).self_of_nhds.symm

/-- Constants have the rate zero. -/
theorem hasDecay_const (c : F) : HasDecay 0 fun _ : ℝ × ℝ => c := by
  refine ⟨⟨0, contDiffOn_const⟩, fun n => ?_⟩
  simp only [neg_zero, zero_mul, Real.exp_zero]
  refine .of_bound ‖c‖ (.of_forall fun z => ?_)
  rw [norm_one, mul_one]
  obtain rfl | hn := eq_or_ne n 0
  · rw [norm_iteratedFDeriv_zero]
  · simp [iteratedFDeriv_const_of_ne hn]

protected theorem HasDecay.add (h : HasDecay δ f) (h' : HasDecay δ f') :
    HasDecay δ fun z => f z + f' z := by
  obtain ⟨s₀, hs⟩ := h.exists_contDiffOn
  obtain ⟨s₁, hs₁⟩ := h'.exists_contDiffOn
  refine ⟨⟨max s₀ s₁, (hs.mono (lt_fst_subset (le_max_left _ _))).add
    (hs₁.mono (lt_fst_subset (le_max_right _ _)))⟩,
    fun n => ((h.isBigO n).add (h'.isBigO n)).congr' ?_ .rfl⟩
  filter_upwards [h.eventually_contDiffAt, h'.eventually_contDiffAt] with z hz hz'
  exact (fun_iteratedFDeriv_add_apply (hz.of_le (by exact_mod_cast le_top))
    (hz'.of_le (by exact_mod_cast le_top))).symm

/-- The image under a continuous linear map. -/
theorem HasDecay.clm (h : HasDecay δ f) (L : F →L[ℝ] G) : HasDecay δ fun z => L (f z) := by
  obtain ⟨s₀, hs⟩ := h.exists_contDiffOn
  refine ⟨⟨s₀, L.contDiff.comp_contDiffOn hs⟩, fun n => .trans (.of_bound ‖L‖ ?_) (h.isBigO n)⟩
  filter_upwards [h.eventually_contDiffAt] with z hz
  exact L.norm_iteratedFDeriv_comp_left hz (by exact_mod_cast le_top)

protected theorem HasDecay.neg (h : HasDecay δ f) : HasDecay δ fun z => -f z :=
  h.clm (-ContinuousLinearMap.id ℝ F)

protected theorem HasDecay.sub (h : HasDecay δ f) (h' : HasDecay δ f') :
    HasDecay δ fun z => f z - f' z := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

protected theorem HasDecay.prodMk (h : HasDecay δ f) (h' : HasDecay δ g) :
    HasDecay δ fun z => (f z, g z) :=
  ((h.clm (.inl ℝ F G)).add (h'.clm (.inr ℝ F G))).congr (.of_forall fun z => by simp)

/-- Bounds for the derivatives of a product up to a given order. -/
theorem isBigO_iteratedFDeriv_bilin (B : E →L[ℝ] F →L[ℝ] G) {f : ℝ × ℝ → E} {g : ℝ × ℝ → F} {n : ℕ}
    {s₀ : ℝ} (hf : ContDiffOn ℝ ∞ f {z | s₀ < z.1}) (hg : ContDiffOn ℝ ∞ g {z | s₀ < z.1})
    (hf' : ∀ i ≤ n, iteratedFDeriv ℝ i f =O[comap Prod.fst atTop] fun z => Real.exp (-δ * z.1))
    (hg' : ∀ i ≤ n, iteratedFDeriv ℝ i g =O[comap Prod.fst atTop] fun z => Real.exp (-δ' * z.1)) :
    iteratedFDeriv ℝ n (fun z => B (f z) (g z)) =O[comap Prod.fst atTop]
      fun z => Real.exp (-(δ + δ') * z.1) := by
  have h1 : (fun z => ‖B‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
      ‖iteratedFDeriv ℝ i f z‖ * ‖iteratedFDeriv ℝ (n - i) g z‖) =O[comap Prod.fst atTop]
        fun z => Real.exp (-(δ + δ') * z.1) := by
    refine (IsBigO.fun_sum fun i hi => ?_).const_mul_left _
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    refine (((hf' i hi').norm_left.const_mul_left _).mul (hg' (n - i) (n.sub_le i)).norm_left).congr
      (fun z => rfl) fun z => ?_
    rw [← Real.exp_add]
    ring_nf
  refine .trans (.of_bound 1 ?_) h1
  filter_upwards [eventually_lt_fst s₀] with z hz
  have h2 := B.norm_iteratedFDerivWithin_le_of_bilinear hf hg (isOpen_lt_fst s₀).uniqueDiffOn hz
    (n := n) (by exact_mod_cast le_top)
  simp only [iteratedFDerivWithin_of_isOpen _ (isOpen_lt_fst s₀) hz] at h2
  rw [one_mul]
  exact h2.trans (le_abs_self _)

/-- **Products**: the rates add. -/
theorem HasDecay.bilin {f : ℝ × ℝ → E} {g : ℝ × ℝ → F} (h : HasDecay δ f) (h' : HasDecay δ' g)
    (B : E →L[ℝ] F →L[ℝ] G) : HasDecay (δ + δ') fun z => B (f z) (g z) := by
  obtain ⟨s₀, hs⟩ := h.exists_contDiffOn
  obtain ⟨s₁, hs₁⟩ := h'.exists_contDiffOn
  replace hs := hs.mono (lt_fst_subset (le_max_left s₀ s₁))
  replace hs₁ := hs₁.mono (lt_fst_subset (le_max_right s₀ s₁))
  exact ⟨⟨_, B.isBoundedBilinearMap.contDiff.comp_contDiffOn (hs.prodMk hs₁)⟩, fun n =>
    isBigO_iteratedFDeriv_bilin B hs hs₁ (fun i _ => h.isBigO i) fun i _ => h'.isBigO i⟩

/-- The derivative has the same rate. -/
protected theorem HasDecay.fderiv (h : HasDecay δ f) : HasDecay δ (fderiv ℝ f) := by
  obtain ⟨s₀, hs⟩ := h.exists_contDiffOn
  refine ⟨⟨s₀, hs.fderiv_of_isOpen (isOpen_lt_fst s₀) (by simp)⟩, fun n => isBigO_norm_left.1 ?_⟩
  exact (h.isBigO (n + 1)).norm_left.congr_left fun z => norm_iteratedFDeriv_fderiv.symm

/-- A function whose derivative decays has a limit, which it approaches at the same rate. -/
theorem HasDecay.exists_sub_const [CompleteSpace F] (hδ : 0 < δ) {s₀ : ℝ}
    (hf : ContDiffOn ℝ ∞ f {z | s₀ < z.1}) (h : HasDecay δ (fderiv ℝ f)) :
    ∃ c, HasDecay δ fun z => f z - c := by
  obtain ⟨C, hC⟩ := (h.isBigO 0).bound
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (eventually_comap.1 (hC.and (eventually_lt_fst s₀)))
  have hb (z : ℝ × ℝ) (hz : s₁ ≤ z.1) : ‖fderiv ℝ f z‖ ≤ C * Real.exp (-δ * z.1) := by
    have h1 := (hs₁ z.1 hz z rfl).1
    rwa [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
  have hd (z : ℝ × ℝ) (hz : s₁ ≤ z.1) : DifferentiableAt ℝ f z :=
    (hf.contDiffAt ((isOpen_lt_fst s₀).mem_nhds (hs₁ z.1 hz z rfl).2)).differentiableAt (by simp)
  have hC0 : 0 ≤ C := by
    have h1 := (norm_nonneg _).trans (hb (s₁, 0) le_rfl)
    exact nonneg_of_mul_nonneg_left h1 (Real.exp_pos _)
  have key {s : ℝ} (hs : s₁ ≤ s) {z z' : ℝ × ℝ} (hz : s ≤ z.1) (hz' : s ≤ z'.1) :
      ‖f z' - f z‖ ≤ C * Real.exp (-δ * s) * ‖z' - z‖ := by
    refine ((convex_Ici s).is_linear_preimage ⟨fun _ _ => rfl, fun _ _ => rfl⟩ :
      Convex ℝ (Prod.fst ⁻¹' Ici s)).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => hd y (hs.trans hy)) (fun y hy => (hb y (hs.trans hy)).trans ?_) hz hz'
    have hy' : s ≤ y.1 := hy
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hC0
  have hr : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hexp (s : ℝ) (k : ℕ) : Real.exp (-δ * (s + k)) = Real.exp (-δ * s) * Real.exp (-δ) ^ k := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    ring_nf
  have hs (s : ℝ) (k : ℕ) : s ≤ s + k := le_add_of_nonneg_right k.cast_nonneg
  have hstep (z : ℝ × ℝ) (hz : s₁ ≤ z.1) (k : ℕ) :
      dist (f (z.1 + k, z.2)) (f (z.1 + (k + 1 : ℕ), z.2)) ≤
        C * Real.exp (-δ * z.1) * Real.exp (-δ) ^ k := by
    have h1 := key (hz.trans (hs z.1 k)) (z := (z.1 + k, z.2)) (z' := (z.1 + (k + 1 : ℕ), z.2))
      le_rfl (by simp)
    have h2 : (z.1 + (k + 1 : ℕ), z.2) - (z.1 + k, z.2) = (1, 0) := by
      ext <;> simp
    rwa [h2, Prod.norm_mk, norm_one, norm_zero, max_eq_left zero_le_one, mul_one, hexp, ← mul_assoc,
      ← dist_eq_norm, dist_comm] at h1
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ hr (hstep (s₁, 0) le_rfl))
  have hlim (z : ℝ × ℝ) (hz : s₁ ≤ z.1) : Tendsto (fun k : ℕ => f (z.1 + k, z.2)) atTop (𝓝 c) := by
    refine hc.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun k => ?_)
      (((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hr).const_mul
        (C * Real.exp (-δ * s₁) * ‖z - (s₁, 0)‖)).trans_eq (by rw [mul_zero])))
    have h1 := key (hs s₁ k) (z := (s₁ + k, 0)) (z' := (z.1 + k, z.2)) le_rfl (by simpa using hz)
    have h2 : (z.1 + k, z.2) - (s₁ + k, 0) = z - (s₁, 0) := by
      ext <;> simp
    rw [h2, hexp, ← dist_eq_norm, dist_comm] at h1
    exact h1.trans_eq (by ring)
  refine ⟨c, ⟨s₀, hf.sub contDiffOn_const⟩, fun n => ?_⟩
  cases n with
  | zero =>
    refine .of_bound (C / (1 - Real.exp (-δ))) ?_
    filter_upwards [eventually_lt_fst s₁] with z hz
    have h1 := dist_le_of_le_geometric_of_tendsto₀ _ _ hr (hstep z hz.le) (hlim z hz.le)
    rw [Nat.cast_zero, add_zero, dist_eq_norm] at h1
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact h1.trans_eq (by ring)
  | succ n =>
    have h1 : fderiv ℝ (fun z => f z - c) = fderiv ℝ f := funext fun z => fderiv_sub_const c
    refine isBigO_norm_left.1 ((h.isBigO n).norm_left.congr_left fun z => ?_)
    rw [← norm_iteratedFDeriv_fderiv, h1]

/-- A function that tends to zero decays if its derivative does. -/
theorem HasDecay.of_fderiv [CompleteSpace F] (hδ : 0 < δ) {s₀ : ℝ}
    (hf : ContDiffOn ℝ ∞ f {z | s₀ < z.1}) (h : HasDecay δ (fderiv ℝ f))
    (h0 : Tendsto f (comap Prod.fst atTop) (𝓝 0)) : HasDecay δ f := by
  obtain ⟨c, hc⟩ := h.exists_sub_const hδ hf
  have h1 : Tendsto (fun z => f z - c) (comap Prod.fst atTop) (𝓝 (0 - c)) := h0.sub_const c
  have h2 : c = 0 := by simpa using tendsto_nhds_unique (hc.tendsto hδ) h1
  simpa [h2] using hc

/-- Exponential functions of the height. -/
theorem hasDecay_exp (μ : ℝ) : HasDecay (-μ) fun z => Real.exp (μ * z.1) := by
  have hs : ContDiff ℝ ∞ fun z : ℝ × ℝ => Real.exp (μ * z.1) := by fun_prop
  refine ⟨⟨0, hs.contDiffOn⟩, fun n => ?_⟩
  rw [neg_neg]
  induction n with
  | zero =>
    exact .of_bound 1 (.of_forall fun z => by rw [norm_iteratedFDeriv_zero, one_mul])
  | succ n ih =>
    let L : ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ := .toSpanSingleton ℝ (μ • .fst ℝ ℝ ℝ)
    have h1 : fderiv ℝ (fun z : ℝ × ℝ => Real.exp (μ * z.1)) = L ∘ fun z => Real.exp (μ * z.1) := by
      funext z
      exact (hasFDerivAt_fst.const_mul μ).exp.fderiv
    refine .trans (.of_bound ‖L‖ (.of_forall fun z => ?_)) ih
    rw [← norm_iteratedFDeriv_fderiv, h1]
    exact L.norm_iteratedFDeriv_comp_left hs.contDiffAt (by exact_mod_cast le_top)

/-- Smooth functions of the angle of period one are bounded with all derivatives. -/
theorem hasDecay_of_periodic {f : ℝ → F} (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f 1) :
    HasDecay 0 fun z => f z.2 := by
  refine ⟨⟨0, (hf.comp contDiff_snd).contDiffOn⟩, fun n => ?_⟩
  have hn : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have hp' : Function.Periodic (iteratedFDeriv ℝ n f) 1 := fun t => by
    rw [← iteratedFDeriv_comp_add_right, funext hp]
  obtain ⟨C, hC⟩ := (hp'.isBounded_of_continuous one_ne_zero
    (hf.continuous_iteratedFDeriv hn)).exists_norm_le
  refine .of_bound C (.of_forall fun z => ?_)
  rw [neg_zero, zero_mul, Real.exp_zero, norm_one, mul_one]
  have h1 := (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDeriv_comp_right hf z hn
  refine (congrArg norm h1).trans_le ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _
    _).trans ?_)
  refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
    fun _ _ => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_)).trans (hC _ ⟨_, rfl⟩)
  simpa using norm_snd_le x

theorem isBigO_iteratedFDeriv_succ {D : ℝ × ℝ → ℝ × ℝ →L[ℝ] F} {g : ℝ × ℝ → ℝ} {n : ℕ}
    (hD : fderiv ℝ f =ᶠ[comap Prod.fst atTop] D)
    (h : iteratedFDeriv ℝ n D =O[comap Prod.fst atTop] g) :
    iteratedFDeriv ℝ (n + 1) f =O[comap Prod.fst atTop] g := by
  refine isBigO_norm_left.1 (h.norm_left.congr' ?_ .rfl)
  filter_upwards [eventually_eventually_nhds hD] with z hz
  rw [← norm_iteratedFDeriv_fderiv,
    ((show fderiv ℝ f =ᶠ[𝓝 z] D from hz).iteratedFDeriv ℝ n).self_of_nhds]

theorem HasDecay.exists_contDiffOn_comp (h : HasDecay δ f) {ψ : ℝ × ℝ → ℝ × ℝ} {s₁ : ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ {z | s₁ < z.1})
    (hlim : Tendsto ψ (comap Prod.fst atTop) (comap Prod.fst atTop)) :
    ∃ s₂, ContDiffOn ℝ ∞ (fun z => f (ψ z)) {z | s₂ < z.1} := by
  obtain ⟨s₀, hs⟩ := h.exists_contDiffOn
  obtain ⟨s₂, hs₂⟩ := eventually_atTop.1 (eventually_comap.1
    (hlim.eventually (eventually_lt_fst s₀)))
  exact ⟨max s₁ s₂, hs.comp (hψ.mono (lt_fst_subset (le_max_left _ _))) fun z hz =>
    hs₂ z.1 (lt_fst_subset (le_max_right _ _) hz).le z rfl⟩

theorem HasDecay.isBigO_iteratedFDeriv_comp {ψ : ℝ × ℝ → ℝ × ℝ} {s₁ M : ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ {z | s₁ < z.1}) (hψ' : HasDecay 0 (fderiv ℝ ψ))
    (hlim : Tendsto ψ (comap Prod.fst atTop) (comap Prod.fst atTop))
    (hM : ∀ᶠ z in comap Prod.fst atTop, |(ψ z).1 - z.1| ≤ M) (n : ℕ) (h : HasDecay δ f) :
    iteratedFDeriv ℝ n (fun z => f (ψ z)) =O[comap Prod.fst atTop]
      fun z => Real.exp (-δ * z.1) := by
  induction n using Nat.strong_induction_on generalizing F with
  | _ n ih =>
    cases n with
    | zero =>
      refine isBigO_norm_left.1 ((IsBigO.trans (h.isBigO_zero.comp_tendsto hlim)
        ?_).norm_left.congr_left fun _ => norm_iteratedFDeriv_zero.symm)
      refine .of_bound (Real.exp (|δ| * M)) (hM.mono fun z hz => ?_)
      rw [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 := (neg_le_abs (δ * ((ψ z).1 - z.1))).trans_eq (abs_mul _ _)
      nlinarith [mul_le_mul_of_nonneg_left hz (abs_nonneg δ)]
    | succ n =>
      obtain ⟨s₂, hs₂⟩ := h.fderiv.exists_contDiffOn_comp hψ hlim
      obtain ⟨s₃, hs₃⟩ := hψ'.exists_contDiffOn
      have h1 := isBigO_iteratedFDeriv_bilin (.compL ℝ (ℝ × ℝ) (ℝ × ℝ) F)
        (hs₂.mono (lt_fst_subset (le_max_left s₂ s₃)))
        (hs₃.mono (lt_fst_subset (le_max_right s₂ s₃)))
        (fun i hi => ih i (Nat.lt_succ_of_le hi) h.fderiv) fun i (_ : i ≤ n) => hψ'.isBigO i
      rw [add_zero] at h1
      refine isBigO_iteratedFDeriv_succ ?_ h1
      filter_upwards [hlim.eventually h.eventually_contDiffAt, eventually_lt_fst s₁] with z h2 h3
      exact fderiv_comp z (h2.differentiableAt (by simp))
        ((hψ.contDiffAt ((isOpen_lt_fst s₁).mem_nhds h3)).differentiableAt (by simp))

/-- **Compositions** with a map at bounded distance from the identity. -/
protected theorem HasDecay.comp (h : HasDecay δ f) {ψ : ℝ × ℝ → ℝ × ℝ}
    (hψ : HasDecay 0 fun z => ψ z - z) : HasDecay δ fun z => f (ψ z) := by
  obtain ⟨M, hM⟩ := hψ.isBigO_zero.bound
  simp only [neg_zero, zero_mul, Real.exp_zero, norm_one, mul_one] at hM
  have hM' : ∀ᶠ z in comap Prod.fst atTop, |(ψ z).1 - z.1| ≤ M := hM.mono fun z hz =>
    (norm_fst_le (ψ z - z)).trans hz
  have hlim : Tendsto ψ (comap Prod.fst atTop) (comap Prod.fst atTop) := by
    refine tendsto_comap_iff.2 (tendsto_atTop_mono' _ (hM'.mono fun z hz => ?_)
      (tendsto_atTop_add_const_right _ (-M) tendsto_comap))
    have := (abs_le.1 hz).1
    simp only [Function.comp_apply]
    linarith
  obtain ⟨s₁, hs₁⟩ := hψ.exists_contDiffOn
  have hψs : ContDiffOn ℝ ∞ ψ {z | s₁ < z.1} :=
    (hs₁.add contDiffOn_id).congr fun z _ => (sub_add_cancel (ψ z) z).symm
  have hψ' : HasDecay 0 (fderiv ℝ ψ) := by
    refine (hψ.fderiv.add (hasDecay_const (.id ℝ (ℝ × ℝ)))).congr ?_
    filter_upwards [eventually_lt_fst s₁] with z hz
    have h1 := (hs₁.contDiffAt ((isOpen_lt_fst s₁).mem_nhds hz)).differentiableAt (by simp)
    have h2 := h1.hasFDerivAt.add (hasFDerivAt_id z)
    rw [← h2.fderiv]
    exact congrArg (fderiv ℝ · z) (funext fun z => (sub_add_cancel (ψ z) z).symm)
  exact ⟨h.exists_contDiffOn_comp hψs hlim, fun n =>
    isBigO_iteratedFDeriv_comp hψs hψ' hlim hM' n h⟩

/-- **Inverses** of functions with values in a normed algebra that tend to one. -/
theorem HasDecay.ringInverse {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    {A : ℝ × ℝ → R} (hδ : 0 < δ) (h : HasDecay δ fun z => A z - 1) :
    HasDecay δ fun z => Ring.inverse (A z) - 1 := by
  obtain ⟨s₀, hs⟩ := h.exists_contDiffOn
  have hA : ContDiffOn ℝ ∞ A {z | s₀ < z.1} :=
    (hs.add contDiffOn_const).congr fun z _ => (sub_add_cancel (A z) 1).symm
  have hA1 : Tendsto A (comap Prod.fst atTop) (𝓝 1) := by
    simpa using (h.tendsto hδ).add_const 1
  have hu : ∀ᶠ z in comap Prod.fst atTop, IsUnit (A z) :=
    hA1.eventually (Units.isOpen.mem_nhds isUnit_one)
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (eventually_comap.1 (hu.and (eventually_lt_fst s₀)))
  have hB : ContDiffOn ℝ ∞ (fun z => Ring.inverse (A z)) {z | s₁ < z.1} := fun z hz => by
    obtain ⟨⟨u, hu⟩, hz'⟩ := hs₁ z.1 (le_of_lt hz) z rfl
    have h1 := contDiffAt_ringInverse ℝ (n := ∞) u
    rw [hu] at h1
    exact (h1.comp z (hA.contDiffAt ((isOpen_lt_fst s₀).mem_nhds hz'))).contDiffWithinAt
  have hD : fderiv ℝ (fun z => Ring.inverse (A z)) =ᶠ[comap Prod.fst atTop] fun z =>
      (-ContinuousLinearMap.mulLeftRight ℝ R (Ring.inverse (A z)) (Ring.inverse (A z))).comp
        (fderiv ℝ A z) := by
    filter_upwards [hu, eventually_lt_fst s₀] with z ⟨u, hu⟩ hz
    have h1 := hasFDerivAt_ringInverse (𝕜 := ℝ) u
    rw [← Ring.inverse_unit, hu] at h1
    exact (h1.comp z ((hA.contDiffAt ((isOpen_lt_fst s₀).mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt).fderiv
  have hB0 : HasDecay 0 fun z => Ring.inverse (A z) := by
    refine ⟨⟨s₁, hB⟩, fun n => ?_⟩
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero =>
        have h1 := (NormedRing.inverse_continuousAt (1 : Rˣ)).tendsto.comp hA1
        simp only [neg_zero, zero_mul, Real.exp_zero]
        exact isBigO_norm_left.1 ((h1.isBigO_one ℝ).norm_left.congr_left
          fun _ => norm_iteratedFDeriv_zero.symm)
      | succ n =>
        have h1 : HasDecay 0 (fderiv ℝ A) := (h.fderiv.mono hδ.le).congr (.of_forall fun z =>
          (fderiv_sub_const _).symm)
        obtain ⟨s₂, hs₂⟩ := h1.exists_contDiffOn
        have h2 := isBigO_iteratedFDeriv_bilin (n := n) (.compL ℝ (ℝ × ℝ) R R)
          (((-ContinuousLinearMap.mulLeftRight ℝ R).isBoundedBilinearMap.contDiff.comp_contDiffOn
            (hB.prodMk hB)).mono (lt_fst_subset (le_max_left s₁ s₂)))
          (hs₂.mono (lt_fst_subset (le_max_right s₁ s₂)))
          (fun i hi => isBigO_iteratedFDeriv_bilin _ hB hB
            (fun j hj => ih j (Nat.lt_succ_of_le (hj.trans hi))) fun j hj =>
              ih j (Nat.lt_succ_of_le (hj.trans hi))) fun i _ => h1.isBigO i
        simp only [add_zero] at h2
        exact isBigO_iteratedFDeriv_succ hD h2
  have h1 := (hB0.bilin h (.mul ℝ R)).neg
  rw [zero_add] at h1
  refine h1.congr (hu.mono fun z hz => ?_)
  beta_reduce
  rw [ContinuousLinearMap.mul_apply', mul_sub, Ring.inverse_mul_cancel _ hz, mul_one, neg_sub]

end EmbeddedContact.Ends
