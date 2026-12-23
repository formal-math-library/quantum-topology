/-
The collar inequality for functions of finite weighted norm.
-/
import Canon.Lemmas.Analysis.NahmPole.CollarEstimate
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The collar inequality without compact support in the interior

A function on `t > 0` whose weighted square norm and that of its image are finite is cut off at
`t ≈ 1 / n`; the commutator with the cut-off is bounded by `t⁻¹` on the shrinking set `t ≤ 2 / n`
and tends to zero by dominated convergence.  The inequality follows, and with it the finiteness
of the weighted norms of the first derivatives.  For the formal adjoint this shows that square
integrable solutions lie in the weighted space of first order.

## Main results

* `NahmPole.PoleData.exists_collar_estimate_of_integrableOn`: the inequality.
-/

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace

noncomputable section

namespace NahmPole

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {ι : Type*} [Fintype ι]

/-- The cut-off that vanishes for `t ≤ 1 / (n + 1)` and is one for `2 / (n + 1) ≤ t`. -/
def poleCutoff (t : E →L[ℝ] ℝ) (n : ℕ) (x : E) : ℝ :=
  Real.smoothTransition ((n + 1) * t x - 1)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The cut-off is smooth. -/
theorem contDiff_poleCutoff (t : E →L[ℝ] ℝ) (n : ℕ) {k : ℕ∞} :
    ContDiff ℝ k (poleCutoff t n) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul t.contDiff).sub contDiff_const)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of the cut-off. -/
theorem fderiv_poleCutoff (t : E →L[ℝ] ℝ) (n : ℕ) (x w : E) :
    fderiv ℝ (poleCutoff t n) x w =
      deriv Real.smoothTransition ((n + 1) * t x - 1) * ((n + 1) * t w) := by
  have d : HasFDerivAt (fun y => ((n : ℝ) + 1) * t y - 1) (((n : ℝ) + 1) • t) x :=
    (t.hasFDerivAt.const_mul _).sub_const 1
  have d' := (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt
    (x := ((n : ℝ) + 1) * t x - 1)).hasDerivAt.comp_hasFDerivAt x d
  rw [show fderiv ℝ (poleCutoff t n) x = _ from d'.fderiv]
  simp

/-- The derivative of the smooth transition vanishes outside `(0, 1)` and is bounded. -/
theorem exists_bound_deriv_smoothTransition :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ s, |deriv Real.smoothTransition s| ≤ L) ∧
      ∀ s, s ≤ 0 ∨ 1 ≤ s → deriv Real.smoothTransition s = 0 := by
  have h0 : ∀ s, s ≤ 0 ∨ 1 ≤ s → deriv Real.smoothTransition s = 0 := by
    rintro s (h | h)
    · exact IsLocalMin.deriv_eq_zero (Eventually.of_forall fun r => by
        rw [Real.smoothTransition.zero_of_nonpos h]; exact Real.smoothTransition.nonneg r)
    · exact IsLocalMax.deriv_eq_zero (Eventually.of_forall fun r => by
        rw [Real.smoothTransition.one_of_one_le h]; exact Real.smoothTransition.le_one r)
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn
  refine ⟨max L 0, le_max_right _ _, fun s => ?_, h0⟩
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · exact (hL s hs).trans (le_max_left _ _)
  · rw [h0 s (by simp only [mem_Icc, not_and_or, not_le] at hs
                 exact hs.imp le_of_lt le_of_lt)]
    simp

namespace PoleData

variable {t : E →L[ℝ] ℝ} {e : E} {v : ι → E} {A : F →L[ℝ] F} {a : ι → E → F →L[ℝ] F}
  {G : ι → ι → E → ℝ} {m : ℝ}

/-- **The collar inequality for finite weighted norms.**  A twice continuously differentiable
function on `t > 0` with support in a compact set close to `t = 0`, whose weighted square norm and
that of a small perturbation `f` of its image are finite, has weighted square integrable first
derivatives, and all three are bounded by the norm of `f`. -/
theorem exists_collar_estimate_of_integrableOn (h : PoleData t e v A a G m) {K : Set E}
    (hK : IsCompact K) {c : ℝ} (hc : 0 < c)
    (hpos : ∀ x ∈ K, ∀ p : ι → F, c * ∑ i, ‖p i‖ ^ 2 ≤ ∑ i, ∑ j, G i j x * ⟪p i, p j⟫)
    {lam : ℝ} (hlam : |lam| < m) :
    ∃ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ u f : E → F,
      (∀ x, 0 < t x → ContDiffAt ℝ 2 u x) → tsupport u ⊆ K → (∀ x ∈ tsupport u, t x ≤ δ) →
      (∀ x, 0 < t x → ContinuousAt f x) → (∀ x ∉ tsupport u, f x = 0) →
      (∀ x, 0 < t x → ‖f x - poleSystem t e v A a u x‖ ≤ η * (t x)⁻¹ * ‖u x‖) →
      IntegrableOn (fun x => t x ^ (-2 * lam - 1) * ‖u x‖ ^ 2) {x | 0 < t x} μ →
      IntegrableOn (fun x => t x ^ (-2 * lam + 1) * ‖f x‖ ^ 2) {x | 0 < t x} μ →
        IntegrableOn (fun x => t x ^ (-2 * lam + 1) * (‖fderiv ℝ u x e‖ ^ 2 +
            ∑ i, ‖fderiv ℝ u x (v i)‖ ^ 2)) {x | 0 < t x} μ ∧
          (∫ x in {x | 0 < t x}, t x ^ (-2 * lam - 1) * ‖u x‖ ^ 2 ∂μ) +
              (∫ x in {x | 0 < t x}, t x ^ (-2 * lam + 1) * (‖fderiv ℝ u x e‖ ^ 2 +
                ∑ i, ‖fderiv ℝ u x (v i)‖ ^ 2) ∂μ) ≤
            C * ∫ x in {x | 0 < t x}, t x ^ (-2 * lam + 1) * ‖f x‖ ^ 2 ∂μ := by
  obtain ⟨δ, hδ, η, hη, C, hC, hest⟩ := h.exists_collar_estimate (μ := μ) hK hc hpos hlam
  obtain ⟨L, hL0, hL, hLz⟩ := exists_bound_deriv_smoothTransition
  refine ⟨δ, hδ, η, hη, 2 * C, by positivity, fun u f hu huK huδ hf hf0 hfu iN iQ => ?_⟩
  set S := {x : E | 0 < t x}
  have hSo : IsOpen S := isOpen_lt continuous_const t.continuous
  set N : E → ℝ := fun x => t x ^ (-2 * lam - 1) * ‖u x‖ ^ 2
  set Q : E → ℝ := fun x => t x ^ (-2 * lam + 1) * ‖f x‖ ^ 2
  set D : E → ℝ := fun x => t x ^ (-2 * lam + 1) * (‖fderiv ℝ u x e‖ ^ 2 +
    ∑ i, ‖fderiv ℝ u x (v i)‖ ^ 2)
  set χ := poleCutoff t with hχ
  set q : ℕ → E → ℝ := fun n x => fderiv ℝ (χ n) x e with hq
  set R : ℕ → E → ℝ := fun n x => t x ^ (-2 * lam + 1) * (q n x ^ 2 * ‖u x‖ ^ 2)
  set φ : ℕ → Set E := fun n => {x | 2 / ((n : ℝ) + 1) < t x}
  have hn1 : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  have hφS : ∀ n, φ n ⊆ S := fun n x hx =>
    lt_trans (show (0 : ℝ) < 2 / ((n : ℝ) + 1) by have := hn1 n; positivity) hx
  have hφo : ∀ n, IsOpen (φ n) := fun n => isOpen_lt continuous_const t.continuous
  have hone : ∀ n x, x ∈ φ n → χ n =ᶠ[𝓝 x] fun _ => 1 := fun n x hx => by
    filter_upwards [(hφo n).mem_nhds hx] with y hy
    exact Real.smoothTransition.one_of_one_le
      (by have := (div_lt_iff₀ (hn1 n)).1 hy; nlinarith)
  have hzero : ∀ n x, χ n x ≠ 0 → 1 / ((n : ℝ) + 1) < t x := fun n x hx => by
    rw [div_lt_iff₀ (hn1 n)]
    by_contra hle
    exact hx (Real.smoothTransition.zero_of_nonpos (by nlinarith [not_lt.1 hle]))
  have hqb : ∀ n x, 0 < t x → |q n x| ≤ 2 * L * (t x)⁻¹ := by
    intro n x hx
    simp only [hq, hχ, fderiv_poleCutoff, h.normal, mul_one]
    by_cases hs : 1 ≤ ((n : ℝ) + 1) * t x - 1
    · rw [hLz _ (Or.inr hs), zero_mul, abs_zero]; positivity
    · rw [abs_mul, abs_of_pos (hn1 n)]
      have h2 : (n : ℝ) + 1 ≤ 2 * (t x)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hx]; linarith [not_le.1 hs]
      calc _ ≤ L * (2 * (t x)⁻¹) := mul_le_mul (hL _) h2 (hn1 n).le hL0
        _ = _ := by ring
  have hqv : ∀ n i x, fderiv ℝ (χ n) x (v i) = 0 := fun n i x => by
    simp [hχ, fderiv_poleCutoff, h.tangential]
  have cu : ∀ x, 0 < t x → ContinuousAt u x := fun x hx => (hu x hx).continuousAt
  have cw : ∀ r : ℝ, ∀ x, 0 < t x → ContinuousAt (fun y => t y ^ r) x := fun r x hx =>
    (hasFDerivAt_weight t r hx).continuousAt
  have cq : ∀ n, Continuous (q n) := fun n =>
    ((contDiff_poleCutoff t n (k := 1)).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hRb : ∀ n x, 0 < t x → R n x ≤ (2 * L) ^ 2 * N x := by
    intro n x hx
    have e1 : t x ^ (-2 * lam - 1) = t x ^ (-2 * lam + 1) * (t x)⁻¹ ^ 2 := by
      rw [inv_pow, ← Real.rpow_natCast (t x) 2, ← div_eq_mul_inv, ← Real.rpow_sub hx]
      norm_num
      ring_nf
    have e2 : q n x ^ 2 ≤ (2 * L * (t x)⁻¹) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hqb n x hx) 2
    calc R n x ≤ t x ^ (-2 * lam + 1) * ((2 * L * (t x)⁻¹) ^ 2 * ‖u x‖ ^ 2) := by
          simp only [R]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e2 (sq_nonneg _))
            (Real.rpow_pos_of_pos hx _).le
      _ = _ := by simp only [N, e1]; ring
  have mR : ∀ n, AEStronglyMeasurable (R n) (μ.restrict S) := fun n =>
    (continuousOn_of_forall_continuousAt fun x hx => (cw _ x hx).mul
      (((cq n).continuousAt.pow 2).mul ((cu x hx).norm.pow 2))).aestronglyMeasurable
        hSo.measurableSet
  have hS_ae : ∀ᵐ x ∂μ.restrict S, 0 < t x := ae_restrict_mem hSo.measurableSet
  have hR0 : ∀ n x, 0 < t x → 0 ≤ R n x := fun n x hx =>
    mul_nonneg (Real.rpow_pos_of_pos hx _).le (by positivity)
  have iR : ∀ n, IntegrableOn (R n) S μ := fun n =>
    Integrable.mono' (iN.const_mul ((2 * L) ^ 2)) (mR n) (hS_ae.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hR0 n x hx)]; exact hRb n x hx)
  have hφ : ∀ x, 0 < t x → ∀ᶠ n : ℕ in atTop, x ∈ φ n := by
    intro x hx
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / t x)
    filter_upwards [eventually_ge_atTop k] with n hn
    show 2 / ((n : ℝ) + 1) < t x
    have : (k : ℝ) ≤ n := Nat.cast_le.2 hn
    rw [div_lt_iff₀ (hn1 n)]
    rw [div_lt_iff₀ hx] at hk
    nlinarith
  have hlim : Tendsto (fun n => ∫ x in S, R n x ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero E ℝ (μ := μ.restrict S)]
    refine tendsto_integral_of_dominated_convergence _ mR (iN.const_mul ((2 * L) ^ 2))
      (fun n => hS_ae.mono fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hR0 n x hx)]; exact hRb n x hx)
      (hS_ae.mono fun x hx => tendsto_nhds_of_eventually_eq ((hφ x hx).mono fun n hn => ?_))
    simp [R, hq, (hone n x hn).fderiv_eq]
  have step : ∀ k n, k ≤ n → IntegrableOn (fun x => N x + D x) (φ k) μ ∧
      ∫ x in φ k, N x + D x ∂μ ≤ 2 * C * (∫ x in S, Q x ∂μ) + 2 * C * ∫ x in S, R n x ∂μ := by
    intro k n hkn
    set U : E → F := fun x => χ n x • u x with hU
    set g : E → F := fun x => χ n x • f x + q n x • u x with hg
    have hUs : tsupport U ⊆ tsupport u := closure_mono fun x hx => by
      contrapose! hx; simp [hU, Function.notMem_support.1 hx]
    have hUt : ∀ x ∈ tsupport U, 0 < t x := fun x hx => by
      have : tsupport U ⊆ {y | 1 / ((n : ℝ) + 1) ≤ t y} := by
        refine closure_minimal (fun y hy => (hzero n y fun h0 => hy (by simp [hU, h0])).le) ?_
        exact isClosed_le continuous_const t.continuous
      exact lt_of_lt_of_le (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by have := hn1 n; positivity) (this hx)
    have hU2 : ContDiff ℝ 2 U := contDiff_iff_contDiffAt.2 fun x => by
      by_cases hx : 0 < t x
      · exact (contDiff_poleCutoff t n (k := 2)).contDiffAt.smul (hu x hx)
      · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt t.continuous continuous_const).mem_nhds
          (show t x < 1 / ((n : ℝ) + 1) by
            have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by have := hn1 n; positivity
            linarith [not_lt.1 hx])] with y hy
        simp [hU, not_imp_comm.1 (hzero n y) (not_lt.2 (le_of_lt hy))]
    have hgc : ∀ x, 0 < t x → ContinuousAt g x := fun x hx =>
      ((contDiff_poleCutoff t n (k := 1)).continuous.continuousAt.smul (hf x hx)).add
        ((cq n).continuousAt.smul (cu x hx))
    have hg0 : ∀ x ∉ tsupport U, g x = 0 := by
      intro x hx
      by_cases hxu : x ∈ tsupport u
      · have hχx : χ n x = 0 := by
          by_contra hne
          have hev : ∀ᶠ y in 𝓝 x, u y = 0 := by
            filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx,
              (contDiff_poleCutoff t n (k := 1)).continuous.continuousAt.eventually_ne hne]
              with y hy hy'
            exact (smul_eq_zero.1 hy).resolve_left hy'
          exact notMem_tsupport_iff_eventuallyEq.2 hev hxu
        have hq0 : q n x = 0 := by
          simp only [hq, hχ, fderiv_poleCutoff]
          rw [hLz _ (Or.inl ((Real.smoothTransition.zero_iff_nonpos).1 hχx)), zero_mul]
        simp [hg, hχx, hq0]
      · simp [hg, hf0 x hxu, image_eq_zero_of_notMem_tsupport hxu]
    have hgU : ∀ x ∈ tsupport U,
        ‖g x - poleSystem t e v A a U x‖ ≤ η * (t x)⁻¹ * ‖U x‖ := by
      intro x hx
      have hT := hUt x hx
      have d := fun w => congrArg (fun T => T w)
        (fderiv_fun_smul ((contDiff_poleCutoff t n (k := 1)).differentiable one_ne_zero x)
          ((hu x hT).differentiableAt two_ne_zero))
      have eP : poleSystem t e v A a U x = χ n x • poleSystem t e v A a u x + q n x • u x := by
        simp only [poleSystem, hU, hq]
        rw [show fderiv ℝ (fun y => χ n y • u y) x e = _ from d e]
        simp only [show ∀ i, fderiv ℝ (fun y => χ n y • u y) x (v i) = _ from fun i => d (v i)]
        simp [hqv, ← hχ, smul_add, Finset.smul_sum, smul_comm (t x)⁻¹]
        abel
      have : g x - poleSystem t e v A a U x = χ n x • (f x - poleSystem t e v A a u x) := by
        rw [eP, hg]; simp [smul_sub]
      rw [this, hU, norm_smul, norm_smul]
      calc _ ≤ ‖χ n x‖ * (η * (t x)⁻¹ * ‖u x‖) :=
            mul_le_mul_of_nonneg_left (hfu x hT) (norm_nonneg _)
        _ = _ := by ring
    have key := hest U hU2 (hUs.trans huK) hUt (fun x hx => huδ x (hUs hx)) g hgc hg0 hgU
    have hUcs : HasCompactSupport U :=
      HasCompactSupport.of_support_subset_isCompact hK
        ((subset_tsupport U).trans (hUs.trans huK))
    have dUc : ∀ w, Continuous fun x => fderiv ℝ U x w := fun w =>
      (hU2.continuous_fderiv two_ne_zero).clm_apply continuous_const
    set N' : E → ℝ := fun x => t x ^ (-2 * lam - 1) * ‖U x‖ ^ 2
    set De : E → ℝ := fun x => t x ^ (-2 * lam + 1) * ‖fderiv ℝ U x e‖ ^ 2
    set Dv : ι → E → ℝ := fun i x => t x ^ (-2 * lam + 1) * ‖fderiv ℝ U x (v i)‖ ^ 2
    set Q' : E → ℝ := fun x => t x ^ (-2 * lam + 1) * ‖g x‖ ^ 2
    have iN' : Integrable N' μ := integrable_of_support hUcs hUt
      (fun x hx => (cw _ x hx).mul (hU2.continuous.norm.pow 2).continuousAt)
      fun x hx => by simp [N', image_eq_zero_of_notMem_tsupport hx]
    have iDe : Integrable De μ := integrable_of_support hUcs hUt
      (fun x hx => (cw _ x hx).mul ((dUc e).norm.pow 2).continuousAt)
      fun x hx => by simp [De, fderiv_of_notMem_tsupport ℝ hx]
    have iDv : ∀ i, Integrable (Dv i) μ := fun i => integrable_of_support hUcs hUt
      (fun x hx => (cw _ x hx).mul ((dUc (v i)).norm.pow 2).continuousAt)
      fun x hx => by simp [Dv, fderiv_of_notMem_tsupport ℝ hx]
    have iQ' : Integrable Q' μ := integrable_of_support hUcs hUt
      (fun x hx => (cw _ x hx).mul ((hgc x hx).norm.pow 2)) fun x hx => by simp [Q', hg0 x hx]
    set T : E → ℝ := fun x => N' x + De x + ∑ i, Dv i x
    have iT : Integrable T μ := (iN'.add iDe).add (integrable_finsetSum _ fun i _ => iDv i)
    have eT : ∫ x, T x ∂μ = (∫ x, N' x ∂μ) + (∫ x, De x ∂μ) + ∑ i, ∫ x, Dv i x ∂μ := by
      simp only [T]
      rw [integral_add (f := fun x => N' x + De x) (iN'.add iDe)
        (integrable_finsetSum _ fun i _ => iDv i), integral_add iN' iDe,
        integral_finsetSum _ fun i _ => iDv i]
    have hT0 : ∀ x, 0 ≤ T x := fun x => by
      by_cases hx : x ∈ tsupport U
      · have := hUt x hx; positivity
      · simp [T, N', De, Dv, image_eq_zero_of_notMem_tsupport hx,
          fderiv_of_notMem_tsupport ℝ hx]
    have heq : EqOn (fun x => N x + D x) T (φ k) := by
      intro x hx
      have hxn : x ∈ φ n := lt_of_le_of_lt (by gcongr) (show 2 / ((k : ℝ) + 1) < t x from hx)
      have hev : U =ᶠ[𝓝 x] u := (hone n x hxn).mono fun y hy => by simp [hU, hy]
      simp only [N, D, T, N', De, Dv, hev.fderiv_eq, hev.eq_of_nhds, mul_add, Finset.mul_sum]
      ring
    have hφm : MeasurableSet (φ k) := (hφo k).measurableSet
    refine ⟨iT.integrableOn.congr_fun heq.symm hφm, ?_⟩
    have hQ' : ∀ x ∈ S, Q' x ≤ 2 * Q x + 2 * R n x := by
      intro x hx
      have hb : ‖g x‖ ≤ ‖f x‖ + |q n x| * ‖u x‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [norm_smul, Real.norm_eq_abs]))
        rw [norm_smul, Real.norm_eq_abs, hχ,
          show |poleCutoff t n x| = poleCutoff t n x from
            abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
      simp only [Q', Q, R]
      calc t x ^ (-2 * lam + 1) * ‖g x‖ ^ 2
          ≤ t x ^ (-2 * lam + 1) * (2 * ‖f x‖ ^ 2 + 2 * (|q n x| * ‖u x‖) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_)
              (Real.rpow_pos_of_pos hx _).le
            nlinarith [sq_nonneg (‖f x‖ - |q n x| * ‖u x‖)]
        _ = _ := by rw [mul_pow, sq_abs]; ring
    have eQ' : ∫ x, Q' x ∂μ = ∫ x in S, Q' x ∂μ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [Q', hg0 x fun hxs => hx (hUt x hxs)]).symm
    have hQi : ∫ x in S, Q' x ∂μ ≤ 2 * (∫ x in S, Q x ∂μ) + 2 * ∫ x in S, R n x ∂μ := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (iQ.const_mul 2) ((iR n).const_mul 2)]
      exact setIntegral_mono_on iQ'.integrableOn ((iQ.const_mul 2).add ((iR n).const_mul 2))
        hSo.measurableSet hQ'
    calc ∫ x in φ k, N x + D x ∂μ = ∫ x in φ k, T x ∂μ := setIntegral_congr_fun hφm heq
      _ ≤ ∫ x, T x ∂μ := setIntegral_le_integral iT (ae_of_all _ hT0)
      _ ≤ C * ∫ x, Q' x ∂μ := by rw [eT]; exact key
      _ ≤ _ := by rw [eQ']; nlinarith
  have hb : ∀ k, ∫ x in φ k, N x + D x ∂μ ≤ 2 * C * ∫ x in S, Q x ∂μ := fun k =>
    ge_of_tendsto (by simpa using (hlim.const_mul (2 * C)).const_add (2 * C * ∫ x in S, Q x ∂μ))
      ((eventually_ge_atTop k).mono fun n hn => (step k n hn).2)
  have hcov : AECover (μ.restrict S) atTop φ :=
    ⟨hS_ae.mono fun x hx => hφ x hx, fun n => (hφo n).measurableSet⟩
  have hrest : ∀ k, (μ.restrict S).restrict (φ k) = μ.restrict (φ k) := fun k =>
    Measure.restrict_restrict_of_subset (hφS k)
  have hfi : ∀ k, IntegrableOn (fun x => N x + D x) (φ k) (μ.restrict S) := fun k => by
    rw [IntegrableOn, hrest]; exact (step k k le_rfl).1
  have h0 : ∀ᵐ x ∂μ.restrict S, 0 ≤ N x + D x := hS_ae.mono fun x hx => by positivity
  have iND : IntegrableOn (fun x => N x + D x) S μ :=
    hcov.integrable_of_integral_bounded_of_nonneg_ae _ hfi h0
      (Eventually.of_forall fun k => by rw [hrest]; exact hb k)
  have iD : IntegrableOn D S μ :=
    (iND.sub iN).congr (ae_of_all _ fun x => by simp)
  refine ⟨iD, ?_⟩
  rw [← integral_add iN iD]
  refine le_of_tendsto (hcov.integral_tendsto_of_countably_generated iND)
    (Eventually.of_forall fun k => ?_)
  rw [hrest]
  exact hb k

end PoleData

end NahmPole
