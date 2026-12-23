/-
The a priori estimate of the Cauchy-Riemann operator on the strip with moving totally real frames.
-/
import Canon.FloerAnalysis.SobolevStrip
import Canon.Lemmas.FloerAnalysis.LP.WeakMultiplier
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# From the half plane to the strip

Suppose that `‖(∂ₛv, ∂ₜv)‖_q ≤ C ‖∂ₛv + i ∂ₜv‖_q` holds on the half plane `0 ≤ s` for weakly
differentiable maps, continuous up to the edge, whose edge values lie in a set `R` of real
vectors.  Then on the strip `[0, 1] × ℝ`, for maps that two frames `N 0`, `N 1`, commuting with
`i`, carry into `R` on the two edges, the weak partial derivatives are bounded by the perturbed
operator and the map.

## Main results

* `FloerAnalysis.LP.strip_estimate`: the estimate for `∂/∂s + i ∂/∂t`.
* `FloerAnalysis.LP.strip_estimate_perturbed`: the estimate for `∂/∂s + J ∂/∂t + A`, with `J`
  near `i` and `A` bounded.
* `FloerAnalysis.LP.stripBoundarySpace_estimate`: the same for the Sobolev space with boundary
  conditions.
-/

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace FloerAnalysis.LP

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A pointwise bound by two functions gives the bound of the norms. -/
theorem eLpNorm_le_add_of_norm_le {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    {f : α → E} {g₁ : α → F} {g₂ : α → G} {c₁ c₂ : ℝ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hg₁ : AEStronglyMeasurable g₁ μ) (hg₂ : AEStronglyMeasurable g₂ μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ c₁ * ‖g₁ x‖ + c₂ * ‖g₂ x‖) :
    eLpNorm f q μ ≤ ‖c₁‖ₑ * eLpNorm g₁ q μ + ‖c₂‖ₑ * eLpNorm g₂ q μ := by
  refine (eLpNorm_mono_ae_real (g := (c₁ • fun x => ‖g₁ x‖) + c₂ • fun x => ‖g₂ x‖)
    (h.mono fun x hx => by simpa using hx)).trans ?_
  refine (eLpNorm_add_le (hg₁.norm.const_smul c₁) (hg₂.norm.const_smul c₂) hq).trans ?_
  rw [eLpNorm_const_smul, eLpNorm_const_smul, eLpNorm_norm, eLpNorm_norm]

/-- A cutoff that is `1` up to `1/2` and `0` from `3/4` on, with bounded derivative. -/
theorem exists_edge_cutoff :
    ∃ (χ : ℝ → ℝ) (c : ℝ), ContDiff ℝ ∞ χ ∧ (∀ s, s ≤ 1 / 2 → χ s = 1) ∧
      (∀ s, 3 / 4 ≤ s → χ s = 0) ∧ ∀ s, |χ s| ≤ c ∧ |deriv χ s| ≤ c := by
  have hχ : ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition (3 - 4 * s) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  set χ : ℝ → ℝ := fun s => Real.smoothTransition (3 - 4 * s) with hdef
  have hsupp : HasCompactSupport (deriv χ) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 0) (b := 1))
      fun s hs => ?_
    by_contra hn
    rcases not_and_or.1 hn with h | h
    · refine hs ((Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)) ?_).trans (deriv_const _ _))
      filter_upwards [Iio_mem_nhds (not_le.1 h)] with y hy
      exact Real.smoothTransition.one_of_one_le (by linarith [mem_Iio.1 hy])
    · refine hs ((Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) ?_).trans (deriv_const _ _))
      filter_upwards [Ioi_mem_nhds (not_le.1 h)] with y hy
      exact Real.smoothTransition.zero_of_nonpos (by linarith [mem_Ioi.1 hy])
  obtain ⟨c, hc⟩ :=
    ((hχ.of_le (by simp)).continuous_deriv le_rfl).bounded_above_of_compact_support hsupp
  refine ⟨χ, max c 1, hχ, fun s hs => Real.smoothTransition.one_of_one_le (by linarith),
    fun s hs => Real.smoothTransition.zero_of_nonpos (by linarith), fun s => ⟨?_, ?_⟩⟩
  · refine le_trans ?_ (le_max_right c 1)
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · exact (hc s).trans (le_max_left c 1)

/-- The Cauchy-Riemann expression of a product with a cutoff `a` in a frame `L`: here `a'`, `L'`
stand for the derivatives and `y`, `ys`, `yt` for the map and its partial derivatives. -/
theorem norm_dbar_cutoff_frame_le {a a' c b : ℝ} {L L' : V →L[ℝ] V}
    (hcomm : ∀ v, L (Complex.I • v) = Complex.I • L v) (ha : |a| ≤ c) (ha' : |a'| ≤ c)
    (hL : ‖L‖ ≤ b) (hL' : ‖L'‖ ≤ b) (y ys yt : V) :
    ‖(a • L ys + a' • L y) + Complex.I • (a • L yt + a • L' y)‖ ≤
      c * b * ‖ys + Complex.I • yt‖ + 2 * (c * b) * ‖y‖ := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans ha
  rw [smul_add, smul_comm Complex.I a, smul_comm Complex.I a, ← hcomm,
    show a • L ys + a' • L y + (a • L (Complex.I • yt) + a • Complex.I • L' y) =
      a • L (ys + Complex.I • yt) + (a' • L y + a • Complex.I • L' y) by
      rw [map_add, smul_add]; abel]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans ?_))
  · rw [norm_smul, Real.norm_eq_abs, mul_assoc c]
    gcongr
    exact L.le_of_opNorm_le hL _
  · rw [two_mul, add_mul]
    gcongr ?_ + ?_
    · rw [norm_smul, Real.norm_eq_abs, mul_assoc c]
      gcongr
      exact L.le_of_opNorm_le hL _
    · rw [norm_smul, norm_smul, Complex.norm_I, one_mul, Real.norm_eq_abs, mul_assoc c]
      gcongr
      exact L'.le_of_opNorm_le hL' _

/-- A cutoff times the partial derivatives is bounded by those of the product with the cutoff in
a frame `L` with inverse `M`, and by the map. -/
theorem norm_cutoff_smul_le {a a' c b : ℝ} {L L' M : V →L[ℝ] V} (hML : ∀ v, M (L v) = v)
    (ha : |a| ≤ c) (ha' : |a'| ≤ c) (hL : ‖L‖ ≤ b) (hL' : ‖L'‖ ≤ b) (hM : ‖M‖ ≤ b)
    (y ys yt : V) :
    ‖a • (ys, yt)‖ ≤ b * ‖(a • L ys + a' • L y, a • L yt + a • L' y)‖ + c * b * b * ‖y‖ := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hM
  have hc0 : 0 ≤ c := (abs_nonneg _).trans ha
  have key : ∀ (z e : V), ‖e‖ ≤ c * b * ‖y‖ →
      ‖a • z‖ ≤ b * ‖a • L z + e‖ + c * b * b * ‖y‖ := by
    intro z e he
    calc ‖a • z‖ = ‖M (a • L z)‖ := by rw [map_smul, hML]
      _ ≤ b * ‖a • L z‖ := M.le_of_opNorm_le hM _
      _ = b * ‖(a • L z + e) - e‖ := by rw [add_sub_cancel_right]
      _ ≤ b * (‖a • L z + e‖ + c * b * ‖y‖) := by
        gcongr; exact (norm_sub_le _ _).trans (add_le_add le_rfl he)
      _ = _ := by ring
  rw [Prod.smul_mk, Prod.norm_def]
  refine max_le ((key ys (a' • L y) ?_).trans ?_) ((key yt (a • L' y) ?_).trans ?_)
  · rw [norm_smul, Real.norm_eq_abs, mul_assoc c]
    gcongr
    exact L.le_of_opNorm_le hL _
  · gcongr
    exact norm_fst_le (a • L ys + a' • L y, a • L yt + a • L' y)
  · rw [norm_smul, Real.norm_eq_abs, mul_assoc c]
    gcongr
    exact L'.le_of_opNorm_le hL' _
  · gcongr
    exact norm_snd_le (a • L ys + a' • L y, a • L yt + a • L' y)

variable [FiniteDimensional ℝ V] [CompleteSpace V]

/-- The estimate near the edge `s = 0`: the partial derivatives times a cutoff that is `1` there
and `0` beyond `3/4`. -/
theorem edge_estimate {R : Set V} {q : ℝ≥0∞} (hq : 1 ≤ q) {C : ℝ≥0}
    (hhalf : ∀ v v₁ v₂ : ℝ × ℝ → V, ContinuousOn v (Ici 0 ×ˢ univ) →
      MemLp v q (volume.restrict (Ici 0 ×ˢ univ)) → MemLp v₁ q (volume.restrict (Ici 0 ×ˢ univ)) →
      MemLp v₂ q (volume.restrict (Ici 0 ×ˢ univ)) →
      HasWeakPartial (Ici 0 ×ˢ univ) (1, 0) v v₁ → HasWeakPartial (Ici 0 ×ˢ univ) (0, 1) v v₂ →
      (∀ t, v (0, t) ∈ R) →
      eLpNorm (fun x => (v₁ x, v₂ x)) q (volume.restrict (Ici 0 ×ˢ univ)) ≤
        C * eLpNorm (fun x => v₁ x + Complex.I • v₂ x) q (volume.restrict (Ici 0 ×ˢ univ)))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ0 : χ 0 = 1) (hχ1 : ∀ s, 3 / 4 ≤ s → χ s = 0)
    {c b : ℝ} (hc : ∀ s, |χ s| ≤ c ∧ |deriv χ s| ≤ c) {N M : ℝ → V →L[ℝ] V}
    (hN : ContDiff ℝ ∞ N) (hcomm : ∀ t v, N t (Complex.I • v) = Complex.I • N t v)
    (hMN : ∀ t v, M t (N t v) = v) (hM : ∀ t, ‖M t‖ ≤ b)
    (hb : ∀ t, ‖N t‖ ≤ b ∧ ‖deriv N t‖ ≤ b) :
    ∃ K : ℝ≥0, ∀ u us ut : ℝ × ℝ → V, ContinuousOn u (Icc 0 1 ×ˢ univ) →
      MemLp u q (volume.restrict (Icc 0 1 ×ˢ univ)) →
      MemLp us q (volume.restrict (Icc 0 1 ×ˢ univ)) →
      MemLp ut q (volume.restrict (Icc 0 1 ×ˢ univ)) →
      HasWeakPartial (Icc 0 1 ×ˢ univ) (1, 0) u us →
      HasWeakPartial (Icc 0 1 ×ˢ univ) (0, 1) u ut → (∀ t, N t (u (0, t)) ∈ R) →
      eLpNorm (fun p => χ p.1 • (us p, ut p)) q (volume.restrict (Icc 0 1 ×ˢ univ)) ≤
        K * (eLpNorm (fun p => us p + Complex.I • ut p) q (volume.restrict (Icc 0 1 ×ˢ univ)) +
          eLpNorm u q (volume.restrict (Icc 0 1 ×ˢ univ))) := by
  refine ⟨‖b‖₊ * (C * (‖c * b‖₊ + ‖2 * (c * b)‖₊)) + ‖c * b * b‖₊,
    fun u us ut hu hmu hmus hmut hus hut hubc => ?_⟩
  set S : Set (ℝ × ℝ) := Icc 0 1 ×ˢ univ with hS
  set H : Set (ℝ × ℝ) := Ici 0 ×ˢ univ
  have hmS : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  have hmH : MeasurableSet H := measurableSet_Ici.prod MeasurableSet.univ
  have hSH : S ⊆ H := prod_mono Icc_subset_Ici_self subset_rfl
  set K : Set (ℝ × ℝ) := {p | p.1 ≤ 3 / 4}
  set Φ : ℝ × ℝ → V →L[ℝ] V := fun p => χ p.1 • N p.2
  have hΦ : ContDiff ℝ ∞ Φ := (hχ.comp contDiff_fst).smul (hN.comp contDiff_snd)
  have hΦK : ∀ p ∉ K, Φ p = 0 := fun p hp => by simp [Φ, hχ1 p.1 (not_le.1 hp).le]
  have hKU : K ∩ interior H ⊆ interior S := fun p hp => by
    simp only [H, K, hS, interior_prod_eq, interior_Ici, interior_Icc, interior_univ,
      mem_inter_iff, mem_prod, mem_Ioi, mem_Ioo, mem_ofPred_eq, mem_univ, and_true] at hp ⊢
    exact ⟨hp.2, by linarith [hp.1]⟩
  have hΦd : ∀ p : ℝ × ℝ, fderiv ℝ Φ p =
      χ p.1 • ((ContinuousLinearMap.toSpanSingleton ℝ (deriv N p.2)).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) +
        (deriv χ p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (N p.2) := fun p =>
    ((((hχ.differentiable (by simp) p.1).hasDerivAt).comp_hasFDerivAt p
      (hasFDerivAt_fst (p := p))).smul
      (((hN.differentiable (by simp) p.2).hasDerivAt.hasFDerivAt).comp p
        (hasFDerivAt_snd (p := p)))).fderiv
  set w : ℝ × ℝ → V := fun p => Φ p (u p)
  set ws : ℝ × ℝ → V := fun p => χ p.1 • N p.2 (us p) + deriv χ p.1 • N p.2 (u p)
  set wt : ℝ × ℝ → V := fun p => χ p.1 • N p.2 (ut p) + χ p.1 • deriv N p.2 (u p)
  have hws : HasWeakPartial H (1, 0) w ws := by
    refine (hasWeakPartial_clm_apply hmH hSH (isClosed_le continuous_fst continuous_const) hKU
      hΦ hΦK (hmu.locallyIntegrable hq) hus).congr .rfl (.of_eq (funext fun p => ?_))
    simp [ws, Φ, hΦd]
  have hwt : HasWeakPartial H (0, 1) w wt := by
    refine (hasWeakPartial_clm_apply hmH hSH (isClosed_le continuous_fst continuous_const) hKU
      hΦ hΦK (hmu.locallyIntegrable hq) hut).congr .rfl (.of_eq (funext fun p => ?_))
    simp [wt, Φ, hΦd]
  have happ : ∀ {L : ℝ × ℝ → V →L[ℝ] V} {f : ℝ × ℝ → V}, Continuous L →
      AEStronglyMeasurable f (volume.restrict S) →
      AEStronglyMeasurable (fun p => L p (f p)) (volume.restrict S) := fun hL hf =>
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hL.aestronglyMeasurable.prodMk hf)
  have hNc : Continuous fun p : ℝ × ℝ => N p.2 := hN.continuous.comp continuous_snd
  have hN'c : Continuous fun p : ℝ × ℝ => deriv N p.2 :=
    ((hN.of_le (by simp)).continuous_deriv le_rfl).comp continuous_snd
  have hχc : Continuous fun p : ℝ × ℝ => χ p.1 := hχ.continuous.comp continuous_fst
  have hχ'c : Continuous fun p : ℝ × ℝ => deriv χ p.1 :=
    ((hχ.of_le (by simp)).continuous_deriv le_rfl).comp continuous_fst
  have hsm : ∀ {a : ℝ × ℝ → ℝ} {L : ℝ × ℝ → V →L[ℝ] V} {f : ℝ × ℝ → V}, Continuous a →
      Continuous L → (∀ p, |a p| ≤ c) → (∀ p, ‖L p‖ ≤ b) →
      MemLp f q (volume.restrict S) →
      MemLp (fun p => a p • L p (f p)) q (volume.restrict S) := by
    intro a L f ha hL hac hLb hf
    refine hf.of_le_mul (c := c * b) (ha.aestronglyMeasurable.smul (happ hL hf.1))
      (.of_forall fun p => ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul (hac p) ((L p).le_of_opNorm_le (hLb p) _) (norm_nonneg _)
      ((abs_nonneg _).trans (hac p))
  have hwS : MemLp w q (volume.restrict S) := by
    simpa [w, Φ] using hsm hχc hNc (fun p => (hc p.1).1) (fun p => (hb p.2).1) hmu
  have hwsS : MemLp ws q (volume.restrict S) :=
    (hsm hχc hNc (fun p => (hc p.1).1) (fun p => (hb p.2).1) hmus).add
      (hsm hχ'c hNc (fun p => (hc p.1).2) (fun p => (hb p.2).1) hmu)
  have hwtS : MemLp wt q (volume.restrict S) :=
    (hsm hχc hNc (fun p => (hc p.1).1) (fun p => (hb p.2).1) hmut).add
      (hsm hχc hN'c (fun p => (hc p.1).1) (fun p => (hb p.2).2) hmu)
  have hout : ∀ p ∈ H, p ∉ S → 1 < p.1 := fun p hp hp' => by
    simp only [H, hS, mem_prod, mem_Ici, mem_Icc, mem_univ, and_true, not_and,
      not_le] at hp hp'
    exact hp' hp
  have hzero : ∀ p : ℝ × ℝ, 3 / 4 < p.1 → w p = 0 ∧ ws p = 0 ∧ wt p = 0 := fun p hp => by
    have hd : deriv χ p.1 = 0 := (Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ))
      (by filter_upwards [Ioi_mem_nhds hp] with y hy using hχ1 y (le_of_lt hy))).trans
      (deriv_const _ _)
    simp [w, Φ, ws, wt, hχ1 p.1 hp.le, hd]
  have hext : ∀ {E : Type _} [NormedAddCommGroup E] {f : ℝ × ℝ → E},
      (∀ p : ℝ × ℝ, 3 / 4 < p.1 → f p = 0) → f =ᵐ[volume.restrict H] S.indicator f := by
    intro E _ f hf
    filter_upwards [ae_restrict_mem hmH] with p hp
    by_cases h : p ∈ S
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hf p (by linarith [hout p hp h])]
  have hres : (volume.restrict H).restrict S = volume.restrict S := by
    rw [Measure.restrict_restrict hmS, inter_eq_left.2 hSH]
  have hmem : ∀ {f : ℝ × ℝ → V}, (∀ p : ℝ × ℝ, 3 / 4 < p.1 → f p = 0) →
      MemLp f q (volume.restrict S) → MemLp f q (volume.restrict H) := fun hf h =>
    ((memLp_indicator_iff_restrict hmS).2 (hres.symm ▸ h)).ae_eq (hext hf).symm
  have hnorm : ∀ {E : Type _} [NormedAddCommGroup E] {f : ℝ × ℝ → E},
      (∀ p : ℝ × ℝ, 3 / 4 < p.1 → f p = 0) →
      eLpNorm f q (volume.restrict H) = eLpNorm f q (volume.restrict S) := fun hf => by
    rw [eLpNorm_congr_ae (hext hf), eLpNorm_indicator_eq_eLpNorm_restrict hmS, hres]
  have hwc : ContinuousOn w H := by
    refine ContinuousOn.mono ?_ (fun p (hp : p ∈ H) => show p ∈ S ∪ {p | 3 / 4 ≤ p.1} from ?_)
    · exact ContinuousOn.union_of_isClosed (hΦ.continuous.continuousOn.clm_apply hu)
        ((continuousOn_const (c := (0 : V))).congr
          fun (p : ℝ × ℝ) (hp : 3 / 4 ≤ p.1) => by simp [w, Φ, hχ1 p.1 hp])
        (isClosed_Icc.prod isClosed_univ) (isClosed_le continuous_const continuous_fst)
    · by_cases h : p ∈ S
      · exact .inl h
      · exact .inr (show 3 / 4 ≤ p.1 by linarith [hout p hp h])
  have hmain := hhalf w ws wt hwc (hmem (fun p hp => (hzero p hp).1) hwS)
    (hmem (fun p hp => (hzero p hp).2.1) hwsS) (hmem (fun p hp => (hzero p hp).2.2) hwtS) hws hwt
    fun t => by simpa [w, Φ, hχ0] using hubc t
  rw [hnorm fun p hp => by simp [(hzero p hp).2.1, (hzero p hp).2.2],
    hnorm fun p hp => by simp [(hzero p hp).2.1, (hzero p hp).2.2]] at hmain
  have hIut : AEStronglyMeasurable (fun p => us p + Complex.I • ut p) (volume.restrict S) :=
    hmus.1.add (hmut.1.const_smul Complex.I)
  have hdw : eLpNorm (fun p => (ws p, wt p)) q (volume.restrict S) ≤ C *
      (‖c * b‖ₑ * eLpNorm (fun p => us p + Complex.I • ut p) q (volume.restrict S) +
        ‖2 * (c * b)‖ₑ * eLpNorm u q (volume.restrict S)) :=
    hmain.trans (mul_le_mul_right (eLpNorm_le_add_of_norm_le hq hIut hmu.1 (.of_forall fun p =>
      norm_dbar_cutoff_frame_le (hcomm p.2) (hc p.1).1 (hc p.1).2 (hb p.2).1 (hb p.2).2
        (u p) (us p) (ut p))) _)
  calc eLpNorm (fun p => χ p.1 • (us p, ut p)) q (volume.restrict S)
      ≤ ‖b‖ₑ * eLpNorm (fun p => (ws p, wt p)) q (volume.restrict S) +
          ‖c * b * b‖ₑ * eLpNorm u q (volume.restrict S) :=
        eLpNorm_le_add_of_norm_le hq (hwsS.1.prodMk hwtS.1) hmu.1 (.of_forall fun p =>
          norm_cutoff_smul_le (hMN p.2) (hc p.1).1 (hc p.1).2 (hb p.2).1 (hb p.2).2 (hM p.2)
            (u p) (us p) (ut p))
    _ ≤ _ := by
        generalize eLpNorm (fun p => us p + Complex.I • ut p) q (volume.restrict S) = X
          at hdw ⊢
        generalize eLpNorm u q (volume.restrict S) = Y at hdw ⊢
        generalize eLpNorm (fun p => (ws p, wt p)) q (volume.restrict S) = Z at hdw ⊢
        refine (add_le_add (mul_le_mul_right hdw _) le_rfl).trans ?_
        simp only [enorm_eq_nnnorm, ENNReal.coe_add, ENNReal.coe_mul]
        calc _ ≤ (‖b‖₊ : ℝ≥0∞) * (C * ((‖c * b‖₊ : ℝ≥0∞) * (X + Y) +
              (‖2 * (c * b)‖₊ : ℝ≥0∞) * (X + Y))) + (‖c * b * b‖₊ : ℝ≥0∞) * (X + Y) := by
              gcongr <;> simp
          _ = _ := by ring

/-- **The a priori estimate on the strip** for `∂/∂s + i ∂/∂t`: two frames `N j` carry the
boundary values at `s = j` into `R`, commute with `i` and are bounded with their derivatives and
their inverses `M j`. -/
theorem strip_estimate {R : Set V} {q : ℝ≥0∞} (hq : 1 ≤ q) {C : ℝ≥0}
    (hhalf : ∀ v v₁ v₂ : ℝ × ℝ → V, ContinuousOn v (Ici 0 ×ˢ univ) →
      MemLp v q (volume.restrict (Ici 0 ×ˢ univ)) → MemLp v₁ q (volume.restrict (Ici 0 ×ˢ univ)) →
      MemLp v₂ q (volume.restrict (Ici 0 ×ˢ univ)) →
      HasWeakPartial (Ici 0 ×ˢ univ) (1, 0) v v₁ → HasWeakPartial (Ici 0 ×ˢ univ) (0, 1) v v₂ →
      (∀ t, v (0, t) ∈ R) →
      eLpNorm (fun x => (v₁ x, v₂ x)) q (volume.restrict (Ici 0 ×ˢ univ)) ≤
        C * eLpNorm (fun x => v₁ x + Complex.I • v₂ x) q (volume.restrict (Ici 0 ×ˢ univ)))
    {N M : Fin 2 → ℝ → V →L[ℝ] V} {b : ℝ} (hN : ∀ j, ContDiff ℝ ∞ (N j))
    (hcomm : ∀ j t v, N j t (Complex.I • v) = Complex.I • N j t v)
    (hMN : ∀ j t v, M j t (N j t v) = v)
    (hb : ∀ j t, ‖N j t‖ ≤ b ∧ ‖deriv (N j) t‖ ≤ b ∧ ‖M j t‖ ≤ b) :
    ∃ K : ℝ≥0, ∀ u us ut : ℝ × ℝ → V, ContinuousOn u (Icc 0 1 ×ˢ univ) →
      MemLp u q (volume.restrict (Icc 0 1 ×ˢ univ)) →
      MemLp us q (volume.restrict (Icc 0 1 ×ˢ univ)) →
      MemLp ut q (volume.restrict (Icc 0 1 ×ˢ univ)) →
      HasWeakPartial (Icc 0 1 ×ˢ univ) (1, 0) u us →
      HasWeakPartial (Icc 0 1 ×ˢ univ) (0, 1) u ut →
      (∀ t, N 0 t (u (0, t)) ∈ R ∧ N 1 t (u (1, t)) ∈ R) →
      eLpNorm (fun p => (us p, ut p)) q (volume.restrict (Icc 0 1 ×ˢ univ)) ≤
        K * (eLpNorm (fun p => us p + Complex.I • ut p) q (volume.restrict (Icc 0 1 ×ˢ univ)) +
          eLpNorm u q (volume.restrict (Icc 0 1 ×ˢ univ))) := by
  obtain ⟨χ, c, hχ, hone, hzero, hc⟩ := exists_edge_cutoff
  obtain ⟨K₀, hK₀⟩ := edge_estimate hq hhalf hχ (hone 0 (by norm_num)) hzero hc (hN 0) (hcomm 0)
    (hMN 0) (fun t => (hb 0 t).2.2) (fun t => ⟨(hb 0 t).1, (hb 0 t).2.1⟩)
  obtain ⟨K₁, hK₁⟩ := edge_estimate hq hhalf hχ (hone 0 (by norm_num)) hzero hc
    (N := fun t => N 1 (-t)) (M := fun t => M 1 (-t)) ((hN 1).comp contDiff_neg)
    (fun t => hcomm 1 (-t)) (fun t => hMN 1 (-t)) (fun t => (hb 1 (-t)).2.2)
    (fun t => ⟨(hb 1 (-t)).1, by rw [deriv_comp_neg, norm_neg]; exact (hb 1 (-t)).2.1⟩)
  refine ⟨K₀ + K₁, fun u us ut hu hmu hmus hmut hus hut hubc => ?_⟩
  set S : Set (ℝ × ℝ) := Icc 0 1 ×ˢ univ with hS
  set μ := volume.restrict S
  set σ : ℝ × ℝ → ℝ × ℝ := fun p => (1, 0) - p
  have hσ : MeasurePreserving σ μ μ := measurePreserving_strip_turn
  have hσS : MapsTo σ S S := fun p hp => by simpa [σ, hS, and_comm] using hp
  have hT : ∀ {E : Type _} [NormedAddCommGroup E] {f : ℝ × ℝ → E}, AEStronglyMeasurable f μ →
      eLpNorm (fun p => f (σ p)) q μ = eLpNorm f q μ :=
    fun hf => eLpNorm_comp_measurePreserving hf hσ
  have h0 := hK₀ u us ut hu hmu hmus hmut hus hut fun t => (hubc t).1
  have h1 := hK₁ (fun p => u (σ p)) (fun p => -us (σ p)) (fun p => -ut (σ p))
    (hu.comp (continuous_const.sub continuous_id).continuousOn hσS)
    (hmu.comp_measurePreserving hσ) (hmus.comp_measurePreserving hσ).neg
    (hmut.comp_measurePreserving hσ).neg
    (hasWeakPartial_strip_turn hus) (hasWeakPartial_strip_turn hut)
    fun t => by simpa [σ] using (hubc (-t)).2
  rw [hT hmu.1, show (fun p => -us (σ p) + Complex.I • -ut (σ p)) =
      -(fun p => us (σ p) + Complex.I • ut (σ p)) by
        ext p; simp only [Pi.neg_apply, smul_neg, neg_add],
    eLpNorm_neg] at h1
  have hTd : eLpNorm (fun p => us (σ p) + Complex.I • ut (σ p)) q μ =
      eLpNorm (fun p => us p + Complex.I • ut p) q μ :=
    hT (f := fun p => us p + Complex.I • ut p) (hmus.1.add (hmut.1.const_smul Complex.I))
  rw [hTd] at h1
  set g₁ : ℝ × ℝ → V × V := fun p => χ (1 - p.1) • (us p, ut p)
  have hχc : Continuous fun p : ℝ × ℝ => χ (1 - p.1) :=
    hχ.continuous.comp (continuous_const.sub continuous_fst)
  have hg₁ : AEStronglyMeasurable g₁ μ :=
    hχc.aestronglyMeasurable.smul (hmus.1.prodMk hmut.1)
  have hT₁ : eLpNorm g₁ q μ = eLpNorm (fun p => χ p.1 • (-us (σ p), -ut (σ p))) q μ := by
    rw [← hT hg₁, ← eLpNorm_neg]
    congr 1
    funext p
    simp [g₁, σ]
  calc eLpNorm (fun p => (us p, ut p)) q μ
      ≤ ‖(1 : ℝ)‖ₑ * eLpNorm (fun p => χ p.1 • (us p, ut p)) q μ +
          ‖(1 : ℝ)‖ₑ * eLpNorm g₁ q μ := by
        refine eLpNorm_le_add_of_norm_le hq
          ((hχ.continuous.comp continuous_fst).aestronglyMeasurable.smul (hmus.1.prodMk hmut.1))
          hg₁ (.of_forall fun p => ?_)
        simp only [one_mul, g₁, norm_smul]
        rcases le_total p.1 (1 / 2) with h | h
        · simp only [hone _ h, norm_one, one_mul]
          exact le_add_of_nonneg_right (by positivity)
        · simp only [hone _ (show 1 - p.1 ≤ 1 / 2 by linarith), norm_one, one_mul]
          exact le_add_of_nonneg_left (by positivity)
    _ ≤ _ := by
        rw [enorm_one, one_mul, one_mul, hT₁, ENNReal.coe_add, add_mul]
        exact add_le_add h0 h1

/-- **The a priori estimate for a perturbed operator** `∂/∂s + J ∂/∂t + A` on the strip: there
are `ε > 0` and `K` that serve all `J` within `ε` of `i` and all `A` bounded by `a`. -/
theorem strip_estimate_perturbed {R : Set V} {q : ℝ≥0∞} (hq : 1 ≤ q) {C : ℝ≥0}
    (hhalf : ∀ v v₁ v₂ : ℝ × ℝ → V, ContinuousOn v (Ici 0 ×ˢ univ) →
      MemLp v q (volume.restrict (Ici 0 ×ˢ univ)) → MemLp v₁ q (volume.restrict (Ici 0 ×ˢ univ)) →
      MemLp v₂ q (volume.restrict (Ici 0 ×ˢ univ)) →
      HasWeakPartial (Ici 0 ×ˢ univ) (1, 0) v v₁ → HasWeakPartial (Ici 0 ×ˢ univ) (0, 1) v v₂ →
      (∀ t, v (0, t) ∈ R) →
      eLpNorm (fun x => (v₁ x, v₂ x)) q (volume.restrict (Ici 0 ×ˢ univ)) ≤
        C * eLpNorm (fun x => v₁ x + Complex.I • v₂ x) q (volume.restrict (Ici 0 ×ˢ univ)))
    {N M : Fin 2 → ℝ → V →L[ℝ] V} {b : ℝ} (hN : ∀ j, ContDiff ℝ ∞ (N j))
    (hcomm : ∀ j t v, N j t (Complex.I • v) = Complex.I • N j t v)
    (hMN : ∀ j t v, M j t (N j t v) = v)
    (hb : ∀ j t, ‖N j t‖ ≤ b ∧ ‖deriv (N j) t‖ ≤ b ∧ ‖M j t‖ ≤ b) {a : ℝ} (ha : 0 ≤ a) :
    ∃ ε > 0, ∃ K : ℝ≥0, ∀ (J A : ℝ × ℝ → V →L[ℝ] V), ContinuousOn J (Icc 0 1 ×ˢ univ) →
      ContinuousOn A (Icc 0 1 ×ˢ univ) →
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ univ, ∀ v, ‖J p v - Complex.I • v‖ ≤ ε * ‖v‖) →
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ univ, ‖A p‖ ≤ a) →
      ∀ u us ut : ℝ × ℝ → V, ContinuousOn u (Icc 0 1 ×ˢ univ) →
      MemLp u q (volume.restrict (Icc 0 1 ×ˢ univ)) →
      MemLp us q (volume.restrict (Icc 0 1 ×ˢ univ)) →
      MemLp ut q (volume.restrict (Icc 0 1 ×ˢ univ)) →
      HasWeakPartial (Icc 0 1 ×ˢ univ) (1, 0) u us →
      HasWeakPartial (Icc 0 1 ×ˢ univ) (0, 1) u ut →
      (∀ t, N 0 t (u (0, t)) ∈ R ∧ N 1 t (u (1, t)) ∈ R) →
      eLpNorm (fun p => (us p, ut p)) q (volume.restrict (Icc 0 1 ×ˢ univ)) ≤
        K * (eLpNorm (fun p => us p + J p (ut p) + A p (u p)) q
          (volume.restrict (Icc 0 1 ×ˢ univ)) +
          eLpNorm u q (volume.restrict (Icc 0 1 ×ˢ univ))) := by
  obtain ⟨K, hK⟩ := strip_estimate hq hhalf hN hcomm hMN hb
  set ε : ℝ≥0 := (2 * (K + 1))⁻¹ with hεdef
  have hε : 0 < ε := by positivity
  set a' : ℝ≥0 := ⟨a, ha⟩
  refine ⟨ε, by exact_mod_cast hε, 2 * K * (1 + a' + 1),
    fun J A hJ hA hJε hAa u us ut hu hmu hmus hmut hus hut hubc => ?_⟩
  set S : Set (ℝ × ℝ) := Icc 0 1 ×ˢ univ with hS
  set μ := volume.restrict S
  have hmS : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  have hJut : AEStronglyMeasurable (fun p => J p (ut p)) μ :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((hJ.aestronglyMeasurable hmS).prodMk hmut.1)
  have hAu : AEStronglyMeasurable (fun p => A p (u p)) μ :=
    (hA.clm_apply hu).aestronglyMeasurable hmS
  set Du : ℝ × ℝ → V := fun p => us p + J p (ut p) + A p (u p)
  have hDum : AEStronglyMeasurable Du μ := (hmus.1.add hJut).add hAu
  have hfin : eLpNorm (fun p => (us p, ut p)) q μ ≠ ⊤ :=
    ((hmus.norm.add hmut.norm).of_le (hmus.1.prodMk hmut.1) (.of_forall fun p => by
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg (us p))
        (norm_nonneg (ut p))), Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _)))).eLpNorm_ne_top
  have hop : eLpNorm (fun p => us p + Complex.I • ut p) q μ ≤
      eLpNorm Du q μ + (ε * eLpNorm (fun p => (us p, ut p)) q μ + a' * eLpNorm u q μ) := by
    calc _ = eLpNorm (Du + fun p => (Complex.I • ut p - J p (ut p)) - A p (u p)) q μ := by
          congr 1; funext p; simp [Du]
      _ ≤ _ := by
          refine (eLpNorm_add_le hDum (((hmut.1.const_smul Complex.I).sub hJut).sub hAu)
            hq).trans (add_le_add le_rfl ?_)
          refine (eLpNorm_le_add_of_norm_le (c₁ := (ε : ℝ)) (c₂ := (a' : ℝ)) hq
            (hmus.1.prodMk hmut.1) hmu.1 ?_).trans (by simp)
          filter_upwards [ae_restrict_mem hmS] with p hp
          refine (norm_sub_le _ _).trans (add_le_add ?_ ((A p).le_of_opNorm_le (hAa p hp) _))
          simp only [Pi.sub_apply]
          rw [norm_sub_rev]
          refine (hJε p hp _).trans ?_
          gcongr
          exact norm_snd_le (us p, ut p)
  have hmain := (hK u us ut hu hmu hmus hmut hus hut hubc).trans
    (mul_le_mul_right (add_le_add hop le_rfl) _)
  have hY := hmu.eLpNorm_ne_top
  generalize eLpNorm (fun p => (us p, ut p)) q μ = Z at hmain hfin ⊢
  generalize eLpNorm Du q μ = X at hmain ⊢
  generalize eLpNorm u q μ = Y at hmain hY ⊢
  rcases eq_or_ne X ⊤ with rfl | hX
  · rcases eq_or_ne K 0 with rfl | hK0
    · simpa using hmain
    · rw [top_add, ENNReal.mul_top (by simp [hK0])]; exact le_top
  lift Z to ℝ≥0 using hfin
  lift X to ℝ≥0 using hX
  lift Y to ℝ≥0 using hY
  norm_cast at hmain ⊢
  have hKε : (K : ℝ) * ε ≤ 1 / 2 := by
    rw [hεdef]; push_cast
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith [K.2]
  rw [← NNReal.coe_le_coe] at hmain ⊢
  push_cast at hmain ⊢
  have h3 : (K : ℝ) * ε * Z ≤ 1 / 2 * Z := mul_le_mul_of_nonneg_right hKε Z.coe_nonneg
  have h4 : 0 ≤ (K : ℝ) * a' * X := by positivity
  have h5 : 0 ≤ (K : ℝ) * X := by positivity
  have h6 : 0 ≤ (K : ℝ) * Y := by positivity
  nlinarith

/-- **The a priori estimate on `W^{1,p}` of the strip with boundary conditions**: the norm is
bounded by that of the operator and that of the map. -/
theorem stripBoundarySpace_estimate {R : Set V} {q : ℝ≥0∞} [hq : Fact (1 ≤ q)] {C : ℝ≥0}
    (hhalf : ∀ v v₁ v₂ : ℝ × ℝ → V, ContinuousOn v (Ici 0 ×ˢ univ) →
      MemLp v q (volume.restrict (Ici 0 ×ˢ univ)) → MemLp v₁ q (volume.restrict (Ici 0 ×ˢ univ)) →
      MemLp v₂ q (volume.restrict (Ici 0 ×ˢ univ)) →
      HasWeakPartial (Ici 0 ×ˢ univ) (1, 0) v v₁ → HasWeakPartial (Ici 0 ×ˢ univ) (0, 1) v v₂ →
      (∀ t, v (0, t) ∈ R) →
      eLpNorm (fun x => (v₁ x, v₂ x)) q (volume.restrict (Ici 0 ×ˢ univ)) ≤
        C * eLpNorm (fun x => v₁ x + Complex.I • v₂ x) q (volume.restrict (Ici 0 ×ˢ univ)))
    {F₀ F₁ : ℝ → Submodule ℝ V} {N M : Fin 2 → ℝ → V →L[ℝ] V} {b : ℝ}
    (hN : ∀ j, ContDiff ℝ ∞ (N j))
    (hcomm : ∀ j t v, N j t (Complex.I • v) = Complex.I • N j t v)
    (hMN : ∀ j t v, M j t (N j t v) = v)
    (hb : ∀ j t, ‖N j t‖ ≤ b ∧ ‖deriv (N j) t‖ ≤ b ∧ ‖M j t‖ ≤ b)
    (hF₀ : ∀ t, ∀ v ∈ F₀ t, N 0 t v ∈ R) (hF₁ : ∀ t, ∀ v ∈ F₁ t, N 1 t v ∈ R) {a : ℝ}
    (ha : 0 ≤ a) :
    ∃ ε > 0, ∃ K : ℝ≥0, ∀ (J A : ℝ × ℝ → V →L[ℝ] V), ContinuousOn J (Icc 0 1 ×ˢ univ) →
      ContinuousOn A (Icc 0 1 ×ˢ univ) →
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ univ, ∀ v, ‖J p v - Complex.I • v‖ ≤ ε * ‖v‖) →
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ univ, ‖A p‖ ≤ a) → ∀ ξ ∈ stripBoundarySpace F₀ F₁ q,
      eLpNorm ξ q (volume.restrict (Icc 0 1 ×ˢ univ)) ≤
        K * (eLpNorm (fun p => (ξ p).2.1 + J p (ξ p).2.2 + A p (ξ p).1) q
            (volume.restrict (Icc 0 1 ×ˢ univ)) +
          eLpNorm (fun p => (ξ p).1) q (volume.restrict (Icc 0 1 ×ˢ univ))) := by
  obtain ⟨ε, hε, K, hK⟩ := strip_estimate_perturbed hq.out hhalf hN hcomm hMN hb ha
  refine ⟨ε, hε, 1 + K, fun J A hJ hA hJε hAa ξ hξ => ?_⟩
  obtain ⟨⟨hs, ht⟩, u, hu, he, hbd⟩ := hξ
  have hm : MemLp ξ q (volume.restrict (Icc 0 1 ×ˢ univ)) := Lp.memLp ξ
  have hm₁ : MemLp (fun p => (ξ p).1) q (volume.restrict (Icc 0 1 ×ˢ univ)) :=
    (ContinuousLinearMap.fst ℝ V (V × V)).comp_memLp' hm
  have hm₂ : MemLp (fun p => (ξ p).2.1) q (volume.restrict (Icc 0 1 ×ˢ univ)) :=
    ((ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))).comp_memLp' hm
  have hm₃ : MemLp (fun p => (ξ p).2.2) q (volume.restrict (Icc 0 1 ×ˢ univ)) :=
    ((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))).comp_memLp' hm
  have h := hK J A hJ hA hJε hAa u _ _ hu (hm₁.ae_eq he) hm₂ hm₃ (hs.congr he .rfl)
    (ht.congr he .rfl) fun t => ⟨hF₀ t _ (hbd t).1, hF₁ t _ (hbd t).2⟩
  have e₁ : eLpNorm u q (volume.restrict (Icc 0 1 ×ˢ univ)) =
      eLpNorm (fun p => (ξ p).1) q (volume.restrict (Icc 0 1 ×ˢ univ)) :=
    (eLpNorm_congr_ae he).symm
  have e₂ : eLpNorm (fun p => (ξ p).2.1 + J p (ξ p).2.2 + A p (u p)) q
        (volume.restrict (Icc 0 1 ×ˢ univ)) =
      eLpNorm (fun p => (ξ p).2.1 + J p (ξ p).2.2 + A p (ξ p).1) q
        (volume.restrict (Icc 0 1 ×ˢ univ)) :=
    eLpNorm_congr_ae (he.mono fun p hp => by simp only [hp])
  rw [e₁, e₂] at h
  calc eLpNorm ξ q (volume.restrict (Icc 0 1 ×ˢ univ))
      ≤ ‖(1 : ℝ)‖ₑ * eLpNorm (fun p => (ξ p).1) q (volume.restrict (Icc 0 1 ×ˢ univ)) +
          ‖(1 : ℝ)‖ₑ * eLpNorm (fun p => ((ξ p).2.1, (ξ p).2.2)) q
            (volume.restrict (Icc 0 1 ×ˢ univ)) := by
        refine eLpNorm_le_add_of_norm_le hq.out hm₁.1 (hm₂.1.prodMk hm₃.1) (.of_forall fun p => ?_)
        simp only [one_mul]
        exact max_le (le_add_of_nonneg_right (norm_nonneg _))
          (le_add_of_nonneg_left (norm_nonneg _))
    _ ≤ _ := by
        rw [enorm_one, one_mul, one_mul, ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
        exact add_le_add le_add_self h

end FloerAnalysis.LP
