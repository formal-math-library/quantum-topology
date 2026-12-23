/-
Zeros on the punctured strip near a regular one are regular.
-/
import Canon.Lemmas.FloerAnalysis.TR.RegularityOpen
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedQuasilinear

/-!
# Regularity on the punctured strip is open

Coefficients on the punctured strip with common ends that are uniformly close, with the scaled
term of order zero and the derivatives in the value, have close derivatives in operator norm.  So
zeros of nearby equations whose values are uniformly close to those of a zero with Fredholm
derivative converge in the norm of the sections, and those near a regular zero are regular.

## Main results

* `FloerAnalysis.Punctured.eventually_scaled_close`: closeness of the scaled term from that of
  the pieces.
* `FloerAnalysis.Punctured.completeSpace_puncturedSections`: the sections are complete.
* `FloerAnalysis.Punctured.tendsto_eLpNorm_scaledZero_sub`: the terms at the zero section converge.
* `FloerAnalysis.Punctured.tendsto_section_of_puncturedMap_eq_zero`: zeros converge in the norm.
* `FloerAnalysis.Punctured.tendsto_fderiv_puncturedMap_slice`: the derivatives converge.
* `FloerAnalysis.Punctured.eventually_surjective_slice`: so regularity persists.
-/

open MeasureTheory Set Metric Filter HeegaardFloer
open scoped ENNReal ContDiff Topology

noncomputable section

namespace FloerAnalysis.Punctured

variable {d : ℕ} {C : Finset ℝ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}
  {ρ R r : ℝ} {a : TR.LeadCoeff d P} {b : TR.ZeroCoeff d P} {ι : Type*} {l : Filter ι}
  {an : ι → TR.LeadCoeff d P} {bn : ι → TR.ZeroCoeff d P} {c : P}

/-- When the pieces are uniformly close with their derivatives in the value, so are the scaled
terms of order zero. -/
theorem eventually_scaled_close (h : IsPuncturedCoeff C U ρ R a b)
    (hn : ∀ i, IsPuncturedCoeff C U ρ R (an i) (bn i)) (hc : c ∈ U) (hr : r < ρ)
    (hclose : ∀ ε > 0, ∀ᶠ i in l, ∀ x ∈ puncturedStrip C, ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
      ‖zeroPieces C (an i) (bn i) x (c, v) - zeroPieces C a b x (c, v)‖ ≤ ε ∧
      ‖fderiv ℝ (fun v => zeroPieces C (an i) (bn i) x (c, v)) v -
        fderiv ℝ (fun v => zeroPieces C a b x (c, v)) v‖ ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ x ∈ puncturedStrip C, ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
      ‖scaledZero C (bn i) x (c, v) - scaledZero C b x (c, v)‖ ≤ ε ∧
      ‖scale C x • fderiv ℝ (fun v => bn i x (c, v)) v -
        scale C x • fderiv ℝ (fun v => b x (c, v)) v‖ ≤ ε := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_assemble_le (d := d) C
  have hB' : B * (ε / (B + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith
  filter_upwards [hclose (ε / (B + 1)) (div_pos hε (by linarith))] with i hi x hx v hv
  have hvρ : v ∈ ball (0 : Fin d → ℂ) ρ := closedBall_subset_ball hr hv
  obtain ⟨h₁, h₂⟩ := hi x hx v hv
  constructor
  · rw [← assemble_zeroPieces h hx (z := (c, v)) ⟨hc, hvρ⟩,
      ← assemble_zeroPieces (hn i) hx (z := (c, v)) ⟨hc, hvρ⟩, ← map_sub]
    exact ((ContinuousLinearMap.le_of_opNorm_le _ (hB x) _).trans
      (mul_le_mul_of_nonneg_left h₁ hB0)).trans hB'
  · rw [smul_fderiv_eq_assemble h hc hx hvρ, smul_fderiv_eq_assemble (hn i) hc hx hvρ,
      ← ContinuousLinearMap.comp_sub]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hB x) h₂ (norm_nonneg _) hB0)).trans hB'

/-- Off the core the term of order zero vanishes at the zero section. -/
theorem scaledZero_eq_zero_of_notMem_core (h : IsPuncturedCoeff C U ρ R a b) (hc : c ∈ U)
    {x : ℝ × ℝ} (hx : x ∈ puncturedStrip C) (hxK : x ∉ core C R) :
    scaledZero C b x (c, 0) = 0 := by
  rw [← assemble_zeroPieces h hx (z := (c, (0 : Fin d → ℂ))) ⟨hc, mem_ball_self h.radius_pos⟩,
    zeroPieces_eq_zero h hx hxK hc, map_zero]

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {hC : IsSpaced C}

/-- The sections of the punctured strip form a complete space. -/
theorem completeSpace_puncturedSections (hp : 2 < p) (hp' : p ≠ ⊤) :
    CompleteSpace (PuncturedSections d hC p) :=
  (isClosed_puncturedSpace hC (completeSpace_coe_iff_isComplete.1
    (completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp' (fun _ => CR.realSubspace d)
      (fun _ => CR.realSubspace d))).isClosed).completeSpace_coe

omit [Fact (1 ≤ p)] in
/-- Uniformly close terms of order zero at the zero section are close in `L^p`, as both vanish
off the core. -/
theorem tendsto_eLpNorm_scaledZero_sub (h : IsPuncturedCoeff C U ρ R a b)
    (hn : ∀ i, IsPuncturedCoeff C U ρ R (an i) (bn i)) (hc : c ∈ U)
    (hclose : ∀ ε > 0, ∀ᶠ i in l, ∀ x ∈ puncturedStrip C,
      ‖scaledZero C (bn i) x (c, 0) - scaledZero C b x (c, 0)‖ ≤ ε) :
    Tendsto (fun i => eLpNorm (fun x => scaledZero C (bn i) x (c, 0) - scaledZero C b x (c, 0)) p
      (puncturedMeasure C)) l (𝓝 0) := by
  have hK : MeasurableSet (core C R) := (isCompact_core C R).measurableSet
  set L : ℝ≥0∞ := (puncturedMeasure C (core C R)) ^ p.toReal⁻¹
  have hL : L ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
    (measure_core_lt_top C R).ne
  refine ENNReal.tendsto_nhds_zero.2 fun e he => ?_
  obtain ⟨ε, hε, hεe⟩ : ∃ ε : ℝ, 0 < ε ∧ L * ENNReal.ofReal ε ≤ e := by
    have : Tendsto (fun ε : ℝ => L * ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
      have h0 := ENNReal.Tendsto.const_mul (a := L)
        ((ENNReal.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
        (Or.inr hL)
      simpa using h0
    obtain ⟨ε, h1, h2⟩ := ((this.eventually_le_const he).and self_mem_nhdsWithin).exists
    exact ⟨ε, h2, h1⟩
  filter_upwards [hclose ε hε] with i hi
  have hle : ∀ᵐ x ∂puncturedMeasure C,
      ‖scaledZero C (bn i) x (c, 0) - scaledZero C b x (c, 0)‖ ≤
        ‖(core C R).indicator (fun _ => ε) x‖ := by
    filter_upwards [ae_mem_puncturedStrip C] with x hx
    by_cases hxK : x ∈ core C R
    · rw [indicator_of_mem hxK, Real.norm_of_nonneg hε.le]
      exact hi x hx
    · rw [scaledZero_eq_zero_of_notMem_core (hn i) hc hx hxK,
        scaledZero_eq_zero_of_notMem_core h hc hx hxK, sub_self, norm_zero]
      exact norm_nonneg _
  refine (eLpNorm_mono_ae hle).trans (le_trans ?_ hεe)
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hK]
  refine (eLpNorm_le_of_ae_bound (C := ε) (Eventually.of_forall fun _ => by
    rw [Real.norm_of_nonneg hε.le])).trans_eq ?_
  rw [Measure.restrict_apply_univ]

variable [FiniteDimensional ℝ P]

/-- Zeros of uniformly close equations whose values converge uniformly to those of a zero with
finite-dimensional kernel and closed range of the derivative converge in the norm. -/
theorem tendsto_section_of_puncturedMap_eq_zero (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsPuncturedCoeff C U ρ R a b) (hn : ∀ i, IsPuncturedCoeff C U ρ R (an i) (bn i))
    (hc : c ∈ U) (hrρ : r < ρ) {ξ : PuncturedSections d hC p} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hξr : ∀ x, ‖rep ξ x‖ + r₀ ≤ r) (hzero : puncturedMap a b (c, ξ) = 0)
    [FiniteDimensional ℝ (LinearMap.ker (fderiv ℝ (fun η => puncturedMap a b (c, η)) ξ :
      PuncturedSections d hC p →ₗ[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C)))]
    (hrange : IsClosed (Set.range (fderiv ℝ (fun η => puncturedMap a b (c, η)) ξ)))
    (hclose : ∀ ε > 0, ∀ᶠ i in l, ∀ x ∈ puncturedStrip C, ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
      ‖an i x (c, v) - a x (c, v)‖ ≤ ε ∧
      ‖scaledZero C (bn i) x (c, v) - scaledZero C b x (c, v)‖ ≤ ε ∧
      ‖scale C x • fderiv ℝ (fun v => bn i x (c, v)) v -
        scale C x • fderiv ℝ (fun v => b x (c, v)) v‖ ≤ ε)
    {η : ι → PuncturedSections d hC p}
    (hsup : ∀ m > 0, ∀ᶠ i in l, ∀ x, ‖rep (η i) x - rep ξ x‖ ≤ m)
    (hη : ∀ᶠ i in l, puncturedMap (an i) (bn i) (c, η i) = 0) : Tendsto η l (𝓝 ξ) := by
  have hS := ae_mem_puncturedStrip C
  have hr : 0 < r := by linarith [hξr 0, norm_nonneg (rep ξ 0)]
  obtain ⟨J, hinj, hJ⟩ := exists_jets_injective (d := d) (hC := hC) hp hp'
  obtain ⟨K, hKr, hKa, hKb, -, hKD⟩ := exists_coefficients p h hc hr hrρ
  choose Kn hKnr hKna hKnb _ hKnD using fun i => exists_coefficients p (hn i) hc hr hrρ
  have hval : ∀ ζ : PuncturedSections d hC p, ∀ᵐ x ∂puncturedMeasure C, J.val ζ x = rep ζ x :=
    fun ζ => (hJ ζ).mono fun x hx => hx.1
  have hmargin : ∀ᵐ x ∂puncturedMeasure C, ‖J.val ξ x‖ + r₀ ≤ r :=
    (hval ξ).mono fun x hx => by rw [hx]; exact hξr x
  have hin : K.InBall J ξ := hmargin.mono fun x hx => by
    rw [mem_closedBall_zero_iff, hKr]; linarith
  have hD : fderiv ℝ (fun η => puncturedMap a b (c, η)) ξ = K.deriv J hin :=
    (hasFDerivAt_puncturedMap_slice hJ hKa hKb hin hr₀
      (hmargin.mono fun x hx => hKr.symm ▸ hx)).fderiv
  have : FiniteDimensional ℝ (LinearMap.ker (K.deriv J hin : PuncturedSections d hC p →ₗ[ℝ]
      Lp (Fin d → ℂ) p (puncturedMeasure C))) := by
    rw [← hD]; infer_instance
  have := completeSpace_puncturedSections (d := d) (hC := hC) hp hp'
  have : SigmaFinite (puncturedMeasure C) := by
    unfold puncturedMeasure; infer_instance
  have hK : MeasurableSet (core C R) := (isCompact_core C R).measurableSet
  have hb0 : Tendsto (fun i => eLpNorm (fun x => (Kn i).b x 0 - K.b x 0) p (puncturedMeasure C))
      l (𝓝 0) := by
    simp only [hKnb, hKb]
    exact tendsto_eLpNorm_scaledZero_sub h hn hc fun ε hε => (hclose ε hε).mono fun i hi x hx =>
      (hi x hx 0 (mem_closedBall_self hr.le)).2.1
  have h0 : Tendsto (fun i => η i - ξ) l (𝓝 0) := by
    refine tendsto_zero_of_op_eq_zero J hinj K Kn (r := r) hr₀ hmargin hr.le hKr.ge
      (fun i => (hKnr i).ge) hin (by rw [op_eq_puncturedMap hJ hKa hKb hin]; exact hzero)
      (by rw [← hD]; exact hrange) (fun ε hε => ?_) hb0 (fun m hm => ?_) ?_
    · filter_upwards [hclose ε hε] with i hi
      filter_upwards [hS] with x hx z hz
      rw [hKna, hKa, hKnD, hKD]
      exact ⟨(hi x hx z hz).1, (hi x hx z hz).2.2⟩
    · filter_upwards [hsup m hm] with i hi
      filter_upwards [hval (η i - ξ)] with x hx
      rw [hx, map_sub]
      exact hi x
    · filter_upwards [hη, hsup r₀ hr₀] with i hi hs₁
      rw [add_sub_cancel, op_eq_puncturedMap hJ (hKna i) (hKnb i) ?_]
      · exact hi
      filter_upwards [hval (η i)] with x hx
      rw [mem_closedBall_zero_iff, hx, hKnr]
      linarith [norm_le_norm_add_norm_sub' (rep (η i) x) (rep ξ x), hs₁ x, hξr x]
  simpa using h0.add_const ξ

omit [FiniteDimensional ℝ P] [Fact (1 ≤ p)] in
/-- Coefficients of two families that are close on a ball are close at every map into it. -/
theorem ae_close_of_forall {K K' : GLUB.Coefficients (puncturedMeasure C) p (Fin d → ℂ)}
    {A A' : ℝ × ℝ → (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {DA DA' : ℝ × ℝ → (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {DB DB' : ℝ × ℝ → (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {e : ℝ}
    (hA : ∀ x v, K.a x v = A x v) (hA' : ∀ x v, K'.a x v = A' x v)
    (hDA : ∀ x v, K.Da x v = DA x v) (hDA' : ∀ x v, K'.Da x v = DA' x v)
    (hDB : ∀ x v, K.Db x v = DB x v) (hDB' : ∀ x v, K'.Db x v = DB' x v)
    (hclose : ∀ x ∈ puncturedStrip C, ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
      ‖A' x v - A x v‖ ≤ e ∧ ‖DA' x v - DA x v‖ ≤ e ∧ ‖DB' x v - DB x v‖ ≤ e)
    {f : ℝ × ℝ → Fin d → ℂ} (hf : ∀ᵐ x ∂puncturedMeasure C, ‖f x‖ ≤ r) :
    ∀ᵐ q ∂puncturedMeasure C, ‖K'.a q (f q) - K.a q (f q)‖ ≤ e ∧
      ‖K'.Da q (f q) - K.Da q (f q)‖ ≤ e ∧ ‖K'.Db q (f q) - K.Db q (f q)‖ ≤ e := by
  filter_upwards [hf, ae_mem_puncturedStrip C] with q hq hqS
  rw [hA, hA', hDA, hDA', hDB, hDB']
  exact hclose q hqS _ (mem_closedBall_zero_iff.2 hq)

/-- **The derivative in the section is continuous.**  Uniformly close coefficients and converging
sections give derivatives that converge in operator norm. -/
theorem tendsto_fderiv_puncturedMap_slice (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsPuncturedCoeff C U ρ R a b) (hn : ∀ i, IsPuncturedCoeff C U ρ R (an i) (bn i))
    (hc : c ∈ U) (hrρ : r < ρ) {ξ₀ : PuncturedSections d hC p} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hξr : ∀ x, ‖rep ξ₀ x‖ + r₀ ≤ r)
    (hclose : ∀ ε > 0, ∀ᶠ i in l, ∀ x ∈ puncturedStrip C, ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
      ‖an i x (c, v) - a x (c, v)‖ ≤ ε ∧
      ‖fderiv ℝ (fun v => an i x (c, v)) v - fderiv ℝ (fun v => a x (c, v)) v‖ ≤ ε ∧
      ‖scale C x • fderiv ℝ (fun v => bn i x (c, v)) v -
        scale C x • fderiv ℝ (fun v => b x (c, v)) v‖ ≤ ε)
    {ξ : ι → PuncturedSections d hC p} (hξ : Tendsto ξ l (𝓝 ξ₀)) :
    Tendsto (fun i => fderiv ℝ (fun η => puncturedMap (an i) (bn i) (c, η)) (ξ i)) l
      (𝓝 (fderiv ℝ (fun η => puncturedMap a b (c, η)) ξ₀)) := by
  have hr : 0 < r := by linarith [hξr 0, norm_nonneg (rep ξ₀ 0)]
  obtain ⟨J, -, hJ⟩ := exists_jets_injective (d := d) (hC := hC) hp hp'
  obtain ⟨K, hKr, hKa, hKb, hKA, hKD⟩ := exists_coefficients p h hc hr hrρ
  choose Kn hKnr hKna hKnb hKnA hKnD using fun i => exists_coefficients p (hn i) hc hr hrρ
  have hval : ∀ᵐ x ∂puncturedMeasure C, ‖J.val ξ₀ x‖ + r₀ ≤ r :=
    (hJ ξ₀).mono fun x hx => by rw [hx.1]; exact hξr x
  have hclose₁ : ∀ᶠ i in l, J.supConst * ‖ξ i - ξ₀‖ ≤ r₀ / 2 := by
    have : Tendsto (fun i => J.supConst * ‖ξ i - ξ₀‖) l (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hξ).const_mul J.supConst
    exact this.eventually_le_const (half_pos hr₀)
  have hin₀ : K.InBall J ξ₀ := hval.mono fun x hx => by
    rw [mem_closedBall_zero_iff, hKr]; linarith
  have hnear : ∀ {i}, J.supConst * ‖ξ i - ξ₀‖ ≤ r₀ / 2 →
      ∀ᵐ x ∂puncturedMeasure C, ‖J.val (ξ i) x‖ + r₀ / 2 ≤ r := fun {i} hi => by
    filter_upwards [hval, J.ae_norm_val_le (ξ i - ξ₀),
      (J.val.map_sub (ξ i) ξ₀).symm ▸ Lp.coeFn_sub (J.val (ξ i)) (J.val ξ₀)] with x h₁ h₂ h₃
    rw [h₃, Pi.sub_apply] at h₂
    linarith [norm_le_norm_add_norm_sub' (J.val (ξ i) x) (J.val ξ₀ x)]
  set G : ℝ → ℝ := fun e => e * (‖J.dt‖ + J.supConst * (‖J.dt ξ₀‖ + ‖J.dt‖) + ‖J.val‖)
  refine (Metric.tendsto_nhds
    (α := PuncturedSections d hC p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C))).2 fun η hη => ?_
  have hG : Tendsto G (𝓝 0) (𝓝 0) := by
    have : Continuous G := by fun_prop
    simpa [G] using this.tendsto 0
  obtain ⟨e, heη, he : 0 < e⟩ := (((hG.eventually_le_const (half_pos hη)).filter_mono
    nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  set M : ℝ := K.bound * (J.supConst * ‖J.dt‖ + J.supConst * J.supConst * ‖J.dt ξ₀‖ +
    J.supConst * ‖J.val‖ + J.supConst * ‖J.dt‖)
  have hδ : Tendsto (fun i => M * ‖ξ i - ξ₀‖) l (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hξ).const_mul M
  filter_upwards [hclose₁, hδ.eventually_lt_const (half_pos hη),
    (tendsto_iff_norm_sub_tendsto_zero.1 hξ).eventually_le_const one_pos, hclose e he]
    with i hi hiδ hi1 hci
  have hvi := hnear hi
  have hin : K.InBall J (ξ i) := hvi.mono fun x hx => by
    rw [mem_closedBall_zero_iff, hKr]; linarith
  have hin' : (Kn i).InBall J (ξ i) := hvi.mono fun x hx => by
    rw [mem_closedBall_zero_iff, hKnr]; linarith
  have hcl := ae_close_of_forall hKa (hKna i) hKA (hKnA i) hKD (hKnD i) hci
    (f := fun q => J.val (ξ i) q) (hvi.mono fun x hx => by linarith)
  rw [(hasFDerivAt_puncturedMap_slice hJ (hKna i) (hKnb i) hin' (half_pos hr₀)
      (hvi.mono fun x hx => (hKnr i).symm ▸ hx)).fderiv,
    (hasFDerivAt_puncturedMap_slice hJ hKa hKb hin₀ hr₀
      (hval.mono fun x hx => hKr.symm ▸ hx)).fderiv]
  refine (dist_eq_norm
    (E := PuncturedSections d hC p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C)) _ _).trans_lt ?_
  refine (norm_deriv_sub_deriv_le_add J K (Kn i) hin₀ hin hin' he.le hcl).trans_lt ?_
  have h₁ : ‖J.dt (ξ i)‖ ≤ ‖J.dt ξ₀‖ + ‖J.dt‖ := by
    have h₂ := norm_le_norm_sub_add (J.dt (ξ i)) (J.dt ξ₀)
    rw [← map_sub] at h₂
    have h₃ := (J.dt.le_opNorm (ξ i - ξ₀)).trans (mul_le_of_le_one_right J.dt.opNorm_nonneg hi1)
    linarith
  have h₂ : e * (‖J.dt‖ + J.supConst * ‖J.dt (ξ i)‖ + ‖J.val‖) ≤ G e := by
    have := mul_le_mul_of_nonneg_left h₁ J.supConst_nonneg
    exact mul_le_mul_of_nonneg_left (by linarith) he.le
  linarith

/-- **Regularity persists.**  Near a point at which the derivative in the section is onto with
finite-dimensional kernel, those of uniformly close equations are onto. -/
theorem eventually_surjective_slice (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsPuncturedCoeff C U ρ R a b) (hn : ∀ i, IsPuncturedCoeff C U ρ R (an i) (bn i))
    (hc : c ∈ U) (hrρ : r < ρ) {ξ₀ : PuncturedSections d hC p} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hξr : ∀ x, ‖rep ξ₀ x‖ + r₀ ≤ r)
    (hclose : ∀ ε > 0, ∀ᶠ i in l, ∀ x ∈ puncturedStrip C, ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
      ‖an i x (c, v) - a x (c, v)‖ ≤ ε ∧
      ‖fderiv ℝ (fun v => an i x (c, v)) v - fderiv ℝ (fun v => a x (c, v)) v‖ ≤ ε ∧
      ‖scale C x • fderiv ℝ (fun v => bn i x (c, v)) v -
        scale C x • fderiv ℝ (fun v => b x (c, v)) v‖ ≤ ε)
    {ξ : ι → PuncturedSections d hC p} (hξ : Tendsto ξ l (𝓝 ξ₀))
    (hsurj : Function.Surjective (fderiv ℝ (fun η => puncturedMap a b (c, η)) ξ₀))
    (hker : FiniteDimensional ℝ (fderiv ℝ (fun η => puncturedMap a b (c, η)) ξ₀).ker) :
    ∀ᶠ i in l,
      Function.Surjective (fderiv ℝ (fun η => puncturedMap (an i) (bn i) (c, η)) (ξ i)) := by
  have := completeSpace_puncturedSections (d := d) (hC := hC) hp hp'
  exact (tendsto_fderiv_puncturedMap_slice hp hp' h hn hc hrρ hr₀ hξr hclose hξ).eventually
    (eventually_surjective_of_closedComplemented hsurj
      (Submodule.ClosedComplemented.of_finiteDimensional _))

end FloerAnalysis.Punctured
