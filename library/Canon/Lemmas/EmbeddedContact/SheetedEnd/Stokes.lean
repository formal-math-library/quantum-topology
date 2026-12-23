/-
Stokes' theorem on a cylinder for one-forms with isolated singular points.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Stokes' theorem for forms with isolated singular points

A one-form on a cylinder that is continuously differentiable except at isolated points, where it is
bounded by a power of the distance greater than `-1`, satisfies Stokes' theorem: the singular points
can be cut off, and the derivatives of the cut-off functions do not contribute in the limit.

* `EmbeddedContact.Ends.integral_le_sub_of_extDeriv`: the statement, as an inequality for functions
  below the exterior derivative.
-/

open Filter Topology Set MeasureTheory Metric

noncomputable section

namespace EmbeddedContact.Ends

/-- The boundary term of Stokes' theorem on a rectangle. -/
def sides (β : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ) (s₁ s₂ t₁ t₂ : ℝ) : ℝ :=
  (∫ t in t₁..t₂, β (s₂, t) (0, 1)) - (∫ t in t₁..t₂, β (s₁, t) (0, 1)) -
    ((∫ s in s₁..s₂, β (s, t₂) (1, 0)) - ∫ s in s₁..s₂, β (s, t₁) (1, 0))

/-- Stokes' theorem on a rectangle. -/
theorem integral_le_sides {β : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ} {g : ℝ × ℝ → ℝ} {s₁ s₂ t₁ t₂ : ℝ}
    (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂) (hβ : ∀ x ∈ Icc s₁ s₂ ×ˢ Icc t₁ t₂, ContDiffAt ℝ 1 β x)
    (hg : IntegrableOn g (Icc s₁ s₂ ×ˢ Icc t₁ t₂))
    (h : ∀ x ∈ Icc s₁ s₂ ×ˢ Icc t₁ t₂,
      g x ≤ fderiv ℝ β x (1, 0) (0, 1) - fderiv ℝ β x (0, 1) (1, 0)) :
    ∫ x in Icc s₁ s₂ ×ˢ Icc t₁ t₂, g x ≤ sides β s₁ s₂ t₁ t₂ := by
  have hR : Icc s₁ s₂ ×ˢ Icc t₁ t₂ = Icc ((s₁, t₁) : ℝ × ℝ) (s₂, t₂) := by
    rw [Icc_prod_eq]
  have hd (v : ℝ × ℝ) (x : ℝ × ℝ) (hx : x ∈ Icc s₁ s₂ ×ˢ Icc t₁ t₂) :
      HasFDerivAt (fun x => β x v) ((fderiv ℝ β x).flip v) x := by
    have h1 := ((hβ x hx).differentiableAt one_ne_zero).hasFDerivAt
    simpa using h1.clm_apply (hasFDerivAt_const v x)
  have hc : ContinuousOn (fderiv ℝ β) (Icc s₁ s₂ ×ˢ Icc t₁ t₂) := fun x hx =>
    ((hβ x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have hi : IntegrableOn (fun x => (fderiv ℝ β x).flip (0, 1) (1, 0) +
      (-(fderiv ℝ β x).flip (1, 0)) (0, 1)) (Icc s₁ s₂ ×ˢ Icc t₁ t₂) := by
    refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_
    simp only [ContinuousLinearMap.flip_apply, neg_apply]
    exact ((hc.clm_apply continuousOn_const).clm_apply continuousOn_const).add
      ((hc.clm_apply continuousOn_const).clm_apply continuousOn_const).neg
  have key := integral_divergence_prod_Icc_of_hasFDerivAt_off_countable_of_le
    (fun x => β x (0, 1)) (fun x => -β x (1, 0)) (fun x => (fderiv ℝ β x).flip (0, 1))
    (fun x => -(fderiv ℝ β x).flip (1, 0)) (s₁, t₁) (s₂, t₂) ⟨hs, ht⟩ ∅ countable_empty
    (hR ▸ fun x hx => (hd (0, 1) x hx).continuousAt.continuousWithinAt)
    (hR ▸ fun x hx => (hd (1, 0) x hx).continuousAt.neg.continuousWithinAt)
    (fun x hx => hd _ x ⟨Ioo_subset_Icc_self hx.1.1, Ioo_subset_Icc_self hx.1.2⟩)
    (fun x hx => (hd _ x ⟨Ioo_subset_Icc_self hx.1.1, Ioo_subset_Icc_self hx.1.2⟩).neg)
    (hR ▸ hi)
  rw [← hR] at key
  refine (setIntegral_mono_on hg hi (measurableSet_Icc.prod measurableSet_Icc) fun x hx => ?_).trans
    (key.trans ?_).le
  · simpa [sub_eq_add_neg] using h x hx
  · simp only [sides, intervalIntegral.integral_neg]
    ring

/-- Functions that vanish near a point and are `1` at distance `2 * ε`, with derivatives at most
`M / ε`. -/
theorem exists_cutOff (z : ℝ × ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ ε : ℝ, 0 < ε → ∃ η : ℝ × ℝ → ℝ,
    ContDiff ℝ 1 η ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧ η =ᶠ[𝓝 z] 0 ∧
    (∀ x, 2 * ε ≤ ‖x - z‖ → η x = 1) ∧ (∀ x, ‖fderiv ℝ η x‖ ≤ M / ε) ∧
    ∀ x, fderiv ℝ η x ≠ 0 → ε ≤ ‖x - z‖ ∧ ‖x - z‖ ≤ 2 * ε := by
  let ψ : ContDiffBump (0 : ℝ × ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨M, hM⟩ := (ψ.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    ((ψ.contDiff (n := 1)).continuous_fderiv one_ne_zero)
  refine ⟨M, (norm_nonneg _).trans (hM 0), fun ε hε => ⟨fun x => 1 - ψ (ε⁻¹ • (x - z)), ?_, ?_, ?_,
    ?_, ?_⟩⟩
  · exact contDiff_const.sub (ψ.contDiff.comp (by fun_prop))
  · exact fun x => ⟨sub_nonneg.2 ψ.le_one, sub_le_self _ ψ.nonneg⟩
  · have h : Tendsto (fun x : ℝ × ℝ => ε⁻¹ • (x - z)) (𝓝 z) (𝓝 0) := by
      have : Continuous fun x : ℝ × ℝ => ε⁻¹ • (x - z) := by fun_prop
      simpa using this.tendsto z
    filter_upwards [h.eventually ψ.eventuallyEq_one] with x hx
    simp [hx]
  · intro x hx
    have : ψ (ε⁻¹ • (x - z)) = 0 := by
      refine ψ.zero_of_le_dist ?_
      rw [dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hε, inv_mul_eq_div,
        le_div_iff₀ hε]
      exact hx
    simp [this]
  · have hd (x : ℝ × ℝ) : fderiv ℝ (fun x => 1 - ψ (ε⁻¹ • (x - z))) x =
        -(ε⁻¹ • fderiv ℝ ψ (ε⁻¹ • (x - z))) := by
      have h1 : HasFDerivAt (fun x : ℝ × ℝ => ε⁻¹ • (x - z))
          (ε⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)) x :=
        ((hasFDerivAt_id x).sub_const z).const_smul ε⁻¹
      have h2 := ((((ψ.contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt).comp x
        h1).const_sub 1
      refine h2.fderiv.trans ?_
      ext <;> simp
    have hn (x : ℝ × ℝ) : ‖ε⁻¹ • (x - z)‖ = ‖x - z‖ / ε := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hε, inv_mul_eq_div]
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · rw [hd, norm_neg, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hε, inv_mul_eq_div]
      gcongr
      exact hM _
    · rw [hd] at hx
      by_contra! hcon
      refine hx ?_
      suffices fderiv ℝ ψ (ε⁻¹ • (x - z)) = 0 by rw [this, smul_zero, neg_zero]
      rcases lt_or_ge ‖x - z‖ ε with h | h
      · have : ψ =ᶠ[𝓝 (ε⁻¹ • (x - z))] 1 := ψ.eventuallyEq_one_of_mem_ball (by
          rw [mem_ball_zero_iff, hn, div_lt_one hε]; exact h)
        rw [this.fderiv_eq]
        exact fderiv_const_apply 1
      · refine fderiv_of_notMem_tsupport ℝ ?_
        rw [ψ.tsupport_eq, mem_closedBall_zero_iff, hn, not_le, lt_div_iff₀ hε]
        exact hcon h

/-- Powers of nearby radii are comparable. -/
theorem rpow_le_mul_rpow {ε r : ℝ} (b : ℝ) (hε : 0 < ε) (h₁ : ε ≤ r) (h₂ : r ≤ 2 * ε) :
    r ^ b ≤ 2 ^ |b| * ε ^ b := by
  have hρ : 1 ≤ r / ε := (one_le_div₀ hε).2 h₁
  have hr : r = r / ε * ε := by field_simp
  rw [hr, Real.mul_rpow (zero_le_one.trans hρ) hε.le]
  gcongr
  exact (Real.rpow_le_rpow_of_exponent_le hρ (le_abs_self b)).trans
    (Real.rpow_le_rpow (zero_le_one.trans hρ) ((div_le_iff₀ hε).2 h₂) (abs_nonneg b))

/-- Stokes' theorem on a rectangle for a form with finitely many singular points inside. -/
theorem integral_le_sides_of_finset {b s₁ s₂ t₁ t₂ : ℝ} (hb : 0 < b) (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂)
    (Z : Finset (ℝ × ℝ)) : (∀ z ∈ Z, z ∈ Ioo s₁ s₂ ×ˢ Ioo t₁ t₂) →
    ∀ (β : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ) (g : ℝ × ℝ → ℝ),
    (∀ x ∈ Icc s₁ s₂ ×ˢ Icc t₁ t₂, x ∉ Z → ContDiffAt ℝ 1 β x) →
    (∀ z ∈ Z, ∃ C, ∀ᶠ x in 𝓝[≠] z, ‖β x‖ ≤ C * ‖x - z‖ ^ (b - 1)) →
    IntegrableOn g (Icc s₁ s₂ ×ˢ Icc t₁ t₂) →
    (∀ x ∈ Icc s₁ s₂ ×ˢ Icc t₁ t₂, x ∉ Z →
      g x ≤ fderiv ℝ β x (1, 0) (0, 1) - fderiv ℝ β x (0, 1) (1, 0)) →
    ∫ x in Icc s₁ s₂ ×ˢ Icc t₁ t₂, g x ≤ sides β s₁ s₂ t₁ t₂ := by
  induction Z using Finset.induction_on with
  | empty =>
    intro _ β g hβ _ hg h
    exact integral_le_sides hs ht (fun x hx => hβ x hx (Finset.notMem_empty x)) hg
      fun x hx => h x hx (Finset.notMem_empty x)
  | insert z Z hz ih =>
    intro hZ β g hβ hC hg h
    obtain ⟨M, hM, hη⟩ := exists_cutOff z
    choose! η hη1 hη2 hη3 hη4 hη5 hη6 using hη
    obtain ⟨C, hC'⟩ := hC z (Finset.mem_insert_self z Z)
    set R := Icc s₁ s₂ ×ˢ Icc t₁ t₂ with hR
    let K (ε : ℝ) : ℝ := 2 * (M / ε) * (|C| * (2 ^ |b - 1| * ε ^ (b - 1)))
    let D : ℝ := 2 * M * |C| * 2 ^ |b - 1| * 16
    have hnear : ∀ᶠ x in 𝓝 z, x ∈ Ioo s₁ s₂ ×ˢ Ioo t₁ t₂ ∧ x ∉ Z ∧
        (x ≠ z → ‖β x‖ ≤ C * ‖x - z‖ ^ (b - 1)) := by
      filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds (hZ z (Finset.mem_insert_self z Z)),
        Z.finite_toSet.isClosed.isOpen_compl.mem_nhds hz, eventually_nhdsWithin_iff.1 hC'] with
        x h1 h2 h3 using ⟨h1, h2, h3⟩
    obtain ⟨r, hr, hrx⟩ := Metric.eventually_nhds_iff.1 hnear
    have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∫ x in R, η ε x * g x ≤ sides β s₁ s₂ t₁ t₂ + D * ε ^ b := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos hr)] with ε hε
      have hε0 : 0 < ε := hε.1
      have hεr : 2 * ε < r := by linarith [hε.2]
      have hK : 0 ≤ K ε := by positivity
      have hside (x : ℝ × ℝ) (hx : x ∉ Ioo s₁ s₂ ×ˢ Ioo t₁ t₂) : η ε x = 1 := by
        refine hη4 ε hε0 x ?_
        by_contra! hcon
        exact hx (hrx (by rw [dist_eq_norm]; linarith)).1
      have hzero : (fun x => η ε x • β x) =ᶠ[𝓝 z] 0 := by
        filter_upwards [hη3 ε hε0] with x hx
        simp [hx]
      have hball : MeasurableSet (closedBall z (2 * ε)) := isClosed_closedBall.measurableSet
      have hint : IntegrableOn (fun x => η ε x * g x) R := by
        refine hg.bdd_mul (c := 1) (hη1 ε hε0).continuous.aestronglyMeasurable
          (.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hη2 ε hε0 x).1]
        exact (hη2 ε hε0 x).2
      have hind : IntegrableOn (fun x => (closedBall z (2 * ε)).indicator (fun _ => K ε) x) R :=
        ((integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator hball).integrableOn
      have main := ih (fun z' hz' => hZ z' (Finset.mem_insert_of_mem hz')) (fun x => η ε x • β x)
        (fun x => η ε x * g x - (closedBall z (2 * ε)).indicator (fun _ => K ε) x) ?_ ?_
        (hint.sub hind) ?_
      · have hsides : sides (fun x => η ε x • β x) s₁ s₂ t₁ t₂ = sides β s₁ s₂ t₁ t₂ := by
          have h1 (t : ℝ) : η ε (s₁, t) = 1 := hside _ (by simp)
          have h2 (t : ℝ) : η ε (s₂, t) = 1 := hside _ (by simp)
          have h3 (s : ℝ) : η ε (s, t₁) = 1 := hside _ (by simp)
          have h4 (s : ℝ) : η ε (s, t₂) = 1 := hside _ (by simp)
          simp only [sides, h1, h2, h3, h4, one_smul]
        rw [integral_sub hint hind, hsides] at main
        have hvol : ∫ x in R, (closedBall z (2 * ε)).indicator (fun _ => K ε) x ≤ D * ε ^ b := by
          refine (setIntegral_le_integral ((integrableOn_const
            measure_closedBall_lt_top.ne).integrable_indicator hball) (.of_forall fun x =>
              indicator_nonneg (fun _ _ => hK) x)).trans ?_
          rw [integral_indicator hball, setIntegral_const, smul_eq_mul, ← closedBall_prod_same,
            Measure.volume_eq_prod, measureReal_prod_prod,
            Real.volume_real_closedBall (by positivity),
            Real.volume_real_closedBall (by positivity)]
          have : ε ^ b = ε ^ (b - 1) * ε := by
            rw [← Real.rpow_add_one hε0.ne', sub_add_cancel]
          refine le_of_eq ?_
          simp only [K, D, this]
          field_simp
          norm_num
          ring
        linarith
      · intro x hx hxZ
        rcases eq_or_ne x z with rfl | hxz
        · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq hzero
        · exact (hη1 ε hε0).contDiffAt.smul (hβ x hx (by simp [hxz, hxZ]))
      · intro z' hz'
        obtain ⟨C', h'⟩ := hC z' (Finset.mem_insert_of_mem hz')
        refine ⟨C', h'.mono fun x hx => le_trans ?_ hx⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hη2 ε hε0 x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hη2 ε hε0 x).2
      · intro x hx hxZ
        rcases eq_or_ne x z with rfl | hxz
        · have : η ε x = 0 := (hη3 ε hε0).self_of_nhds
          rw [hzero.fderiv_eq, this, indicator_of_mem (mem_closedBall_self (by positivity))]
          have h0 : fderiv ℝ (0 : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ) x = 0 := fderiv_const_apply 0
          simp only [h0]
          simpa using hK
        · have hxZ' : x ∉ insert z Z := by simp [hxz, hxZ]
          have hd := ((hη1 ε hε0).differentiable one_ne_zero x).hasFDerivAt.smul
            ((hβ x hx hxZ').differentiableAt one_ne_zero).hasFDerivAt
          have hd' : fderiv ℝ (fun x => η ε x • β x) x =
              η ε x • fderiv ℝ β x + (fderiv ℝ (η ε) x).smulRight (β x) := hd.fderiv
          have h1 := mul_le_mul_of_nonneg_left (h x hx hxZ') (hη2 ε hε0 x).1
          have h2 : |fderiv ℝ (η ε) x (1, 0) * β x (0, 1)| ≤ ‖fderiv ℝ (η ε) x‖ * ‖β x‖ := by
            rw [abs_mul]
            gcongr
            · simpa using (fderiv ℝ (η ε) x).le_opNorm (1, 0)
            · simpa using (β x).le_opNorm (0, 1)
          have h3 : |fderiv ℝ (η ε) x (0, 1) * β x (1, 0)| ≤ ‖fderiv ℝ (η ε) x‖ * ‖β x‖ := by
            rw [abs_mul]
            gcongr
            · simpa using (fderiv ℝ (η ε) x).le_opNorm (0, 1)
            · simpa using (β x).le_opNorm (1, 0)
          have h4 : 2 * (‖fderiv ℝ (η ε) x‖ * ‖β x‖) ≤
              (closedBall z (2 * ε)).indicator (fun _ => K ε) x := by
            rcases eq_or_ne (fderiv ℝ (η ε) x) 0 with h0 | h0
            · simpa [h0] using indicator_nonneg (fun _ _ => hK) x
            · obtain ⟨h5, h6⟩ := hη6 ε hε0 x h0
              rw [indicator_of_mem (by rwa [mem_closedBall, dist_eq_norm])]
              have h7 := (hrx (y := x) (by rw [dist_eq_norm]; linarith)).2.2 hxz
              simp only [K, mul_assoc]
              gcongr
              · exact hη5 ε hε0 x
              · refine h7.trans ?_
                gcongr
                · exact le_abs_self C
                · exact rpow_le_mul_rpow _ hε0 h5 h6
          rw [hd']
          simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
          linarith [abs_le.1 h2, abs_le.1 h3]
    have hlim : Tendsto (fun ε => ∫ x in R, η ε x * g x) (𝓝[>] 0) (𝓝 (∫ x in R, g x)) := by
      have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
      refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖) ?_ ?_ hg.norm ?_
      · filter_upwards [hpos] with ε hε
        exact (hη1 ε hε).continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable
      · filter_upwards [hpos] with ε hε
        refine .of_forall fun x => ?_
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hη2 ε hε x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hη2 ε hε x).2
      · have hz : ∀ᵐ x ∂volume.restrict R, x ≠ z :=
          ae_restrict_of_ae (by simp [ae_iff, Measure.volume_eq_prod])
        filter_upwards [hz] with x hx
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (half_pos (norm_pos_iff.2 (sub_ne_zero.2 hx)))] with ε hε
        rw [hη4 ε hε.1 x (by linarith [hε.2]), one_mul]
    have hlim' : Tendsto (fun ε : ℝ => sides β s₁ s₂ t₁ t₂ + D * ε ^ b) (𝓝[>] 0)
        (𝓝 (sides β s₁ s₂ t₁ t₂)) := by
      have h0 : Tendsto (fun ε : ℝ => ε ^ b) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow hb.ne'] using
          ((Real.continuousAt_rpow_const 0 b (Or.inr hb.le)).tendsto.mono_left nhdsWithin_le_nhds)
      simpa using (h0.const_mul D).const_add (sides β s₁ s₂ t₁ t₂)
    exact le_of_tendsto_of_tendsto hlim hlim' key

/-- **Stokes' theorem on a cylinder** for forms with isolated singular points. -/
theorem integral_le_sub_of_extDeriv {β : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ} {g : ℝ × ℝ → ℝ} {b s₁ s₂ : ℝ}
    (hb : 0 < b) (hs : s₁ ≤ s₂) (hp : ∀ s t, β (s, t + 1) = β (s, t) ∧ g (s, t + 1) = g (s, t))
    (hβ : ∀ x : ℝ × ℝ, x.1 ∈ Icc s₁ s₂ → ∃ C, ∀ᶠ x' in 𝓝[≠] x,
      ContDiffAt ℝ 1 β x' ∧ ‖β x'‖ ≤ C * ‖x' - x‖ ^ (b - 1))
    (h12 : ∀ t, ContDiffAt ℝ 1 β (s₁, t) ∧ ContDiffAt ℝ 1 β (s₂, t))
    (hg : IntegrableOn g (Icc s₁ s₂ ×ˢ Icc 0 1))
    (h : ∀ x : ℝ × ℝ, x.1 ∈ Icc s₁ s₂ → ContDiffAt ℝ 1 β x →
      g x ≤ fderiv ℝ β x (1, 0) (0, 1) - fderiv ℝ β x (0, 1) (1, 0)) :
    ∫ x in Icc s₁ s₂ ×ˢ Icc 0 1, g x ≤
      (∫ t in (0 : ℝ)..1, β (s₂, t) (0, 1)) - ∫ t in (0 : ℝ)..1, β (s₁, t) (0, 1) := by
  let S : Set (ℝ × ℝ) := {x | ¬ContDiffAt ℝ 1 β x}
  have hsub (x : ℝ × ℝ) : x - (0, 1) = (x.1, x.2 - 1) := by ext <;> simp
  have hfin : (S ∩ Icc s₁ s₂ ×ˢ Icc (0 : ℝ) 2).Finite := by
    by_contra hinf
    obtain ⟨x, hx, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
      (isCompact_Icc.prod isCompact_Icc) inter_subset_right
    obtain ⟨C, hC⟩ := hβ x hx.1
    obtain ⟨x', hx', hx''⟩ := ((accPt_iff_frequently_nhdsNE.1 hacc).and_eventually hC).exists
    exact hx'.1 hx''.1
  obtain ⟨t₀, ht₀, ht₀'⟩ := (Ioo_infinite (zero_lt_one (α := ℝ))).exists_notMem_finite
    (hfin.image Prod.snd)
  have hshift (s t : ℝ) (hst : ContDiffAt ℝ 1 β (s, t)) : ContDiffAt ℝ 1 β (s, t + 1) := by
    have h1 : β = fun x => β (x - (0, 1)) := funext fun x => by
      simpa [hsub] using (hp x.1 (x.2 - 1)).1
    rw [h1]
    exact ContDiffAt.comp (s, t + 1) (by simpa using hst) (by fun_prop)
  have hZfin : (S ∩ Icc s₁ s₂ ×ˢ Icc t₀ (t₀ + 1)).Finite := hfin.subset fun x hx =>
    ⟨hx.1, hx.2.1, ht₀.1.le.trans hx.2.2.1, hx.2.2.2.trans (by linarith [ht₀.2])⟩
  have hreg (s : ℝ) (hs' : s ∈ Icc s₁ s₂) : ContDiffAt ℝ 1 β (s, t₀) := by
    by_contra hcon
    exact ht₀' ⟨(s, t₀), ⟨hcon, hs', ht₀.1.le, by linarith [ht₀.2]⟩, rfl⟩
  have hg' : IntegrableOn g (Icc s₁ s₂ ×ˢ Icc t₀ (t₀ + 1)) := by
    have h1 : IntegrableOn g ((fun x => x - (0, 1)) ⁻¹' (Icc s₁ s₂ ×ˢ Icc (0 : ℝ) 1)) := by
      rw [show g = g ∘ fun x => x - (0, 1) from funext fun x => by
        simpa [hsub] using (hp x.1 (x.2 - 1)).2]
      rw [Measure.volume_eq_prod] at hg ⊢
      exact ((measurePreserving_sub_right _ (0, 1)).integrableOn_comp_preimage
        (MeasurableEquiv.subRight _).measurableEmbedding).2 hg
    refine (hg.union h1).mono_set fun x hx => ?_
    rcases le_total x.2 1 with h2 | h2
    · exact .inl ⟨hx.1, ht₀.1.le.trans hx.2.1, h2⟩
    · exact .inr ⟨by simpa using hx.1, by simpa using h2,
        by simpa using hx.2.2.trans (by linarith [ht₀.2])⟩
  have main := integral_le_sides_of_finset hb hs (le_add_of_nonneg_right zero_le_one)
    (t₁ := t₀) hZfin.toFinset (fun z hz => ?_) β g (fun x hx hxZ => ?_) (fun z hz => ?_) hg'
    (fun x hx hxZ => ?_)
  · have h1 : ∫ x in Icc s₁ s₂ ×ˢ Icc t₀ (t₀ + 1), g x = ∫ x in Icc s₁ s₂ ×ˢ Icc 0 1, g x := by
      rw [Measure.volume_eq_prod] at hg hg' ⊢
      rw [setIntegral_prod _ hg, setIntegral_prod _ hg']
      congr 1 with s
      have := Function.Periodic.intervalIntegral_add_eq (f := fun t => g (s, t))
        (fun t => (hp s t).2) t₀ 0
      rwa [zero_add, intervalIntegral.integral_of_le (by simp),
        intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
        ← integral_Icc_eq_integral_Ioc] at this
    have h2 (s : ℝ) : ∫ t in t₀..t₀ + 1, β (s, t) (0, 1) = ∫ t in (0 : ℝ)..1, β (s, t) (0, 1) := by
      have := Function.Periodic.intervalIntegral_add_eq (f := fun t => β (s, t) (0, 1))
        (T := 1) (fun t => by simp only [(hp s t).1]) t₀ 0
      rwa [zero_add] at this
    simpa only [h1, sides, h2, (hp _ _).1, sub_self, sub_zero] using main
  · obtain ⟨hz1, hz2, hz3⟩ := hZfin.mem_toFinset.1 hz
    refine ⟨⟨hz2.1.lt_of_ne fun h1 => hz1 ?_, hz2.2.lt_of_ne fun h1 => hz1 ?_⟩,
      hz3.1.lt_of_ne fun h1 => hz1 ?_, hz3.2.lt_of_ne fun h1 => hz1 ?_⟩
    · simpa [h1] using (h12 z.2).1
    · simpa [← h1] using (h12 z.2).2
    · simpa [h1] using hreg z.1 hz2
    · simpa [← h1] using hshift z.1 t₀ (hreg z.1 hz2)
  · by_contra hcon
    exact hxZ (hZfin.mem_toFinset.2 ⟨hcon, hx⟩)
  · obtain ⟨C, hC⟩ := hβ z (hZfin.mem_toFinset.1 hz).2.1
    exact ⟨C, hC.mono fun x hx => hx.2⟩
  · refine h x hx.1 ?_
    by_contra hcon
    exact hxZ (hZfin.mem_toFinset.2 ⟨hcon, hx⟩)

end EmbeddedContact.Ends
