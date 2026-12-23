/-
Smooth maps with compact support are dense among maps of the plane with weak partials in `L^p`.
-/
import Canon.Lemmas.FloerAnalysis.LP.Mollify
import Canon.Lemmas.FloerAnalysis.LP.WeakMultiplier

/-!
# Density on the plane

A map of the plane in `L^p`, `1 ≤ p < ∞`, with weak partial derivatives in `L^p` is the limit, with
both derivatives, of smooth maps with compact support: cut off at large radius, then mollify.

## Main results

* `FloerAnalysis.LP.tendsto_eLpNorm_zero_of_dominated`
* `FloerAnalysis.LP.exists_contDiff_tendsto_plane`
-/

open MeasureTheory Filter Set Metric
open scoped Topology ENNReal ContDiff Convolution

noncomputable section

namespace FloerAnalysis.LP

/-- Dominated convergence in `L^p`, for finite `p`. -/
theorem tendsto_eLpNorm_zero_of_dominated {α E F : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {p : ℝ≥0∞} (hp : p ≠ 0)
    (hp' : p ≠ (⊤ : ℝ≥0∞)) {f : ℕ → α → E} {g : α → F}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : MemLp g p μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ ‖g x‖)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) p μ) atTop (𝓝 0) := by
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp']
  have h : Tendsto (fun n => ∫⁻ x, ‖f n x‖ₑ ^ p.toReal ∂μ) atTop (𝓝 (∫⁻ _, (0 : ℝ≥0∞) ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun x => ‖g x‖ₑ ^ p.toReal)
      (fun n => (hf n).enorm.pow_const _)
      (fun n => (hb n).mono fun x hx => ENNReal.rpow_le_rpow ?_ hr.le) ?_ ?_
    · rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hx
    · exact (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp hp' hg.2).ne
    · filter_upwards [hlim] with x hx
      have h0 := ((ENNReal.continuous_rpow_const (y := p.toReal)).tendsto _).comp hx.enorm
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hr] using h0
  rw [lintegral_zero] at h
  have h1 := ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto _).comp h
  simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (inv_pos.2 hr)] using h1

variable {V : Type*} [NormedAddCommGroup V] {p : ℝ≥0∞}

/-- Maps converging in `L^p` after a first approximation and near it after a second one converge
to the target. -/
theorem tendsto_eLpNorm_sub_of_near {μ : Measure (ℝ × ℝ)} (hp : 1 ≤ p)
    {a b : ℕ → ℝ × ℝ → V} {c : ℝ × ℝ → V} (ha : ∀ n, AEStronglyMeasurable (a n) μ)
    (hb : ∀ n, AEStronglyMeasurable (b n) μ) (hc : AEStronglyMeasurable c μ)
    (h₁ : ∀ n : ℕ, eLpNorm (a n - b n) p μ ≤ ((n : ℝ≥0∞) + 1)⁻¹)
    (h₂ : Tendsto (fun n => eLpNorm (b n - c) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (a n - c) p μ) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have h3 : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹ + eLpNorm (b n - c) p μ) atTop (𝓝 0) := by
    simpa using h0.add h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun n => zero_le)
    fun n => ?_
  calc eLpNorm (a n - c) p μ = eLpNorm ((a n - b n) + (b n - c)) p μ := by
        rw [sub_add_sub_cancel]
    _ ≤ eLpNorm (a n - b n) p μ + eLpNorm (b n - c) p μ :=
        eLpNorm_add_le ((ha n).sub (hb n)) ((hb n).sub hc) hp
    _ ≤ _ := add_le_add (h₁ n) le_rfl

variable [NormedSpace ℝ V] [CompleteSpace V]

/-- **Density on the plane.** A map in `L^p` of the plane with weak partial derivatives in `L^p` is
the limit, with both derivatives, of smooth maps with compact support. -/
theorem exists_contDiff_tendsto_plane (hp : 1 ≤ p) (hp' : p ≠ (⊤ : ℝ≥0∞))
    {u u₁ u₂ : ℝ × ℝ → V} (hu : MemLp u p volume) (hu₁ : MemLp u₁ p volume)
    (hu₂ : MemLp u₂ p volume) (h₁ : HasWeakPartial univ (1, 0) u u₁)
    (h₂ : HasWeakPartial univ (0, 1) u u₂) :
    ∃ a : ℕ → ℝ × ℝ → V, (∀ n, ContDiff ℝ ∞ (a n) ∧ HasCompactSupport (a n)) ∧
      Tendsto (fun n => eLpNorm (a n - u) p volume) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm ((fun x => fderiv ℝ (a n) x (1, 0)) - u₁) p volume) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm ((fun x => fderiv ℝ (a n) x (0, 1)) - u₂) p volume) atTop
        (𝓝 0) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  let ρ : ContDiffBump (0 : ℝ × ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨M, hM⟩ :=
    ((ρ.contDiff (n := ⊤)).continuous_fderiv (by simp)).bounded_above_of_compact_support
    (ρ.hasCompactSupport.fderiv ℝ)
  set ρn : ℕ → ℝ × ℝ → ℝ := fun n x => ρ (((n : ℝ) + 1)⁻¹ • x) with hρn
  have hρd : ∀ n, ContDiff ℝ ∞ (ρn n) := fun n =>
    (ρ.contDiff (n := ⊤)).comp (contDiff_id.const_smul _)
  have hρc : ∀ n, HasCompactSupport (ρn n) := fun n =>
    ρ.hasCompactSupport.comp_smul (by positivity)
  have hρ1 : ∀ x : ℝ × ℝ, ∀ᶠ n in atTop, ρn n x = 1 := fun x => by
    obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
    filter_upwards [eventually_ge_atTop N] with n hn
    refine ρ.one_of_mem_closedBall ?_
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    show ((n : ℝ) + 1)⁻¹ * ‖x‖ ≤ 1
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  have hρd' : ∀ n x v,
      fderiv ℝ (ρn n) x v = fderiv ℝ ρ (((n : ℝ) + 1)⁻¹ • x) (((n : ℝ) + 1)⁻¹ • v) :=
    fun n x v => by
      have h : HasFDerivAt (ρn n) ((fderiv ℝ ρ (((n : ℝ) + 1)⁻¹ • x)).comp
          (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ))) x :=
        ((ρ.contDiff (n := ⊤)).differentiable (by simp) _).hasFDerivAt.comp x
          ((hasFDerivAt_id (𝕜 := ℝ) x).fun_const_smul (((n : ℝ) + 1)⁻¹))
      rw [h.fderiv]
      rfl
  have hcut : ∀ {v : ℝ × ℝ} {g : ℝ × ℝ → V}, MemLp g p volume → HasWeakPartial univ v u g →
      (∀ n, HasWeakPartial univ v (fun x => ρn n x • u x)
        (fun x => ρn n x • g x + fderiv ℝ (ρn n) x v • u x)) ∧
      (∀ n, MemLp (fun x => ρn n x • g x + fderiv ℝ (ρn n) x v • u x) p volume) ∧
      Tendsto (fun n => eLpNorm ((fun x => ρn n x • g x + fderiv ℝ (ρn n) x v • u x) - g) p volume)
        atTop (𝓝 0) := by
    intro v g hg hw
    have hcont : ∀ n, Continuous fun x => fderiv ℝ (ρn n) x v := fun n =>
      ((hρd n).continuous_fderiv (by simp)).clm_apply continuous_const
    have hbd : ∀ n x, |fderiv ℝ (ρn n) x v| ≤ ((n : ℝ) + 1)⁻¹ * (M * ‖v‖) := fun n x => by
      rw [hρd', ← Real.norm_eq_abs]
      refine ((fderiv ℝ ρ _).le_of_opNorm_le (hM _) _).trans (le_of_eq ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      ring
    refine ⟨fun n => ?_, fun n => ?_, ?_⟩
    · exact hasWeakPartial_smul MeasurableSet.univ subset_rfl isClosed_univ (by simp) (hρd n)
        (fun x hx => absurd (mem_univ x) hx) (by simpa using hu.locallyIntegrable hp) hw
    · refine MemLp.add (hg.of_le ((hρd n).continuous.aestronglyMeasurable.smul hg.1)
        (Eventually.of_forall fun x => ?_)) (MemLp.of_le_mul (c := ((n : ℝ) + 1)⁻¹ * (M * ‖v‖)) hu
          ((hcont n).aestronglyMeasurable.smul hu.1) (Eventually.of_forall fun x => ?_))
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ρ.nonneg]
        exact mul_le_of_le_one_left (norm_nonneg _) ρ.le_one
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hbd n x) (norm_nonneg _)
    · have t1 : Tendsto (fun n => eLpNorm (fun x => (ρn n x - 1) • g x) p volume) atTop (𝓝 0) := by
        refine tendsto_eLpNorm_zero_of_dominated hp0 hp' (g := g)
          (fun n => ((hρd n).continuous.sub continuous_const).aestronglyMeasurable.smul hg.1) hg
          (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
        · rw [norm_smul, Real.norm_eq_abs]
          refine mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨?_, ?_⟩)
          · linarith [(ρ.nonneg : 0 ≤ ρn n x)]
          · linarith [(ρ.le_one : ρn n x ≤ 1)]
        · exact tendsto_const_nhds.congr' ((hρ1 x).mono fun n hn => by simp [hn])
      have t2 : Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (ρn n) x v • u x) p volume)
          atTop (𝓝 0) := by
        refine tendsto_eLpNorm_zero_of_dominated hp0 hp' (g := fun x => (M * ‖v‖) • u x)
          (fun n => (hcont n).aestronglyMeasurable.smul hu.1) (hu.const_smul _)
          (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
        · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_right ((hbd n x).trans ?_) (norm_nonneg _)
          have hn1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
          have hMv : 0 ≤ M * ‖v‖ := mul_nonneg ((norm_nonneg _).trans (hM 0)) (norm_nonneg _)
          rw [abs_of_nonneg hMv]
          exact mul_le_of_le_one_left hMv hn1
        · refine squeeze_zero_norm (fun n => ?_)
            (a := fun n : ℕ => ((n : ℝ) + 1)⁻¹ * (M * ‖v‖ * ‖u x‖)) ?_
          · rw [norm_smul, Real.norm_eq_abs, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hbd n x) (norm_nonneg _)
          · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
              (M * ‖v‖ * ‖u x‖)
      have hsum := t1.add t2
      rw [add_zero] at hsum
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun n => zero_le)
        fun n => ?_
      have he : (fun x => ρn n x • g x + fderiv ℝ (ρn n) x v • u x) - g =
          (fun x => (ρn n x - 1) • g x) + fun x => fderiv ℝ (ρn n) x v • u x := by
        funext x
        simp only [Pi.sub_apply, Pi.add_apply, sub_smul, one_smul]
        abel
      rw [he]
      exact eLpNorm_add_le
        (((hρd n).continuous.sub continuous_const).aestronglyMeasurable.smul hg.1)
        ((hcont n).aestronglyMeasurable.smul hu.1) hp
  obtain ⟨hw₁, hm₁, ht₁⟩ := hcut hu₁ h₁
  obtain ⟨hw₂, hm₂, ht₂⟩ := hcut hu₂ h₂
  set w : ℕ → ℝ × ℝ → V := fun n x => ρn n x • u x with hwdef
  have hm₀ : ∀ n, MemLp (w n) p volume := fun n =>
    hu.of_le ((hρd n).continuous.aestronglyMeasurable.smul hu.1) (Eventually.of_forall fun x => by
      rw [hwdef, norm_smul, Real.norm_eq_abs, abs_of_nonneg ρ.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) ρ.le_one)
  have ht₀ : Tendsto (fun n => eLpNorm (w n - u) p volume) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_zero_of_dominated hp0 hp' (g := u) (fun n => (hm₀ n).1.sub hu.1) hu
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [Pi.sub_apply, hwdef, show ρn n x • u x - u x = (ρn n x - 1) • u x by
        rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
      refine mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨?_, ?_⟩)
      · linarith [(ρ.nonneg : 0 ≤ ρn n x)]
      · linarith [(ρ.le_one : ρn n x ≤ 1)]
    · exact tendsto_const_nhds.congr' ((hρ1 x).mono fun n hn => by simp [hwdef, hn])
  set φ : ℕ → ContDiffBump (0 : ℝ × ℝ) := fun j =>
    ⟨((j : ℝ) + 1)⁻¹, 2 * ((j : ℝ) + 1)⁻¹, by positivity,
      lt_mul_of_one_lt_left (by positivity) one_lt_two⟩
  have hφ : Tendsto (fun j => (φ j).rOut) atTop (𝓝 0) := by
    simpa [φ] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  set mol : ℕ → (ℝ × ℝ → V) → ℝ × ℝ → V := fun j f =>
    (φ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f with hmol
  have hsel : ∀ n : ℕ, ∃ j,
      eLpNorm (mol j (w n) - w n) p volume ≤ ((n : ℝ≥0∞) + 1)⁻¹ ∧
      eLpNorm (mol j (fun x => ρn n x • u₁ x + fderiv ℝ (ρn n) x (1, 0) • u x) -
        fun x => ρn n x • u₁ x + fderiv ℝ (ρn n) x (1, 0) • u x) p volume ≤ ((n : ℝ≥0∞) + 1)⁻¹ ∧
      eLpNorm (mol j (fun x => ρn n x • u₂ x + fderiv ℝ (ρn n) x (0, 1) • u x) -
        fun x => ρn n x • u₂ x + fderiv ℝ (ρn n) x (0, 1) • u x) p volume ≤ ((n : ℝ≥0∞) + 1)⁻¹ := by
    intro n
    have hε : (0 : ℝ≥0∞) < ((n : ℝ≥0∞) + 1)⁻¹ := ENNReal.inv_pos.2 (by simp)
    exact ((ENNReal.tendsto_nhds_zero.1 (tendsto_eLpNorm_normed_convolution_sub hφ hp hp' (hm₀ n)) _
      hε).and ((ENNReal.tendsto_nhds_zero.1 (tendsto_eLpNorm_normed_convolution_sub hφ hp hp'
        (hm₁ n)) _ hε).and (ENNReal.tendsto_nhds_zero.1
          (tendsto_eLpNorm_normed_convolution_sub hφ hp hp' (hm₂ n)) _ hε))).exists
  choose j hj₀ hj₁ hj₂ using hsel
  have hk : ∀ n, ContDiff ℝ ∞ ((φ (j n)).normed volume) := fun n =>
    (φ (j n)).contDiff_normed (n := ⊤)
  have hsm : ∀ (n : ℕ) (f : ℝ × ℝ → V), MemLp f p volume → ContDiff ℝ ∞ (mol (j n) f) :=
    fun n f hf => (φ (j n)).hasCompactSupport_normed.contDiff_convolution_left (n := ⊤)
      (ContinuousLinearMap.lsmul ℝ ℝ) (hk n) (hf.locallyIntegrable hp)
  have hder : ∀ {v : ℝ × ℝ} {g : ℕ → ℝ × ℝ → V}, (∀ n, HasWeakPartial univ v (w n) (g n)) →
      ∀ n, (fun x => fderiv ℝ (mol (j n) (w n)) x v) = mol (j n) (g n) :=
    fun hw n => funext fun x =>
    fderiv_convolution_eq_convolution_of_weak ((hm₀ n).locallyIntegrable hp)
      (fun φ hφ hφc => by simpa using (hw n φ hφ hφc (by simp)).2.2)
      (hk n) (φ (j n)).hasCompactSupport_normed x
  refine ⟨fun n => mol (j n) (w n), fun n => ⟨hsm n _ (hm₀ n), ?_⟩,
    tendsto_eLpNorm_sub_of_near hp (fun n => (hsm n _ (hm₀ n)).continuous.aestronglyMeasurable)
      (fun n => (hm₀ n).1) hu.1 hj₀ ht₀, ?_, ?_⟩
  · exact (φ (j n)).hasCompactSupport_normed.convolution _
      ((hρc n).smul_right)
  · simp only [hder hw₁]
    exact tendsto_eLpNorm_sub_of_near hp
      (fun n => (hsm n _ (hm₁ n)).continuous.aestronglyMeasurable)
      (fun n => (hm₁ n).1) hu₁.1 hj₁ ht₁
  · simp only [hder hw₂]
    exact tendsto_eLpNorm_sub_of_near hp
      (fun n => (hsm n _ (hm₂ n)).continuous.aestronglyMeasurable)
      (fun n => (hm₂ n).1) hu₂.1 hj₂ ht₂

end FloerAnalysis.LP
