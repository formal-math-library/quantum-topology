/-
Sizes of sections on the strip which are bounded along solutions.
-/
import Canon.Lemmas.FloerAnalysis.LP.Ehrling
import Canon.Lemmas.FloerAnalysis.SquareStrip.SquareRealisation
import Canon.Lemmas.FurtherProofs.SingularSigns.ReadTransport

/-!
# Sizes of sections on the strip

Sections on the strip are embedded in square integrable paths, whose norm does not bound the values
at points.  The norm in `W^{1,4}` does.  Along solutions of the normal forms it is bounded by the
norm of the path, and values at points are bounded by the path near them, up to small multiples of
the norm in `W^{1,4}`.

## Main definitions

* `FloerAnalysis.Orientation.sectionSize d`: the size of sections.
* `FloerAnalysis.Orientation.targetSize d`: the size of right-hand sides.

## Main results

* `FloerAnalysis.Orientation.hasGain_modelOperator`: solutions gain a derivative.
* `FloerAnalysis.Orientation.exists_norm_apply_le_cutPath`: values at points.
* `FloerAnalysis.Orientation.areControlled_stripForms`: evaluations are controlled.
-/

open scoped ContDiff ENNReal NNReal BoundedContinuousFunction
open Set Filter MeasureTheory HeegaardFloer
open FurtherProofs.InstantonKnot (SquarePaths timeGreen isGreen_timeGreen cutPath coeFn_cutPath
  cutPath_one)

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

private theorem sq_eLpNorm_two {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) (f : α → E) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) two_ne_zero

/-- Functions on the strip and their paths in `L²`. -/
theorem eLpNorm_two_le (f : targetSubmodule d) : eLpNorm (f : ℝ × ℝ → Fin d → ℂ) 2 stripVolume ≤
    ‖((hermitian d).symm : EuclideanSpace ℂ (Fin d) →L[ℝ] (Fin d → ℂ))‖ₑ * ‖stripPath f‖ₑ := by
  set c := ‖((hermitian d).symm : EuclideanSpace ℂ (Fin d) →L[ℝ] (Fin d → ℂ))‖ₑ
  have h1 : ∫⁻ p, ‖(f : ℝ × ℝ → Fin d → ℂ) p‖ₑ ^ 2 ∂stripVolume =
      ∫⁻ t, ∫⁻ s in Icc (0 : ℝ) 1, ‖(f : ℝ × ℝ → Fin d → ℂ) (s, t)‖ₑ ^ 2 := by
    have h2 : AEMeasurable (fun p => ‖(f : ℝ × ℝ → Fin d → ℂ) p‖ₑ ^ 2) stripVolume :=
      (memLp_of_mem_stripTargets ENNReal.ofNat_ne_top f.2 (p := 2)).1.enorm.pow_const 2
    rw [stripVolume, Measure.volume_eq_prod] at h2 ⊢
    rw [setLIntegral_prod_symm _ h2, setLIntegral_univ]
  have h2 (t : ℝ) : ∫⁻ s in Icc (0 : ℝ) 1, ‖(f : ℝ × ℝ → Fin d → ℂ) (s, t)‖ₑ ^ 2 ≤
      c ^ 2 * ‖stripSlice f t‖ₑ ^ 2 := by
    rw [Lp.enorm_def, sq_eLpNorm_two, ← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_mono_ae ?_
    filter_upwards [coeFn_stripSlice f t] with s h3
    rw [h3, ← mul_pow]
    refine pow_le_pow_left' (Eq.trans_le ?_ (ContinuousLinearMap.le_opENorm
      ((hermitian d).symm : EuclideanSpace ℂ (Fin d) →L[ℝ] (Fin d → ℂ)) _)) 2
    exact congrArg enorm ((hermitian d).symm_apply_apply _).symm
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [sq_eLpNorm_two, h1, mul_pow, Lp.enorm_def, sq_eLpNorm_two,
    ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono_ae ?_
  filter_upwards [coeFn_stripPath f] with t h3
  rw [h3]
  exact h2 t

/-- Sections are bounded by their norm in `W^{1,4}`. -/
private theorem exists_norm_apply_le (d : ℕ) : ∃ K : ℝ≥0, ∀ (u : sectionSubmodule d),
    ∀ p ∈ strip, ‖(u : ℝ × ℝ → Fin d → ℂ) p‖ ≤ K * ‖(realisation d).emb u‖ := by
  obtain ⟨⟨C, hC⟩, -⟩ := CR.hasEquicontinuousReps (d := d) two_lt_four four_ne_top
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  refine ⟨C.toNNReal, fun u p hp => ?_⟩
  have h1 := hC ((realisation d).emb u) p hp
  rw [show CR.rep ((realisation d).emb u) = u from rep_sectionEmb four_ne_top u] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg _))

/-- Sections in `L⁴` are bounded by their paths and a small multiple of their norm in `W^{1,4}`. -/
private theorem exists_norm_tgt_le (d : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ C, 0 ≤ C ∧
    ∀ u : sectionSubmodule d, ‖(realisation d).tgt (Submodule.inclusion sectionSubmodule_le u)‖ ≤
      ε * ‖(realisation d).emb u‖ + C * ‖sectionPath d u‖ := by
  obtain ⟨K, hK⟩ := exists_norm_apply_le d
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_of_ae_le (F := Fin d → ℂ) (α := ℝ × ℝ) two_lt_four
    four_ne_top K (ε := ⟨ε, hε.le⟩) hε
  set c := ‖((hermitian d).symm : EuclideanSpace ℂ (Fin d) →L[ℝ] (Fin d → ℂ))‖
  refine ⟨C * c, by positivity, fun u => ?_⟩
  set f := Submodule.inclusion sectionSubmodule_le u
  have h1 := hC stripVolume u ‖(realisation d).emb u‖ₑ
    (memLp_of_mem_stripTargets four_ne_top f.2).eLpNorm_ne_top (by
      filter_upwards [CR.ae_mem_strip] with p hp
      have h1 := ENNReal.ofReal_le_ofReal (hK u p hp)
      rw [ENNReal.ofReal_mul K.coe_nonneg, ofReal_norm, ofReal_norm,
        ENNReal.ofReal_coe_nnreal] at h1
      exact h1.trans (mul_le_mul_right le_add_self _))
  have h2 : ‖(realisation d).tgt f‖ₑ = eLpNorm (u : ℝ × ℝ → Fin d → ℂ) 4 stripVolume :=
    (Lp.enorm_def _).trans (eLpNorm_congr_ae (targetEmb_ae_eq four_ne_top f))
  have h3 := h2.trans_le (h1.trans (add_le_add_right (mul_le_mul_right (eLpNorm_two_le f) _) _))
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hε.le, mul_assoc,
    ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm,
    ofReal_norm, ofReal_norm, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_eq_coe_nnreal hε.le]
  exact h3

/-- The operator with the constant potential bounds sections. -/
private theorem exists_norm_emb_le (d : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (u : sectionSubmodule d)
    (f : targetSubmodule d), modelOperator (squarePotential d) u = f →
      ‖(realisation d).emb u‖ ≤ C * ‖(realisation d).tgt f‖ := by
  obtain ⟨C, hC⟩ := CR.exists_norm_le_crOperator_const (d := d) two_lt_four four_ne_top _
    isGeneric_intervalMass
  refine ⟨|C|, abs_nonneg C, fun u f hf => ?_⟩
  have hD := (stripModel d).realises _ _ (squarePotential d) isGeneric_intervalMass
    isGeneric_intervalMass (isPotential_diagI _)
  have h1 : modelMap d (squarePotential d) ((realisation d).emb u) = (realisation d).tgt f :=
    (hD.comm u).trans (congrArg _ (Subtype.ext hf))
  rw [modelMap, TR.linOperator_eq_crOperator (A := squarePotential d)
    (fun _ _ v => by simp [Gauge.mulI]) continuousOn_const
      ⟨‖squarePotential d 0‖, fun _ _ => le_rfl⟩] at h1
  refine (hC ((realisation d).emb u)).trans ?_
  rw [← h1]
  exact mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)

/-- The size of sections: the norms in `W^{1,4}` and of the path. -/
def sectionSize (d : ℕ) : Seminorm ℝ (sectionSubmodule d) :=
  (normSeminorm ℝ (StripW d)).comp (realisation d).emb +
    (normSeminorm ℝ (SquarePaths (IntervalFunctions d 0 1))).comp (squareEmb d)

theorem sectionSize_apply (u : sectionSubmodule d) :
    sectionSize d u = ‖(realisation d).emb u‖ + ‖squareEmb d u‖ := rfl

/-- The size of right-hand sides: the norm in `L⁴`. -/
def targetSize (d : ℕ) : Seminorm ℝ (targetSubmodule d) :=
  (normSeminorm ℝ (StripE d)).comp (realisation d).tgt

/-- **Solutions gain a derivative.** -/
theorem exists_sectionSize_le (d : ℕ) (M : ℝ) : ∃ C, ∀ S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
    (∀ p ∈ strip, ‖S p‖ ≤ M) → ∀ (u : sectionSubmodule d) (f : targetSubmodule d),
      modelOperator S u = f → sectionSize d u ≤ C * (‖squareEmb d u‖ + targetSize d f) := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_norm_emb_le d
  set M' := ‖squarePotential d 0‖ + |M|
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_tgt_le d (ε := 1 / (2 * (C₀ * M' + 1))) (by positivity)
  set R := ‖timeGreen (intervalInverse 0 1 : IntervalFunctions d 0 1 →L[ℝ] _)‖
  refine ⟨2 * C₀ * (M' * (C₁ * R) + 1) + 1, fun S hS u f hf => ?_⟩
  have hD := (stripModel d).realises _ _ (squarePotential d) isGeneric_intervalMass
    isGeneric_intervalMass (isPotential_diagI _)
  set x := ‖(realisation d).emb u‖
  set y := ‖(realisation d).tgt (Submodule.inclusion sectionSubmodule_le u)‖
  have h2 : ‖(realisation d).tgt (hD.toLinearMap u - f)‖ ≤ M' * y := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [targetEmb_ae_eq four_ne_top (hD.toLinearMap u - f), targetEmb_ae_eq four_ne_top
      (Submodule.inclusion sectionSubmodule_le u), CR.ae_mem_strip] with p h3 h4 hp
    have h5 : ((hD.toLinearMap u - f : targetSubmodule d) : ℝ × ℝ → Fin d → ℂ) p =
        squarePotential d p ((u : ℝ × ℝ → Fin d → ℂ) p) - S p ((u : ℝ × ℝ → Fin d → ℂ) p) := by
      change modelOperator (squarePotential d) u p - (f : ℝ × ℝ → Fin d → ℂ) p = _
      rw [← hf, modelOperator, modelOperator, fieldOperator_apply _ _ _ hp,
        fieldOperator_apply _ _ _ hp, add_sub_add_left_eq_sub]
    refine (congrArg norm (h3.trans h5)).trans_le (le_of_le_of_eq ?_ (congrArg (M' * ‖·‖) h4).symm)
    rw [← sub_apply]
    refine ContinuousLinearMap.le_of_opNorm_le _ ((norm_sub_le _ _).trans ?_) _
    exact add_le_add_right ((hS p hp).trans (le_abs_self M)) _
  have h3 : x ≤ C₀ * (targetSize d f + M' * y) := by
    refine (h₀ u (hD.toLinearMap u) rfl).trans (mul_le_mul_of_nonneg_left ?_ hC₀)
    rw [← add_sub_cancel f (hD.toLinearMap u), map_add]
    exact (norm_add_le _ _).trans (add_le_add_right h2 _)
  have h4 : ‖sectionPath d u‖ ≤ R * ‖squareEmb d u‖ := by
    rw [← timeGreen_squareEmb]
    exact ContinuousLinearMap.le_opNorm _ _
  have h5 := h₁ u
  set q := ‖squareEmb d u‖
  have h6 : C₀ * M' * (1 / (2 * (C₀ * M' + 1))) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  have h7 : y ≤ 1 / (2 * (C₀ * M' + 1)) * x + C₁ * R * q := by
    rw [mul_assoc]
    exact h5.trans (add_le_add_right (mul_le_mul_of_nonneg_left h4 hC₁) _)
  have h8 : x ≤ C₀ * targetSize d f + (1 / 2 * x + C₀ * M' * (C₁ * R * q)) :=
    calc
      x ≤ C₀ * (targetSize d f + M' * (1 / (2 * (C₀ * M' + 1)) * x + C₁ * R * q)) :=
        h3.trans (by gcongr)
      _ = C₀ * targetSize d f +
          (C₀ * M' * (1 / (2 * (C₀ * M' + 1))) * x + C₀ * M' * (C₁ * R * q)) := by ring
      _ ≤ _ := by gcongr
  have h9 : 0 ≤ C₀ * M' * (C₁ * R) * targetSize d f := by positivity
  have h10 : 0 ≤ C₀ * q := by positivity
  have h11 : 0 ≤ targetSize d f := by positivity
  rw [sectionSize_apply]
  linarith

/-- Solutions gain a derivative in families. -/
theorem hasGain_modelOperator {ι : Type*} {l : Filter ι}
    {S : ι → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {M : ℝ}
    (hS : ∀ᶠ i in l, ∀ p ∈ strip, ‖S i p‖ ≤ M) :
    (squareRealisation d).HasGain (sectionSize d) (targetSize d) l fun i => modelOperator (S i) :=
  (exists_sectionSize_le d M).imp fun _ hC => hS.mono fun _ hi => hC _ hi

/-- Square integrable functions which are large on a set. -/
private theorem mul_sqrt_le_norm {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : Lp E 2 μ} {A : Set α} (hA : MeasurableSet A) {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ᵐ x ∂μ, x ∈ A → κ ≤ ‖f x‖) : κ * √(μ.real A) ≤ ‖f‖ := by
  lift κ to ℝ≥0 using hκ
  have h1 := ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (le_eLpNorm_of_bddBelow two_ne_zero ENNReal.ofNat_ne_top κ hA h)
  rw [ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofNat] at h1
  rw [Real.sqrt_eq_rpow]
  exact h1

/-- Values of sections are bounded by the path near the time and by a small multiple of the norm in
`W^{1,4}`. -/
private theorem exists_norm_apply_le_sectionPath {s δ : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hδ : 0 < δ) :
    ∃ ρ > 0, ∃ C, 0 ≤ C ∧ ∀ (θ : ℝ →ᵇ ℝ) (c t : ℝ), (∀ t' ∈ Icc (t - ρ) (t + ρ), θ t' = 1) →
      ∀ u : sectionSubmodule d, ‖(u : ℝ × ℝ → Fin d → ℂ) (s, t + c)‖ ≤
        δ * ‖(realisation d).emb u‖ + C * ‖cutPath θ c (sectionPath d u)‖ := by
  obtain ⟨ρ, hρ, h⟩ := (CR.hasEquicontinuousReps (d := d) two_lt_four four_ne_top
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)).2 δ hδ
  set c₀ := ‖((hermitian d).symm : EuclideanSpace ℂ (Fin d) →L[ℝ] (Fin d → ℂ))‖ + 1
  set m := √((volume.restrict (Icc (0 : ℝ) 1)).real (Icc (s - ρ / 2) (s + ρ / 2)))
  have hm : 0 < m := by
    refine Real.sqrt_pos.2 ?_
    rw [measureReal_restrict_apply measurableSet_Icc, Icc_inter_Icc, Real.volume_real_Icc]
    refine lt_max_of_lt_left (sub_pos.2 (lt_min (max_lt ?_ ?_) (max_lt ?_ ?_))) <;>
      linarith [hs.1, hs.2]
  refine ⟨ρ / 2, half_pos hρ, c₀ / (m * √ρ), by positivity, fun θ c t hθ u => ?_⟩
  set κ := ‖(u : ℝ × ℝ → Fin d → ℂ) (s, t + c)‖ - δ * ‖(realisation d).emb u‖
  refine sub_le_iff_le_add'.1 ((le_total κ 0).elim (fun hκ => hκ.trans (by positivity))
    fun hκ => ?_)
  have h1 (s' : ℝ) (hs' : s' ∈ Icc (0 : ℝ) 1) (hs'' : s' ∈ Icc (s - ρ / 2) (s + ρ / 2)) (t' : ℝ)
      (ht' : t' ∈ Icc (t - ρ / 2) (t + ρ / 2)) :
      κ ≤ c₀ * ‖hermitian d ((u : ℝ × ℝ → Fin d → ℂ) (s', t' + c))‖ := by
    have h2 := h ((realisation d).emb u) (s, t + c) ⟨hs, mem_univ _⟩ (s', t' + c) ⟨hs', mem_univ _⟩
      (max_lt (abs_lt.2 ⟨?_, ?_⟩) (abs_lt.2 ⟨?_, ?_⟩))
    · rw [show CR.rep ((realisation d).emb u) = u from rep_sectionEmb four_ne_top u] at h2
      have h3 := ((hermitian d).symm : EuclideanSpace ℂ (Fin d) →L[ℝ] (Fin d → ℂ)).le_opNorm
        (hermitian d ((u : ℝ × ℝ → Fin d → ℂ) (s', t' + c)))
      rw [ContinuousLinearEquiv.coe_coe, (hermitian d).symm_apply_apply] at h3
      have h4 := (norm_sub_norm_le _ _).trans h2
      have h5 := norm_nonneg (hermitian d ((u : ℝ × ℝ → Fin d → ℂ) (s', t' + c)))
      linarith
    all_goals
      dsimp only
      linarith [hs''.1, hs''.2, ht'.1, ht'.2]
  have h2 (t' : ℝ) (ht' : t' ∈ Icc (t - ρ / 2) (t + ρ / 2)) : κ / c₀ * m ≤
      ‖stripSlice (Submodule.inclusion sectionSubmodule_le u) (t' + c)‖ := by
    refine mul_sqrt_le_norm measurableSet_Icc (by positivity) ?_
    filter_upwards [coeFn_stripSlice (Submodule.inclusion sectionSubmodule_le u) (t' + c),
      ae_restrict_mem measurableSet_Icc] with s' h3 h4 h5
    rw [h3, div_le_iff₀' (by positivity)]
    exact h1 s' h4 h5 t' ht'
  have h3 : κ / c₀ * m * √(volume.real (Icc (t - ρ / 2) (t + ρ / 2))) ≤
      ‖cutPath θ c (sectionPath d u)‖ := by
    refine mul_sqrt_le_norm measurableSet_Icc (by positivity) ?_
    filter_upwards [coeFn_cutPath θ c (sectionPath d u),
      (measurePreserving_add_right (volume : Measure ℝ) c).quasiMeasurePreserving.ae
        (coeFn_stripPath (Submodule.inclusion sectionSubmodule_le u))] with t' h3 h4 h5
    rw [h3, hθ t' h5, one_smul]
    exact (h2 t' h5).trans_eq (congrArg norm h4.symm)
  rw [Real.volume_real_Icc_of_le (by linarith), show t + ρ / 2 - (t - ρ / 2) = ρ by ring] at h3
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have hc₀ : 0 < c₀ := by positivity
  refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_left h3 hc₀.le)
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hc₀.ne']

/-- **Values of sections** are bounded by the embedded section near the time and by a small multiple
of the size. -/
theorem exists_norm_apply_le_cutPath {s δ : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hδ : 0 < δ) :
    ∃ ρ > 0, ∃ C, 0 ≤ C ∧ ∃ η > 0, ∀ (θ : ℝ →ᵇ ℝ) (c t : ℝ), ContDiff ℝ ∞ θ → (∀ t, |θ t| ≤ 1) →
      (∀ t, |deriv θ t| ≤ η) → (∀ t' ∈ Icc (t - ρ) (t + ρ), θ t' = 1) → ∀ u : sectionSubmodule d,
        ‖(u : ℝ × ℝ → Fin d → ℂ) (s, t + c)‖ ≤
          δ * sectionSize d u + C * ‖cutPath θ c (squareEmb d u)‖ := by
  obtain ⟨ρ, hρ, C, hC, h⟩ := exists_norm_apply_le_sectionPath (d := d) hs (half_pos hδ)
  obtain ⟨C₀, h₀⟩ := (isGreen_timeGreen (isSymmetric_intervalInverse (d := d) zero_lt_one
    subset_rfl) (isCompactOperator_intervalInverse 0 1)).exists_norm_sub_le
  set R := timeGreen (intervalInverse 0 1 : IntervalFunctions d 0 1 →L[ℝ] _)
  refine ⟨ρ, hρ, C * ‖R‖, by positivity, δ / (2 * (C * |C₀| + 1)), by positivity,
    fun θ c t h1 h2 h3 h4 u => (h θ c t h4 u).trans ?_⟩
  have h5 := h₀ θ c _ h1 h2 h3 (squareEmb d u)
  rw [timeGreen_squareEmb] at h5
  rw [sectionSize_apply]
  set q := ‖squareEmb d u‖
  have h6 : C * (C₀ * (δ / (2 * (C * |C₀| + 1))) * q) ≤ δ / 2 * q := by
    have h7 : C * |C₀| * (δ / (2 * (C * |C₀| + 1))) ≤ δ / 2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    have h8 : C * C₀ ≤ C * |C₀| := mul_le_mul_of_nonneg_left (le_abs_self C₀) hC
    refine (Eq.trans_le (by ring) (mul_le_mul_of_nonneg_right h8
      (by positivity : 0 ≤ δ / (2 * (C * |C₀| + 1)) * q))).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h7 (norm_nonneg _)
  have h9 : ‖cutPath θ c (sectionPath d u)‖ ≤
      ‖R‖ * ‖cutPath θ c (squareEmb d u)‖ + C₀ * (δ / (2 * (C * |C₀| + 1))) * q :=
    (norm_le_norm_add_norm_sub (R (cutPath θ c (squareEmb d u))) _).trans
      (add_le_add (R.le_opNorm _) h5)
  have h10 := mul_le_mul_of_nonneg_left h9 hC
  have h11 : 0 ≤ δ / 2 * ‖(realisation d).emb u‖ := by positivity
  have h12 : 0 ≤ δ / 2 * q := by positivity
  linarith

/-- **Evaluations are controlled.** -/
theorem areControlled_stripForms (d : ℕ) :
    (squareRealisation d).AreControlled (sectionSize d) (stripForms d) := by
  rintro _ ⟨p, ℓ, hp, rfl⟩
  refine ⟨⟨fun u v => map_add ℓ _ _, fun c u => map_smul ℓ c _⟩, fun δ hδ => ?_⟩
  obtain ⟨ρ, -, C, hC, η, hη, h⟩ := exists_norm_apply_le_cutPath (d := d) hp.1
    (δ := δ / (‖ℓ‖ + 1)) (by positivity)
  refine ⟨‖ℓ‖ * C, fun u => (ℓ.le_opNorm _).trans ?_⟩
  have h1 := h 1 0 p.2 contDiff_const (fun _ => abs_one.le) (fun t => by simp [hη.le])
    (fun _ _ => rfl) u
  rw [add_zero, cutPath_one] at h1
  refine (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans ?_
  rw [mul_add, ← mul_assoc, ← mul_assoc]
  refine add_le_add_left (mul_le_mul_of_nonneg_right ?_ (apply_nonneg _ _)) _
  rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le

end FloerAnalysis.Orientation
