/-
The cokernel of a diagonal Cauchy-Riemann operator on the strip.
-/
import Canon.Lemmas.FloerAnalysis.CR.ModelKernel
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.L1

/-!
# The cokernel of a diagonal operator

For a mode with `πn + b_k < 0 < πn + a_k` the weight `exp (∫ (πn + κ_k))` decays at both ends, and
the pairing with it is a functional on `L^p` that kills the range.  When the range is closed these
functionals cut it out exactly.

## Main results

* `FloerAnalysis.exists_cokernel_functional`.
* `FloerAnalysis.finrank_quotient_range_diagonal`.
-/

open Set MeasureTheory Filter HeegaardFloer Module
open scoped ENNReal ContDiff ComplexConjugate Real Topology

noncomputable section

namespace FloerAnalysis

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The functional `v ↦ W t * Re (-i v_k conj (exp (iπns)))` at the point `(s, t)`. -/
def pairField (k : Fin d) (n : ℤ) (W : ℝ → ℝ) (x : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] ℝ :=
  W x.2 • Complex.reCLM.comp ((-Complex.I * conj (stripMode n x.1)) •
    (ContinuousLinearMap.proj k : (Fin d → ℂ) →L[ℝ] ℂ))

/-- The value of the pairing field. -/
lemma pairField_apply (k : Fin d) (n : ℤ) (W : ℝ → ℝ) (x : ℝ × ℝ) (v : Fin d → ℂ) :
    pairField k n W x v = W x.2 * ((-Complex.I * v k) * conj (stripMode n x.1)).re := by
  simp only [pairField, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.reCLM_apply]
  ring_nf

/-- The pairing with a decaying weight is a continuous functional on `L^p` of the strip. -/
theorem exists_pairing (k : Fin d) (n : ℤ) {W : ℝ → ℝ} (hW : Continuous W) {δ C : ℝ} (hδ : 0 < δ)
    (hC : ∀ t, |W t| ≤ C * Real.exp (-δ * |t|)) :
    ∃ ℓ : Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) →L[ℝ] ℝ,
      (∀ f, ℓ f = ∫ x in Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        W x.2 * ((-Complex.I * f x k) * conj (stripMode n x.1)).re) ∧
      ∀ f : Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))),
        Integrable (fun x => W x.2 * ((-Complex.I * f x k) * conj (stripMode n x.1)).re)
          (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := by
  set q := ENNReal.conjExponent p
  have hqp : ENNReal.HolderTriple q p 1 := ENNReal.HolderConjugate.symm (p := p) (q := q)
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  set G := pairField k n W
  have hGc : Continuous G := continuous_clm_apply.2 fun v => by
    simp only [G, pairField_apply]; fun_prop
  have hGn : ∀ x, ‖G x‖ ≤ C * Real.exp (-δ * |x.2|) := fun x => by
    refine (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg (W x.2)) fun v => ?_).trans (hC x.2)
    rw [pairField_apply, Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (abs_nonneg _)
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_conj, norm_stripMode,
      mul_one]
    exact norm_le_pi_norm v k
  have hG : MemLp G q (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :=
    memLp_strip_of_decay hGc hδ (fun x _ => hGn x) q
  set H := (ContinuousLinearMap.id ℝ ((Fin d → ℂ) →L[ℝ] ℝ)).holderL
    (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) q p 1 (hG.toLp G) with hH
  have hae : ∀ f, ⇑(H f) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] fun x =>
      W x.2 * ((-Complex.I * f x k) * conj (stripMode n x.1)).re := fun f => by
    filter_upwards [ContinuousLinearMap.coeFn_holder (r := 1)
      (ContinuousLinearMap.id ℝ ((Fin d → ℂ) →L[ℝ] ℝ)) (hG.toLp G) f, hG.coeFn_toLp] with x h₁ h₂
    rw [hH, ContinuousLinearMap.holderL_apply_apply, h₁, h₂]
    exact pairField_apply k n W x (f x)
  refine ⟨L1.integralCLM.comp H, fun f => ?_, fun f => (L1.integrable_coeFn (H f)).congr (hae f)⟩
  rw [ContinuousLinearMap.comp_apply, ← L1.integral_eq, L1.integral_eq_integral]
  exact integral_congr_ae (hae f)

variable {R : Submodule ℝ (Fin d → ℂ)} {κ : Fin d → ℝ → ℝ} {a b : Fin d → ℝ} {T : ℝ}
  {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {D : stripBoundarySpace (fun _ => R) (fun _ => R) p →L[ℝ]
    Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))}

/-- The time cutoff equal to one on `[-(N-1), N-1]` and zero beyond `N`. -/
def timeCutoff (N : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition ((N : ℝ) - t) * Real.smoothTransition ((N : ℝ) + t)

/-- Properties of the time cutoff. -/
lemma timeCutoff_props :
    (∀ N, ContDiff ℝ ∞ (timeCutoff N)) ∧ (∀ N, HasCompactSupport (timeCutoff N)) ∧
      (∀ N t, |timeCutoff N t| ≤ 1) ∧
      (∀ (N : ℕ) t, |t| + 1 < (N : ℝ) → timeCutoff N t = 1 ∧ deriv (timeCutoff N) t = 0) ∧
      ∃ C, ∀ N t, |deriv (timeCutoff N) t| ≤ C := by
  have hc : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, |deriv Real.smoothTransition x| ≤ C := by
    refine (hc.continuous_deriv (by simp)).bounded_above_of_compact_support
      (HasCompactSupport.intro (isCompact_Icc (a := 0) (b := 1)) fun x hx => ?_)
    rcases not_and_or.1 hx with h | h
    · have e : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        (eventually_lt_nhds (not_le.1 h)).mono fun y hy =>
          Real.smoothTransition.zero_of_nonpos hy.le
      rw [e.deriv_eq, deriv_const]
    · have e : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
        (eventually_gt_nhds (not_le.1 h)).mono fun y hy =>
          Real.smoothTransition.one_of_one_le hy.le
      rw [e.deriv_eq, deriv_const]
  have hone : ∀ (N : ℕ) t, |t| + 1 ≤ (N : ℝ) → timeCutoff N t = 1 := fun N t h => by
    rw [timeCutoff, Real.smoothTransition.one_of_one_le (by linarith [le_abs_self t]),
      Real.smoothTransition.one_of_one_le (by linarith [neg_abs_le t]), mul_one]
  refine ⟨fun N => (hc.comp (by fun_prop)).mul (hc.comp (by fun_prop)),
    fun N => HasCompactSupport.intro (isCompact_Icc (a := -(N : ℝ)) (b := N)) fun t ht => ?_,
    fun N t => ?_, fun N t ht => ⟨hone N t ht.le, ?_⟩, C + C, fun N t => ?_⟩
  · rcases not_and_or.1 ht with h | h
    · simp [timeCutoff, Real.smoothTransition.zero_of_nonpos (by linarith : (N : ℝ) + t ≤ 0)]
    · simp [timeCutoff, Real.smoothTransition.zero_of_nonpos (by linarith : (N : ℝ) - t ≤ 0)]
  · rw [timeCutoff, abs_of_nonneg
      (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))]
    exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  · have : timeCutoff N =ᶠ[𝓝 t] fun _ => 1 :=
      ((continuous_abs.add continuous_const).continuousAt.eventually_lt continuousAt_const ht).mono
        fun y hy => hone N y hy.le
    rw [this.deriv_eq, deriv_const]
  · have hd : Differentiable ℝ Real.smoothTransition := hc.differentiable (by simp)
    have h1 : HasDerivAt (fun y => Real.smoothTransition ((N : ℝ) - y))
        (deriv Real.smoothTransition ((N : ℝ) - t) * -1) t :=
      (hd _).hasDerivAt.comp t ((hasDerivAt_id t).const_sub _)
    have h2 : HasDerivAt (fun y => Real.smoothTransition ((N : ℝ) + y))
        (deriv Real.smoothTransition ((N : ℝ) + t) * 1) t :=
      (hd _).hasDerivAt.comp t ((hasDerivAt_id t).const_add _)
    rw [show timeCutoff N = fun y => Real.smoothTransition ((N : ℝ) - y) *
      Real.smoothTransition ((N : ℝ) + y) from rfl, (h1.fun_mul h2).deriv]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul, abs_mul] <;>
      simp only [abs_neg, abs_one, mul_one, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    · exact (mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)).trans (hC _)
    · exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans (hC _)

/-- For a mode with `πn + b_k < 0 < πn + a_k` the pairing with the decaying weight kills the
range. -/
theorem exists_cokernel_functional (hκ : ∀ k, ContDiff ℝ ∞ (κ k))
    (hend : ∀ k, HasEndValues (κ k) (a k) (b k) T)
    (hA : ∀ x v k, A x v k = Complex.I * (κ k x.2 : ℂ) * v k)
    (hD : IsCauchyRiemannOperator A D) (hR : ∀ v, v ∈ R ↔ ∀ k, (v k).im = 0)
    (hbd : ∀ (ξ : stripBoundarySpace (fun _ => R) (fun _ => R) p) (u : ℝ × ℝ → Fin d → ℂ),
      ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) →
      (fun x => ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
          (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) x).1)
        =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] u →
      ∃ M, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖u x‖ ≤ M)
    (k : Fin d) (n : ℤ) (hbn : π * n + b k < 0) (han : 0 < π * n + a k) :
    ∃ ℓ : Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) →L[ℝ] ℝ,
      (∀ f, ℓ f = ∫ x in Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        modeExp (fun t => -modeRate (κ k) n t) x.2 *
          ((-Complex.I * f x k) * conj (stripMode n x.1)).re) ∧
      ∀ ξ, ℓ (D ξ) = 0 := by
  set r := modeRate (κ k) n
  have hr : ContDiff ℝ ∞ r := contDiff_const.add (hκ k)
  set W : ℝ → ℝ := modeExp fun t => -r t
  have hWd : ContDiff ℝ ∞ W := contDiff_modeExp hr.neg
  obtain ⟨δ, hδ, C, hC⟩ := exists_decay_modeExp (((hend k).modeRate n).neg)
    (neg_neg_iff_pos.2 han) (neg_pos.2 hbn)
  obtain ⟨ℓ, hℓ, hi⟩ := exists_pairing (p := p) k n hWd.continuous hδ hC
  refine ⟨ℓ, hℓ, fun ξ => ?_⟩
  obtain ⟨u, hu, he, hedge⟩ := ξ.2.2
  obtain ⟨M, hM⟩ := hbd ξ u hu he
  obtain ⟨hχd, hχc, hχ1, hχe, Cχ, hχb⟩ := timeCutoff_props
  set c : ℝ → ℝ := fun t => modeCoeff n fun s => u (s, t) k
  have hcM : ∀ t, |c t| ≤ M := fun t => abs_modeCoeff_le
    (fun s hs => (norm_le_pi_norm _ k).trans (hM (s, t) ⟨hs, mem_univ _⟩)) n
  have hid : ∀ N, ∫ x in Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), timeCutoff N x.2 *
      (W x.2 * ((-Complex.I * D ξ x k) * conj (stripMode n x.1)).re) =
      ∫ t, -(deriv (timeCutoff N) t) * (W t * c t) := fun N => by
    have e := integral_mode_diagonal (fun k => (hκ k).continuous) hA hD hR ξ hu he hedge k n
      (φ := fun t => timeCutoff N t * W t) ((hχd N).mul hWd) (hχc N).mul_right
    simp only [mul_assoc] at e ⊢
    refine e.trans (integral_congr_ae (Eventually.of_forall fun t => ?_))
    have h1 := ((hχd N).differentiable (by simp) t).hasDerivAt.fun_mul
      (hasDerivAt_modeExp hr.neg.continuous t)
    change (r t * (timeCutoff N t * W t) - deriv (fun t => timeCutoff N t * W t) t) * c t = _
    rw [show deriv (fun t => timeCutoff N t * W t) t = deriv (timeCutoff N) t * W t +
      timeCutoff N t * (-(-r t) * W t) from h1.deriv]
    ring
  have hev : ∀ t : ℝ, ∀ᶠ N : ℕ in atTop, |t| + 1 < (N : ℝ) := fun t =>
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop _
  have h1 : Tendsto (fun N => ∫ x in Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), timeCutoff N x.2 *
      (W x.2 * ((-Complex.I * D ξ x k) * conj (stripMode n x.1)).re)) atTop
      (𝓝 (ℓ (D ξ))) := by
    rw [hℓ (D ξ)]
    refine tendsto_integral_of_dominated_convergence
      (fun x => |W x.2 * ((-Complex.I * D ξ x k) * conj (stripMode n x.1)).re|)
      (fun N => (((hχd N).continuous.comp continuous_snd).aestronglyMeasurable).mul
        (hi (D ξ)).aestronglyMeasurable) (hi (D ξ)).abs
      (fun N => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (hχ1 N x.2)
    · refine tendsto_const_nhds.congr' ((hev x.2).mono fun N hN => ?_)
      simp only [(hχe N x.2 hN).1, one_mul]
  have h2 : Tendsto (fun N => ∫ t, -(deriv (timeCutoff N) t) * (W t * c t)) atTop (𝓝 0) := by
    have hcc : Continuous c := continuous_modeCoeff_slice hu k n
    have hint : Integrable fun t => Cχ * (C * Real.exp (-δ * |t|) * M) :=
      (((integrable_exp_neg_const_mul_abs hδ).const_mul C).mul_const M).const_mul Cχ
    rw [← integral_zero ℝ ℝ]
    refine tendsto_integral_of_dominated_convergence (fun t => Cχ * (C * Real.exp (-δ * |t|) * M))
      (fun N => ((((hχd N).continuous_deriv (by simp)).neg).mul
        (hWd.continuous.mul hcc)).aestronglyMeasurable) hint
      (fun N => Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ?_)
    · rw [norm_mul, norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (hχb N t) (mul_le_mul (hC t) (hcM t) (abs_nonneg _)
        ((abs_nonneg _).trans (hC t))) (by positivity) ((abs_nonneg _).trans (hχb N t))
    · refine tendsto_const_nhds.congr' ((hev t).mono fun N hN => ?_)
      simp [(hχe N t hN).2]
  exact tendsto_nhds_unique h1 (h2.congr fun N => (hid N).symm)

/-- A bump function of the time pairing to one against a positive continuous weight. -/
lemma exists_unit_bump {W : ℝ → ℝ} (hW : Continuous W) (hpos : ∀ t, 0 < W t) :
    ∃ g : ℝ → ℝ, Continuous g ∧ HasCompactSupport g ∧ ∫ t, g t * W t = 1 := by
  set g₀ : ℝ → ℝ := fun t => max 0 (1 - |t|)
  have hc : Continuous g₀ := by fun_prop
  have hs : HasCompactSupport g₀ := HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1))
    fun t ht => by
      have : 1 < |t| := not_le.1 fun h => ht (abs_le.1 h)
      simp [g₀, this.le]
  have hI : 0 < ∫ t, g₀ t * W t := by
    refine (hc.mul hW).integral_pos_of_hasCompactSupport_nonneg_nonzero hs.mul_right
      (fun t => mul_nonneg (le_max_left _ _) (hpos t).le) (x := 0) ?_
    simp [g₀, (hpos 0).ne']
  refine ⟨fun t => g₀ t / ∫ x, g₀ x * W x, hc.div_const _, hs.mono' ?_, ?_⟩
  · exact fun t ht => subset_tsupport _ fun h => ht (by simp [h])
  · simp only [div_mul_eq_mul_div]
    rw [integral_div, div_self hI.ne']

/-- A mode block with compactly supported coefficient is in every `L^q` of the strip. -/
lemma memLp_modeBlock (k : Fin d) (n : ℤ) {g : ℝ → ℝ} (hg : Continuous g)
    (hg' : HasCompactSupport g) (q : ℝ≥0∞) :
    MemLp (modeBlock k n g) q (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := by
  obtain ⟨C, hC⟩ := exists_exp_bound_of_hasCompactSupport hg hg' 1
  refine memLp_strip_of_decay (C := C) ((continuous_single k).comp (by fun_prop)) one_pos
    (fun x _ => ?_) q
  rw [modeBlock, Pi.norm_single, norm_mul, norm_mul, Complex.norm_I, norm_stripMode,
    Complex.norm_real, one_mul, mul_one, Real.norm_eq_abs]
  exact hC x.2

/-- The index set of the cokernel. -/
abbrev CokernelModes (a b : Fin d → ℝ) : Type := KernelModes b a

/-- When its range is closed, the range of a diagonal operator has the dimension of the cokernel
modes as codimension. -/
theorem finrank_quotient_range_diagonal (hp' : p ≠ ⊤) (hκ : ∀ k, ContDiff ℝ ∞ (κ k))
    (hend : ∀ k, HasEndValues (κ k) (a k) (b k) T) (ha : ∀ k (n : ℤ), π * n + a k ≠ 0)
    (hb : ∀ k (n : ℤ), π * n + b k ≠ 0)
    (hA : ∀ x v k, A x v k = Complex.I * (κ k x.2 : ℂ) * v k)
    (hD : IsCauchyRiemannOperator A D) (hR : ∀ v, v ∈ R ↔ ∀ k, (v k).im = 0)
    (hbd : ∀ (ξ : stripBoundarySpace (fun _ => R) (fun _ => R) p) (u : ℝ × ℝ → Fin d → ℂ),
      ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) →
      (fun x => ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
          (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) x).1)
        =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] u →
      ∃ M, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖u x‖ ≤ M)
    (hclosed : IsClosed (D.range : Set (Lp (Fin d → ℂ) p
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))))) :
    FiniteDimensional ℝ
        (Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) ⧸ D.range) ∧
      finrank ℝ (Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) ⧸ D.range) =
        ∑ k, (⌊a k / π⌋ - ⌊b k / π⌋).toNat := by
  classical
  set μ := volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
  have hmodes : ∀ i : CokernelModes a b,
      π * (-i.2.1 : ℤ) + b i.1 < 0 ∧ 0 < π * (-i.2.1 : ℤ) + a i.1 := fun i =>
    (mem_Ioc_floor_iff (ha i.1) i.2.1).1 i.2.2
  set W : CokernelModes a b → ℝ → ℝ := fun i => modeExp fun t => -modeRate (κ i.1) (-i.2.1) t
  have hWc : ∀ i, Continuous (W i) := fun i =>
    continuous_modeExp ((hend i.1).modeRate _).continuous.neg
  choose ℓ hℓ hℓD using fun i : CokernelModes a b =>
    exists_cokernel_functional hκ hend hA hD hR hbd i.1 (-i.2.1) (hmodes i).1 (hmodes i).2
  choose g hgc hgs hgI using fun i => exists_unit_bump (hWc i) fun t => modeExp_pos _ t
  set β : CokernelModes a b → Lp (Fin d → ℂ) p μ := fun i =>
    (memLp_modeBlock i.1 (-i.2.1) (hgc i) (hgs i) p).toLp _
  have hval : ∀ (i : CokernelModes a b) (k : Fin d) (n : ℤ) (g : ℝ → ℝ) (hg : Continuous g)
      (hg' : HasCompactSupport g) (h : MemLp (modeBlock k n g) p μ),
      ℓ i (h.toLp _) = if i.1 = k ∧ -i.2.1 = n then ∫ t, g t * W i t else 0 := by
    intro i k n g hg hg' h
    rw [hℓ]
    refine (integral_congr_ae (g := fun x => W i x.2 *
      ((-Complex.I * modeBlock k n g x i.1) * conj (stripMode (-i.2.1) x.1)).re)
      (h.coeFn_toLp.mono fun x hx => by simp only [hx, W])).trans ?_
    by_cases hk : i.1 = k
    · subst hk
      have e : ∀ x : ℝ × ℝ, W i x.2 *
          ((-Complex.I * modeBlock i.1 n g x i.1) * conj (stripMode (-i.2.1) x.1)).re =
          (W i x.2 * g x.2) * (stripMode n x.1 * conj (stripMode (-i.2.1) x.1)).re := fun x => by
        simp only [modeBlock, Pi.single_eq_same, Complex.mul_re, Complex.mul_im, Complex.neg_re,
          Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      simp only [e]
      rw [integral_strip_mul_modeCoeff (g := fun t => W i t * g t) (h := fun x => stripMode n x.1)]
      · change ∫ t, W i t * g t * modeCoeff (-i.2.1) (stripMode n) = _
        simp only [modeCoeff_stripMode, true_and]
        rcases eq_or_ne n (-i.2.1) with rfl | hn
        · simp [mul_comm]
        · rw [if_neg (Ne.symm hn)]; simp [hn]
      · exact integrable_time_mul_pair (φ := fun t => W i t * g t) ((hWc i).mul hg) hg'.mul_left
          (f := fun x : ℝ × ℝ => stripMode n x.1) (Continuous.locallyIntegrable (by fun_prop)) _
    · rw [if_neg fun h => hk h.1]
      refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans (integral_zero _ _)
      simp [modeBlock, Pi.single_eq_of_ne hk]
  let L : Lp (Fin d → ℂ) p μ →ₗ[ℝ] (CokernelModes a b → ℝ) :=
    LinearMap.pi fun i => (ℓ i).toLinearMap
  have hβ : ∀ i j, ℓ i (β j) = if i = j then 1 else 0 := fun i j => by
    rw [hval i j.1 (-j.2.1) (g j) (hgc j) (hgs j)]
    by_cases hij : i = j
    · subst hij; simp [hgI]
    · rw [if_neg hij, if_neg]
      rintro ⟨h1, h2⟩
      obtain ⟨k, m, hm⟩ := i
      obtain ⟨k', m', hm'⟩ := j
      simp only at h1 h2
      subst h1
      exact hij (by simp [neg_inj.1 h2])
  have hsurj : Function.Surjective L := fun r => ⟨∑ j, r j • β j, funext fun i => by
    simp [L, map_sum, map_smul, hβ]⟩
  set P : Lp (Fin d → ℂ) p μ →L[ℝ] Lp (Fin d → ℂ) p μ :=
    ContinuousLinearMap.id ℝ (Lp (Fin d → ℂ) p μ) - ∑ i, (ℓ i).smulRight (β i)
  have hP : ∀ f, P f = f - ∑ i, ℓ i f • β i := fun f => by simp [P]
  have hblock : ∀ h ∈ modeBlocks d, ∃ hh : MemLp h p μ, P (hh.toLp h) ∈ D.range := by
    intro h hh
    induction hh using Submodule.span_induction with
    | zero =>
      refine ⟨MemLp.zero, ?_⟩
      rw [MemLp.toLp_zero, map_zero]
      exact zero_mem _
    | add h₁ h₂ _ _ e₁ e₂ =>
      obtain ⟨a₁, b₁⟩ := e₁
      obtain ⟨a₂, b₂⟩ := e₂
      refine ⟨a₁.add a₂, ?_⟩
      rw [MemLp.toLp_add a₁ a₂, map_add]
      exact add_mem b₁ b₂
    | smul c h _ e =>
      obtain ⟨a', b'⟩ := e
      refine ⟨a'.const_smul c, ?_⟩
      rw [MemLp.toLp_const_smul c a', map_smul]
      exact Submodule.smul_mem _ c b'
    | mem h hh =>
      obtain ⟨k, n, g₀, hg₀, hg₀', rfl⟩ := hh
      have hm₀ : MemLp (modeBlock k n g₀) p μ := memLp_modeBlock k n hg₀ hg₀' p
      refine ⟨hm₀, ?_⟩
      -- the part of the coefficient that has to be removed, and what remains
      obtain ⟨g₁, hg₁, hg₁', hcond, heq⟩ : ∃ g₁ : ℝ → ℝ, Continuous g₁ ∧ HasCompactSupport g₁ ∧
          (π * n + b k < 0 → 0 < π * n + a k →
            ∫ t, g₁ t * modeExp (fun x => -modeRate (κ k) n x) t = 0) ∧
          ⇑(P (hm₀.toLp _)) =ᵐ[μ] modeBlock k n g₁ := by
        by_cases hbad : ∃ i : CokernelModes a b, i.1 = k ∧ -i.2.1 = n
        · obtain ⟨i, rfl, rfl⟩ := hbad
          set r : ℝ := ∫ t, g₀ t * W i t
          refine ⟨fun t => g₀ t - r * g i t, hg₀.sub (continuous_const.mul (hgc i)),
            hg₀'.sub (hgs i).mul_left, fun _ _ => ?_, ?_⟩
          · change ∫ t, (g₀ t - r * g i t) * W i t = 0
            simp only [sub_mul, mul_assoc]
            have i₁ : Integrable fun t => g₀ t * W i t :=
              (hg₀.mul (hWc i)).integrable_of_hasCompactSupport hg₀'.mul_right
            have i₂ : Integrable fun t => g i t * W i t :=
              ((hgc i).mul (hWc i)).integrable_of_hasCompactSupport (hgs i).mul_right
            rw [integral_sub i₁ (i₂.const_mul r), integral_const_mul, hgI, mul_one, sub_self]
          · have e : P (hm₀.toLp _) = hm₀.toLp _ - r • β i := by
              rw [hP, Finset.sum_eq_single i]
              · rw [hval i i.1 (-i.2.1) g₀ hg₀ hg₀']; simp [r]
              · intro j _ hji
                rw [hval j i.1 (-i.2.1) g₀ hg₀ hg₀', if_neg, zero_smul]
                rintro ⟨h1, h2⟩
                obtain ⟨k, m, hm⟩ := i
                obtain ⟨k', m', hm'⟩ := j
                simp only at h1 h2
                subst h1
                exact hji (by simp [neg_inj.1 h2])
              · simp
            rw [e]
            filter_upwards [Lp.coeFn_sub (hm₀.toLp _) (r • β i), Lp.coeFn_smul r (β i),
              hm₀.coeFn_toLp, (memLp_modeBlock i.1 (-i.2.1) (hgc i) (hgs i) p).coeFn_toLp]
              with x e₁ e₂ e₃ e₄
            rw [e₁, Pi.sub_apply, e₂, e₃, Pi.smul_apply, e₄]
            funext j
            by_cases hj : j = i.1
            · subst hj
              simp [modeBlock, Complex.real_smul]
              ring
            · simp [modeBlock, hj]
        · refine ⟨g₀, hg₀, hg₀', fun h1 h2 => absurd ⟨⟨k, -n, ?_⟩, rfl, neg_neg n⟩ hbad, ?_⟩
          · have e : P (hm₀.toLp _) = hm₀.toLp _ := by
              rw [hP, Finset.sum_eq_zero fun i _ => ?_, sub_zero]
              rw [hval i k n g₀ hg₀ hg₀', if_neg fun h => hbad ⟨i, h⟩, zero_smul]
            rw [e]; exact hm₀.coeFn_toLp
          · rw [mem_Ioc_floor_iff (ha k), neg_neg]; exact ⟨h1, h2⟩
      obtain ⟨S, hS⟩ := hg₁'.isCompact.isBounded.subset_closedBall 0
      set T₁ : ℝ := max T (|S| + 1)
      have hend₁ : HasEndValues (modeRate (κ k) n) (π * n + a k) (π * n + b k) T₁ :=
        ⟨((hend k).modeRate n).continuous, (hend k).nonneg.trans (le_max_left _ _),
          fun t ht => ((hend k).modeRate n).left t (ht.trans (neg_le_neg (le_max_left _ _))),
          fun t ht => ((hend k).modeRate n).right t ((le_max_left _ _).trans ht)⟩
      have hsupp : ∀ t, T₁ ≤ |t| → g₁ t = 0 := fun t ht =>
        image_eq_zero_of_notMem_tsupport fun h => by
          have := mem_closedBall_zero_iff.1 (hS h)
          rw [Real.norm_eq_abs] at this
          linarith [le_abs_self S, le_max_right T (|S| + 1)]
      obtain ⟨c, hc, δ, hδ, C, hC⟩ := exists_decaying_solution hend₁ (ha k n) (hb k n) hg₁ hsupp
        fun h1 h2 => by
          rw [intervalIntegral.integral_eq_integral_of_support_subset]
          · exact hcond h1 h2
          · intro t ht
            have : |t| < T₁ := not_le.1 fun h => ht (by simp [hsupp t h])
            exact ⟨(abs_lt.1 this).1, (abs_lt.1 this).2.le⟩
      obtain ⟨C', hC'⟩ := exists_exp_bound_of_hasCompactSupport hg₁ hg₁' δ
      obtain ⟨ξ, -, hξ⟩ := exists_blockSection (p := p) (fun k => (hκ k).continuous) hA hD hR k n
        hg₁ hc (hend k).exists_abs_le hδ (C := max C C')
        (fun t => (hC t).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
        (fun t => (hC' t).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))
      exact ⟨ξ, Lp.ext (hξ.trans heq.symm)⟩
  have hker : LinearMap.ker L = D.range := by
    refine le_antisymm (fun f hf => ?_) ?_
    · have hf' : ∀ i, ℓ i f = 0 := fun i => congrFun (LinearMap.mem_ker.1 hf) i
      have hmem : f ∈ closure {φ : Lp (Fin d → ℂ) p μ | P φ ∈ D.range} := by
        refine EMetric.mem_closure_iff.2 fun ε hε => ?_
        obtain ⟨η, hη, hηε⟩ := exists_between hε
        obtain ⟨h, hh, hfh⟩ := exists_modeBlocks_eLpNorm_sub_le (Fact.out : 1 ≤ p) hp' (Lp.memLp f)
          hη.ne'
        obtain ⟨hm, hP'⟩ := hblock h hh
        refine ⟨hm.toLp h, hP', lt_of_le_of_lt ?_ hηε⟩
        rw [Lp.edist_def]
        exact (eLpNorm_congr_ae ((EventuallyEq.refl _ _).sub hm.coeFn_toLp)).trans_le hfh
      have hc : IsClosed {φ : Lp (Fin d → ℂ) p μ | P φ ∈ D.range} :=
        hclosed.preimage P.continuous
      have := hc.closure_subset hmem
      simpa [hP, hf'] using this
    · rintro _ ⟨ξ, rfl⟩
      exact LinearMap.mem_ker.2 (funext fun i => hℓD i ξ)
  let e := (Submodule.quotEquivOfEq _ _ hker.symm).trans (L.quotKerEquivOfSurjective hsurj)
  refine ⟨e.symm.finiteDimensional, ?_⟩
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun k _ => by
    rw [Fintype.card_coe, Int.card_Ioc]

end FloerAnalysis
