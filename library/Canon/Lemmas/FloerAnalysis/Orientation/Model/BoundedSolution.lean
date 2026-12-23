/-
Bounded solutions of the inhomogeneous Cauchy-Riemann equation on the strip.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Bigon

/-!
# Bounded solutions on the strip

A right-hand side that vanishes for large times has a solution of the equation `∂g/∂t - i ∂g/∂s = h`
that is real on both edges of the strip and has bounded derivatives: of the solutions that decay as
`t → -∞` and of those that decay as `t → +∞`, each growing slowly at the other end, two differ by a
constant.

## Main results

* `FloerAnalysis.Orientation.exists_bounded_solution`: the solution.
-/

open Set HeegaardFloer
open scoped ContDiff Real

noncomputable section

namespace FloerAnalysis.Orientation

/-- A smooth function that vanishes for large times decays with all derivatives. -/
theorem isRapid_of_eq_zero {h : ℝ × ℝ → ℂ} (hh : ContDiffOn ℝ ∞ h HeegaardFloer.strip) {R : ℝ}
    (hR : ∀ p ∈ HeegaardFloer.strip, R < |p.2| → h p = 0) : IsRapid h := by
  have hs : ∀ p ∈ HeegaardFloer.strip, toSection h p = single (h p) := fun p hp => by
    funext k
    rw [toSection_apply hp, single_apply]
  have hc : ContDiffOn ℝ ∞ (toSection h) HeegaardFloer.strip :=
    (single.contDiff.comp_contDiffOn hh).congr hs
  have hm : toSection h ∈ stripTargets 1 := by
    refine mem_stripTargets_of_ends (fun p hp => by simp [toSection, hp]) hc fun σ n =>
      ⟨1, one_pos, 0, R + 1, fun p hp hpR => ?_⟩
    have ho : {q : ℝ × ℝ | R < |q.2|} ∈ nhds p := by
      refine (isOpen_lt continuous_const continuous_snd.abs).mem_nhds ?_
      refine (lt_add_one R).trans_le (hpR.trans ?_)
      rcases Int.units_eq_one_or σ with rfl | rfl
      · simpa using le_abs_self p.2
      · simpa using neg_le_abs p.2
    have hev : (fun q => toSection h q - 0) =ᶠ[nhdsWithin p HeegaardFloer.strip] fun _ => 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds ho, self_mem_nhdsWithin] with q hq hqs
      rw [hs q hqs, hR q hqs hq, map_zero, sub_zero]
    rw [hev.iteratedFDerivWithin_eq (hev.eq_of_nhdsWithin hp) n]
    simp [iteratedFDerivWithin_fun_zero]
  intro m
  refine (isRapid_coord hm m).congr fun p hp => ?_
  simp [toSection_apply hp]

/-- Decaying functions have bounded derivatives. -/
theorem IsRapid.hasBoundedDeriv {f : ℝ × ℝ → ℂ} (hf : IsRapid f) :
    HasBoundedDeriv f HeegaardFloer.strip := by
  refine ⟨hf.contDiffOn, fun n => ?_⟩
  obtain ⟨-, δ, hδ, C, hC0, hC⟩ := hf n
  exact ⟨C, fun p hp => (hC n le_rfl p hp).trans (mul_le_of_le_one_right hC0
    (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg p.2])))⟩

/-- A smooth function of a function with bounded derivatives has bounded derivatives. -/
theorem HasBoundedDeriv.contDiff_comp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [ProperSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] {φ : F → G} (hφ : ContDiff ℝ ∞ φ)
    {f : ℝ × ℝ → F} {s : Set (ℝ × ℝ)} (hf : HasBoundedDeriv f s) (hs : UniqueDiffOn ℝ s) :
    HasBoundedDeriv (fun p => φ (f p)) s := by
  refine ⟨hφ.comp_contDiffOn hf.1, fun n => ?_⟩
  obtain ⟨D, hD1, hD⟩ := exists_bound_le hf n
  have hb : ∀ i : ℕ, ∃ C, ∀ a ∈ Metric.closedBall (0 : F) D, ‖iteratedFDeriv ℝ i φ a‖ ≤ C :=
    fun i => (isCompact_closedBall (0 : F) D).exists_bound_of_continuousOn
      (hφ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
  choose c hc using hb
  refine ⟨n.factorial * (∑ i ∈ Finset.range (n + 1), |c i|) * D ^ n, fun p hp => ?_⟩
  have hfp : f p ∈ Metric.closedBall (0 : F) D := by
    rw [mem_closedBall_zero_iff, ← norm_iteratedFDerivWithin_zero (𝕜 := ℝ) (f := f) (s := s)]
    exact hD 0 (Nat.zero_le n) p hp
  refine norm_iteratedFDerivWithin_comp_le hφ.contDiffOn hf.1 (by exact_mod_cast le_top)
    uniqueDiffOn_univ hs (fun q _ => mem_univ _) hp (fun i hi => ?_) fun i hi1 hi => ?_
  · rw [iteratedFDerivWithin_univ]
    exact ((hc i _ hfp).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |c i|) (fun j _ => abs_nonneg _)
        (Finset.mem_range_succ_iff.2 hi))
  · exact (hD i hi p hp).trans (le_self_pow₀ hD1 (by omega))

/-- The operator applied to a product. -/
theorem modeOperator_mul (a a' : ℝ → ℝ) {M f : ℝ × ℝ → ℂ} {M' : ℝ × ℝ →L[ℝ] ℂ} {p : ℝ × ℝ}
    (hp : p ∈ HeegaardFloer.strip) (hM : HasFDerivAt M M' p)
    (hf : DifferentiableOn ℝ f HeegaardFloer.strip) :
    modeOperator a (fun q => M q * f q) p = M p * modeOperator a' f p +
      (-Complex.I * M' (1, 0) + M' (0, 1) + ((a p.2 : ℂ) - a' p.2) * M p) * f p := by
  have h := (hM.hasFDerivWithinAt.mul (hf p hp).hasFDerivWithinAt).fderivWithin
    (uniqueDiffOn_strip p hp)
  simp only [modeOperator, dsWithin, dtWithin]
  rw [show (fun q => M q * f q) = M * f from rfl, h]
  simp
  ring

/-- **Bounded solutions.** A right-hand side that vanishes for large times has a solution with
bounded derivatives that is real on both edges. -/
theorem exists_bounded_solution {h : ℝ × ℝ → ℂ} (hh : ContDiffOn ℝ ∞ h HeegaardFloer.strip) {R : ℝ}
    (hR : ∀ p ∈ HeegaardFloer.strip, R < |p.2| → h p = 0) :
    ∃ g : ℝ × ℝ → ℂ, HasBoundedDeriv g HeegaardFloer.strip ∧
      (∀ t, (g (0, t)).im = 0 ∧ (g (1, t)).im = 0) ∧
      EqOn (modeOperator (fun _ => 0) g) h HeegaardFloer.strip := by
  set x : ℝ → ℝ := fun t => π / 2 * t with hx
  have hxd : ∀ t, HasDerivAt x (π / 2) t := fun t => by
    simpa using (hasDerivAt_id t).const_mul (π / 2)
  -- the solutions that decay at the left end and at the right end
  obtain ⟨f, hf, hf0, hfh⟩ := crossingCoefficient.exists_solution (isRapid_of_eq_zero
    (h := fun p => ((Real.exp (-x p.2) : ℝ) : ℂ) * h p) (R := R) (by
      refine ContDiffOn.mul (ContDiff.contDiffOn ?_) hh
      exact Complex.ofRealCLM.contDiff.comp
        (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd).neg))
    fun p hp hpR => by rw [hR p hp hpR, mul_zero])
  obtain ⟨k, hk, hk0, hkh⟩ := crossingCoefficient.exists_solution (isRapid_of_eq_zero
    (h := fun p => Complex.exp (-(Complex.I * (π * p.1))) * ((Real.exp (x p.2) : ℝ) : ℂ) * h p)
    (R := R) (by
      refine ContDiffOn.mul (ContDiff.contDiffOn ?_) hh
      exact (((contDiff_const.mul (contDiff_const.mul
        (Complex.ofRealCLM.contDiff.comp contDiff_fst))).neg).cexp).mul
        (Complex.ofRealCLM.contDiff.comp
          (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd))))
    fun p hp hpR => by rw [hR p hp hpR, mul_zero])
  have hkr : IsRapid fun p => Complex.exp (Complex.I * (π * p.1)) * k p := by
    have h1 := (hk.ofReal_mul (hasBoundedDeriv_comp_fst (b := fun s => Real.cos (π * s))
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))).add
      ((hk.ofReal_mul (hasBoundedDeriv_comp_fst (b := fun s => Real.sin (π * s))
        (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))).const_mul Complex.I)
    refine fun m => (h1 m).congr fun p _ => ?_
    show Complex.exp (Complex.I * (π * p.1)) * k p = _
    rw [mul_comm Complex.I, Complex.exp_mul_I]
    push_cast
    ring
  have hπ := hasBoundedDeriv_comp_snd crossingCoefficient.smooth crossingCoefficient.bounded
  have hb := hasBoundedDeriv_comp_snd bigonCoefficient.smooth bigonCoefficient.bounded
  -- their difference, divided by a hyperbolic cosine, solves the equation of the bigon
  set M : ℝ × ℝ → ℂ := fun p => ((π / 2 + bigonFun p.2 : ℝ) : ℂ) with hM
  set N : ℝ × ℝ → ℂ := fun p =>
    ((bigonFun p.2 - π / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (π * p.1)) with hN
  have hMf : IsRapid fun p => M p * f p := hf.ofReal_mul (hπ.add hb uniqueDiffOn_strip)
  have hNk : IsRapid fun p => N p * k p := by
    have h1 := (hkr.ofReal_mul hb).add ((hkr.ofReal_mul hπ).const_mul (-1))
    refine fun m => (h1 m).congr fun p _ => ?_
    simp only [hN, crossingCoefficient, bigonCoefficient]
    push_cast
    ring
  have hb' : ∀ t, HasDerivAt bigonFun (π ^ 2 / 4 - bigonFun t ^ 2) t := fun t =>
    ((hasDerivAt_tanh_mul t).const_mul (π / 2)).congr_deriv (by rw [bigonFun]; ring)
  have hbp : ∀ p : ℝ × ℝ, HasFDerivAt (fun q : ℝ × ℝ => ((bigonFun q.2 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (π ^ 2 / 4 - bigonFun p.2 ^ 2))) p := fun p =>
    (Complex.ofRealCLM.hasFDerivAt.comp p ((hb' p.2).hasFDerivAt.comp p
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)).congr_fderiv
        (ContinuousLinearMap.ext fun v => by simp)
  have hexp : ∀ t, (π / 2 + bigonFun t) * Real.exp (-x t) =
      (π / 2 - bigonFun t) * Real.exp (x t) := fun t => by
    have hc := (Real.cosh_pos (x t)).ne'
    rw [bigonFun, Real.tanh_eq_sinh_div_cosh]
    show (π / 2 + π / 2 * (Real.sinh (x t) / Real.cosh (x t))) * _ =
      (π / 2 - π / 2 * (Real.sinh (x t) / Real.cosh (x t))) * _
    field_simp
    rw [Real.cosh_add_sinh, Real.cosh_sub_sinh]
    ring
  have hzero : EqOn (modeOperator bigonCoefficient.toFun fun p => M p * f p + N p * k p) 0
      HeegaardFloer.strip := fun p hp => by
    have hMd : HasFDerivAt M (Complex.ofRealCLM.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (π ^ 2 / 4 - bigonFun p.2 ^ 2))) p := by
      refine ((hbp p).const_add ((π / 2 : ℝ) : ℂ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => ?_)
      simp [hM]
    have hed : HasFDerivAt (fun q : ℝ × ℝ => Complex.exp (Complex.I * (π * q.1)))
        (Complex.exp (Complex.I * (π * p.1)) • (Complex.I * π) •
          Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
      have h1 := (Complex.ofRealCLM.comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt.const_mul (Complex.I * π) (x := p)
      refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)).cexp
      simp [mul_assoc]
    have hNd := ((hbp p).sub_const ((π / 2 : ℝ) : ℂ)).mul hed
    have e : N = (fun q : ℝ × ℝ => ((bigonFun q.2 : ℝ) : ℂ) - ((π / 2 : ℝ) : ℂ)) *
        fun q : ℝ × ℝ => Complex.exp (Complex.I * (π * q.1)) := funext fun q => by simp [hN]
    rw [← e] at hNd
    have hI := congrArg (fun r : ℝ => (r : ℂ)) (hexp p.2)
    have hee : Complex.exp (Complex.I * (π * p.1)) *
        Complex.exp (-(Complex.I * (π * p.1))) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [modeOperator_add _ hMf hNk hp, modeOperator_mul _ crossingCoefficient.toFun hp hMd
      hf.differentiableOn, modeOperator_mul _ crossingCoefficient.toFun hp hNd
      hk.differentiableOn, hfh hp, hkh hp]
    simp [hM, hN, bigonCoefficient, crossingCoefficient] at hI ⊢
    generalize Complex.exp (Complex.I * (π * p.1)) = E at hee ⊢
    generalize Complex.exp (-(Complex.I * (π * p.1))) = E' at hee ⊢
    linear_combination h p * hI + h p * Complex.exp (x p.2) * (bigonFun p.2 - π / 2) * hee +
      (π ^ 2 / 2 - π * bigonFun p.2) * E * k p * Complex.I_sq
  obtain ⟨c, hc, -, hcw⟩ := bigonCoefficient.exists_eq_zeroMode (hMf.add hNk) (fun t => by
    have e1 : Complex.exp (Complex.I * (π * ((1 : ℝ) : ℂ))) = -1 := by
      rw [mul_comm, Complex.ofReal_one, mul_one, Complex.exp_pi_mul_I]
    simp only [hM, hN, e1]
    simp [(hf0 t).1, (hf0 t).2, (hk0 t).1, (hk0 t).2]) hzero
  have hc0 := bigonCoefficient_eq_mul hc
  -- one of the two solutions, written as a decaying function and a bounded one
  have hv := (isRapid_coord bigonVelocity_mem.1).hasBoundedDeriv
  have hg := (hv.bilinear (ContinuousLinearMap.mul ℝ ℂ) (hf.add hkr).hasBoundedDeriv
    uniqueDiffOn_strip).add (hb.contDiff_comp
      (φ := fun r => ((4 * c 0 / π ^ 2 * (π / 2 + r) : ℝ) : ℂ))
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_const.add contDiff_id)))
      uniqueDiffOn_strip) uniqueDiffOn_strip
  refine ⟨fun p => ((Real.exp (x p.2) : ℝ) : ℂ) * f p, ?_, fun t => ?_, fun p hp => ?_⟩
  · refine (hg.contDiff_comp (φ := fun z => z / 2) (contDiff_id.div_const 2)
      uniqueDiffOn_strip).congr fun p hp => ?_
    have hw := hcw hp
    set a := Real.exp (x p.2) with ha
    have ha0 : 0 < a := Real.exp_pos _
    have ha1 : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
    have ha2 : (a : ℂ) ^ 2 + 1 ≠ 0 := by exact_mod_cast (by positivity : a ^ 2 + 1 ≠ 0)
    have hcosh : Real.cosh (π / 2 * p.2) = (a ^ 2 + 1) / (2 * a) := by
      rw [Real.cosh_eq, Real.exp_neg, ← show a = Real.exp (π / 2 * p.2) from rfl]
      field_simp
    have hbf : bigonFun p.2 = π / 2 * ((a ^ 2 - 1) / (a ^ 2 + 1)) := by
      rw [bigonFun, Real.tanh_eq_sinh_div_cosh, hcosh, Real.sinh_eq, Real.exp_neg,
        ← show a = Real.exp (π / 2 * p.2) from rfl]
      field_simp
    have hV : bigonVelocity p 0 = ((2 * a / (a ^ 2 + 1) : ℝ) : ℂ) := by
      rw [bigonVelocity, toSection_apply hp, hcosh, inv_div]
    simp only [hM, hN, hc0 p.2, hcosh, hbf, bigonCoefficient, Pi.add_apply,
      ContinuousLinearMap.mul_apply', hV] at hw ⊢
    push_cast at hw ⊢
    generalize Complex.exp (Complex.I * (π * p.1)) = E at hw ⊢
    have hπ0 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp at hw ⊢
    linear_combination 2 * a * hw
  · simp [(hf0 t).1, (hf0 t).2]
  · have hE : HasFDerivAt (fun q : ℝ × ℝ => ((Real.exp (x q.2) : ℝ) : ℂ))
        (Complex.ofRealCLM.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (Real.exp (x p.2) * (π / 2)))) p :=
      (Complex.ofRealCLM.hasFDerivAt.comp p ((hxd p.2).exp.hasFDerivAt.comp p
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)).congr_fderiv
          (ContinuousLinearMap.ext fun v => by simp)
    rw [modeOperator_mul _ crossingCoefficient.toFun hp hE hf.differentiableOn, hfh hp]
    have : Complex.exp (x p.2) * Complex.exp (-(x p.2 : ℂ)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    simp [crossingCoefficient]
    linear_combination h p * this

end FloerAnalysis.Orientation
