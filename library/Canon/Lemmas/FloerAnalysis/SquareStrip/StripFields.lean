/-
Fields of linear maps along the strip, continued to the plane.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.FrameMaps
import Canon.Lemmas.FloerAnalysis.SquareStrip.WideStrip

/-!
# Fields along the strip

Potentials and changes of frame along the strip `[0, 1] × ℝ` are continued to functions on the
plane.  So they give operators between paths of functions on a wider interval.

## Main results

* `FloerAnalysis.Orientation.exists_pageField`: fields which are one near the edges.
* `FloerAnalysis.Orientation.exists_stripField`: potentials.
* `FloerAnalysis.Orientation.isSliceTerm_pageStripTerm`: **the terms of potentials.**
-/

open scoped ContDiff Topology BoundedContinuousFunction
open Set Filter MeasureTheory HeegaardFloer

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- Linear maps for hermitian vectors. -/
abbrev hermitianMap (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d) :=
  (hermitian d).conjContinuousAlgEquiv A

theorem hermitianMap_apply (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (v : Fin d → ℂ) :
    hermitianMap A (hermitian d v) = hermitian d (A v) := by
  change hermitian d (A ((hermitian d).symm (hermitian d v))) = _
  rw [(hermitian d).symm_apply_apply]

/-- **Fields which are one near the edges**, continued to the plane. -/
theorem exists_pageField {N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hN : HasBoundedDeriv N strip)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (h1 : ∀ p ∈ strip, p.1 ≤ ℓ ∨ 1 - ℓ ≤ p.1 → N p = 1) :
    ∃ M M₁ M₂ : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d),
      (∀ s t, HasDerivAt (fun s => M (s, t)) (M₁ (s, t)) s) ∧
      (∀ s t, HasDerivAt (fun t => M (s, t)) (M₂ (s, t)) t) ∧
      (∀ s ∉ Ioo (0 : ℝ) 1, ∀ t, M (s, t) = 1) ∧ ∀ p ∈ strip, M p = hermitianMap (N p) ∧
        M₁ p = hermitianMap (fderivWithin ℝ N strip p (1, 0)) ∧
        M₂ p = hermitianMap (fderivWithin ℝ N strip p (0, 1)) := by
  classical
  let G (p : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := if p ∈ strip then N p else 1
  have hG (p : ℝ × ℝ) (hp : p ∈ strip) : G p = N p := if_pos hp
  have hG1 (p : ℝ × ℝ) (hp : p.1 < ℓ ∨ 1 - ℓ < p.1) : G p = 1 := by
    by_cases h : p ∈ strip
    · rw [hG p h, h1 p h (hp.imp le_of_lt le_of_lt)]
    · exact if_neg h
  have hs : ContDiff ℝ ∞ G := by
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    by_cases hp : p.1 ∈ Ioo (0 : ℝ) 1
    · have h2 : strip ∈ 𝓝 p := prod_mem_nhds (Icc_mem_nhds hp.1 hp.2) univ_mem
      exact (hN.1.contDiffAt h2).congr_of_eventuallyEq (by
        filter_upwards [h2] with q hq using hG q hq)
    · have h2 : ∀ᶠ q in 𝓝 p, q.1 < ℓ ∨ 1 - ℓ < q.1 := by
        rcases not_and_or.1 hp with h | h
        · exact ((continuous_fst.tendsto p).eventually_lt_const
            (lt_of_le_of_lt (not_lt.1 h) hℓ)).mono fun _ => .inl
        · exact ((continuous_fst.tendsto p).eventually_const_lt
            (lt_of_lt_of_le (by linarith) (not_lt.1 h))).mono fun _ => .inr
      exact contDiffAt_const.congr_of_eventuallyEq (h2.mono hG1)
  have hd (p : ℝ × ℝ) (hp : p ∈ strip) : fderiv ℝ G p = fderivWithin ℝ N strip p := by
    rw [← (hs.differentiable (by simp) p).fderivWithin (uniqueDiffOn_strip p hp),
      fderivWithin_congr hG (hG p hp)]
  obtain ⟨C, hC⟩ := hN.2 0
  obtain ⟨C', hC'⟩ := hN.2 1
  have hC0 (p : ℝ × ℝ) : ‖G p‖ ≤ max C ‖(1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))‖ := by
    by_cases hp : p ∈ strip
    · rw [hG p hp]
      exact (by simpa using hC p hp : ‖N p‖ ≤ C).trans (le_max_left _ _)
    · rw [show G p = 1 from if_neg hp]
      exact le_max_right _ _
  have hC1 (p : ℝ × ℝ) : ‖fderiv ℝ G p‖ ≤ max C' 0 := by
    by_cases hp : p ∈ strip
    · rw [hd p hp]
      exact ((norm_iteratedFDerivWithin_one _ (uniqueDiffOn_strip p hp)).symm.trans_le
        (hC' p hp)).trans (le_max_left _ _)
    · have h2 : G =ᶠ[𝓝 p] fun _ => 1 := by
        filter_upwards [(isClosed_Icc.prod isClosed_univ).isOpen_compl.mem_nhds hp] with q hq
        exact if_neg hq
      rw [h2.fderiv_eq, fderiv_const_apply, norm_zero]
      exact le_max_right _ _
  let e : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) →L[ℝ] EuclideanSpace ℂ (Fin d) →L[ℝ]
    EuclideanSpace ℂ (Fin d) := (hermitian d).conjContinuousAlgEquiv
  have hf (v : ℝ × ℝ) : Continuous fun p => fderiv ℝ G p v :=
    (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hv (v : ℝ × ℝ) (p : ℝ × ℝ) : ‖e (fderiv ℝ G p v)‖ ≤ ‖e‖ * (max C' 0 * ‖v‖) :=
    e.le_opNorm_of_le ((fderiv ℝ G p).le_of_opNorm_le (hC1 p) v)
  refine ⟨.ofNormedAddCommGroup (fun p => e (G p)) (e.continuous.comp hs.continuous) _
      fun p => e.le_opNorm_of_le (hC0 p),
    .ofNormedAddCommGroup (fun p => e (fderiv ℝ G p (1, 0))) (e.continuous.comp (hf _)) _ (hv _),
    .ofNormedAddCommGroup (fun p => e (fderiv ℝ G p (0, 1))) (e.continuous.comp (hf _)) _ (hv _),
    fun s t => ?_, fun s t => ?_, fun s hs t => ?_, fun p hp => ⟨?_, ?_, ?_⟩⟩
  · exact e.hasFDerivAt.comp_hasDerivAt s ((hs.differentiable (by simp)
      _).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t)))
  · exact e.hasFDerivAt.comp_hasDerivAt t ((hs.differentiable (by simp)
      _).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t)))
  · refine (congrArg e (hG1 (s, t) ?_)).trans (map_one (hermitian d).conjContinuousAlgEquiv)
    rcases not_and_or.1 hs with h | h
    · exact .inl (lt_of_le_of_lt (not_lt.1 h) hℓ)
    · exact .inr (lt_of_lt_of_le (by linarith) (not_lt.1 h))
  · exact congrArg e (hG p hp)
  · exact congrArg (fun L => e (L (1, 0))) (hd p hp)
  · exact congrArg (fun L => e (L (0, 1))) (hd p hp)

/-- Potentials along the strip, continued to the plane. -/
theorem exists_stripField {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : ContinuousOn A strip)
    {C : ℝ} (hC : ∀ p ∈ strip, ‖A p‖ ≤ C) :
    ∃ S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d),
      ∀ p ∈ strip, S p = hermitianMap (-(Gauge.mulI d * A p)) := by
  let i (p : ℝ × ℝ) : ℝ × ℝ := (projIcc (0 : ℝ) 1 zero_le_one p.1, p.2)
  have hi (p : ℝ × ℝ) : i p ∈ strip := ⟨Subtype.coe_prop _, mem_univ _⟩
  let e : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) →L[ℝ] EuclideanSpace ℂ (Fin d) →L[ℝ]
    EuclideanSpace ℂ (Fin d) := (hermitian d).conjContinuousAlgEquiv
  have h1 : Continuous fun p => A (i p) := hA.comp_continuous (by fun_prop) hi
  refine ⟨.ofNormedAddCommGroup (fun p => e (-(Gauge.mulI d * A (i p))))
    (e.continuous.comp (continuous_const.mul h1).neg)
    (‖e‖ * (‖Gauge.mulI d‖ * C)) fun p => e.le_opNorm_of_le ?_, fun p hp => ?_⟩
  · rw [norm_neg]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hC _ (hi p)) (norm_nonneg _))
  · have h2 : i p = p := Prod.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one hp.1)) rfl
    exact congrArg (fun q => e (-(Gauge.mulI d * A q))) h2

/-- Potentials along the strip as terms of operators on paths. -/
theorem isSliceTerm_pageStripTerm
    {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
    {A : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {t : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, S (s, t) = hermitianMap (-(Gauge.mulI d * A s))) :
    IsSliceTerm A (pageStripTerm 0 1 S t) := by
  intro f g hf
  have h1 (x : IntervalFunctions d 0 1) : changeInterval 0 1 0 1 x = x := by
    refine Lp.ext ?_
    filter_upwards [coeFn_changeInterval (α := 0) (β := 1) x, ae_restrict_mem measurableSet_Icc]
      with s h1 hs
    rw [h1, indicator_of_mem hs]
  have h2 : pageStripTerm 0 1 S t f = sliceTerm 0 1 S t f - intervalMass 0 1 • f := by
    rw [pageStripTerm_apply]
    change changeInterval 0 1 0 1 (sliceTerm 0 1 S t (changeInterval 0 1 0 1 f)) - _ = _
    rw [h1, h1]
    rfl
  rw [h2]
  filter_upwards [Lp.coeFn_sub (sliceTerm 0 1 S t f) (intervalMass 0 1 • f),
    Lp.coeFn_smul (intervalMass 0 1) f, coeFn_fibreMul (timeSlice S t) f, hf,
    ae_restrict_mem measurableSet_Icc] with s h3 h4 h5 h6 hs
  rw [h3, Pi.sub_apply, h4, Pi.smul_apply]
  refine (congrArg (· - intervalMass 0 1 • f s) h5).trans ?_
  rw [timeSlice_apply, h s hs, h6, hermitianMap_apply, ← map_smul, ← map_sub,
    squarePotential_apply]
  refine congrArg (hermitian d) ?_
  have h7 : Complex.I • ((intervalMass 0 1 : ℝ) : ℂ) • Complex.I • g s =
      -(intervalMass 0 1 • g s) := by
    rw [smul_comm Complex.I, smul_smul Complex.I, Complex.I_mul_I, neg_one_smul, smul_neg,
      Complex.coe_smul]
  change -(Complex.I • A s (g s)) - _ = _
  rw [smul_sub, h7]
  abel

end FloerAnalysis.Orientation
