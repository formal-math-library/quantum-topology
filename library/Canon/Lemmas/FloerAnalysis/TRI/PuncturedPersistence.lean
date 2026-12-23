/-
A regular zero on the punctured strip without kernel persists under a change of the coefficients.
-/
import Canon.Lemmas.FloerAnalysis.CONT.PersistenceEquation
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedOpenness

/-!
# Persistence of a zero on the punctured strip

Let the derivative in the section of the equation of coefficients `a`, `b` be an isomorphism at a
zero `ξ₀`.  Coefficients `an i`, `bn i` with common ends that tend to these uniformly, with their
derivatives in the value, have eventually one zero in a fixed ball about `ξ₀`, and these zeros
tend to `ξ₀`.

## Main results

* `FloerAnalysis.Punctured.tendsto_puncturedMap_slice`: the values of the equations converge.
* `FloerAnalysis.Punctured.exists_persistent_zero`: the persistent zero.
-/

open MeasureTheory Set Metric Filter HeegaardFloer
open scoped ENNReal ContDiff Topology

noncomputable section

namespace FloerAnalysis.Punctured

variable {d : ℕ} {C : Finset ℝ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {U : Set P} {ρ R r : ℝ} {a : TR.LeadCoeff d P} {b : TR.ZeroCoeff d P}
  {ι : Type*} {l : Filter ι} {an : ι → TR.LeadCoeff d P} {bn : ι → TR.ZeroCoeff d P} {c : P}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {hC : IsSpaced C}

/-- Uniformly close coefficients give values of the equation at one section that are close in
`L^p`. -/
theorem tendsto_puncturedMap_slice (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsPuncturedCoeff C U ρ R a b) (hn : ∀ i, IsPuncturedCoeff C U ρ R (an i) (bn i))
    (hc : c ∈ U) (hrρ : r < ρ) {ξ : PuncturedSections d hC p} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hξr : ∀ x, ‖rep ξ x‖ + r₀ ≤ r)
    (hclose : ∀ ε > 0, ∀ᶠ i in l, ∀ x ∈ puncturedStrip C, ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
      ‖an i x (c, v) - a x (c, v)‖ ≤ ε ∧
      ‖scaledZero C (bn i) x (c, v) - scaledZero C b x (c, v)‖ ≤ ε ∧
      ‖scale C x • fderiv ℝ (fun v => bn i x (c, v)) v -
        scale C x • fderiv ℝ (fun v => b x (c, v)) v‖ ≤ ε) :
    Tendsto (fun i => puncturedMap (an i) (bn i) (c, ξ)) l
      (𝓝 (puncturedMap a b (c, ξ))) := by
  have hr : 0 < r := by linarith [hξr 0, norm_nonneg (rep ξ 0)]
  obtain ⟨J, -, hJ⟩ := exists_jets_injective (d := d) (hC := hC) hp hp'
  obtain ⟨K, hKr, hKa, hKb, -, hKD⟩ := exists_coefficients p h hc hr hrρ
  choose Kn hKnr hKna hKnb _ hKnD using fun i => exists_coefficients p (hn i) hc hr hrρ
  have hval : ∀ᵐ x ∂puncturedMeasure C, ‖J.val ξ x‖ ≤ r :=
    (hJ ξ).mono fun x hx => by rw [hx.1]; linarith [hξr x]
  have hin : K.InBall J ξ := hval.mono fun x hx => by rw [mem_closedBall_zero_iff, hKr]; exact hx
  have hb0 : Tendsto (fun i => (eLpNorm (fun x => (Kn i).b x 0 - K.b x 0) p
      (puncturedMeasure C)).toReal) l (𝓝 0) := by
    simp only [hKnb, hKb]
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_eLpNorm_scaledZero_sub (p := p) h hn hc fun ε hε =>
        (hclose ε hε).mono fun i hi x hx => (hi x hx 0 (mem_closedBall_self hr.le)).2.1)
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  set A := ‖J.dt ξ‖ + ‖J.val ξ‖ + 1
  have hA : 0 < A := by positivity
  have hAe : η / 2 / A * A = η / 2 := by field_simp
  filter_upwards [hclose (η / 2 / A) (by positivity), hb0.eventually_lt_const (half_pos hη)]
    with i hi hib
  have hin' : (Kn i).InBall J ξ := hval.mono fun x hx => by
    rw [mem_closedBall_zero_iff, hKnr]; exact hx
  rw [← op_eq_puncturedMap hJ hKa hKb hin, ← op_eq_puncturedMap hJ (hKna i) (hKnb i) hin',
    dist_eq_norm]
  refine (norm_op_sub_op_le J (c := K) (c' := Kn i) (ε := η / 2 / A) (by positivity) hr.le
    hKr.ge (hKnr i).ge hval ?_).trans_lt ?_
  · filter_upwards [ae_mem_puncturedStrip C] with x hx z hz
    rw [hKna, hKa, hKnD, hKD]
    exact ⟨(hi x hx z hz).1, (hi x hx z hz).2.2⟩
  have h1 : η / 2 / A * (‖J.dt ξ‖ + ‖J.val ξ‖) ≤ η / 2 :=
    (mul_le_mul_of_nonneg_left (by simp [A]) (by positivity)).trans hAe.le
  linarith [mul_add (η / 2 / A) ‖J.dt ξ‖ ‖J.val ξ‖]

/-- **A zero without kernel persists.**  Eventually the equations have exactly one zero in one
ball about `ξ₀`, and these zeros tend to `ξ₀`. -/
theorem exists_persistent_zero (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsPuncturedCoeff C U ρ R a b) (hn : ∀ i, IsPuncturedCoeff C U ρ R (an i) (bn i))
    (hc : c ∈ U) (hrρ : r < ρ) {ξ₀ : PuncturedSections d hC p} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hξr : ∀ x, ‖rep ξ₀ x‖ + r₀ ≤ r) (hzero : puncturedMap a b (c, ξ₀) = 0)
    (hclose : ∀ ε > 0, ∀ᶠ i in l, ∀ x ∈ puncturedStrip C, ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
      ‖an i x (c, v) - a x (c, v)‖ ≤ ε ∧
      ‖fderiv ℝ (fun v => an i x (c, v)) v - fderiv ℝ (fun v => a x (c, v)) v‖ ≤ ε ∧
      ‖scaledZero C (bn i) x (c, v) - scaledZero C b x (c, v)‖ ≤ ε ∧
      ‖scale C x • fderiv ℝ (fun v => bn i x (c, v)) v -
        scale C x • fderiv ℝ (fun v => b x (c, v)) v‖ ≤ ε)
    (hbij : Function.Bijective (fderiv ℝ (fun η => puncturedMap a b (c, η)) ξ₀)) :
    ∃ δ > 0, ∃ η : ι → PuncturedSections d hC p, Tendsto η l (𝓝 ξ₀) ∧
      ∀ᶠ i in l, puncturedMap (an i) (bn i) (c, η i) = 0 ∧
        InjOn (fun ζ => puncturedMap (an i) (bn i) (c, ζ)) (closedBall ξ₀ δ) := by
  have := completeSpace_puncturedSections (d := d) (hC := hC) hp hp'
  set L := fderiv ℝ (fun η => puncturedMap a b (c, η)) ξ₀
  let e := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.2 hbij.1)
    (LinearMap.range_eq_top.2 hbij.2)
  obtain ⟨J, -, hJ⟩ := exists_jets_injective (d := d) (hC := hC) hp hp'
  have hr : 0 < r := by linarith [hξr 0, norm_nonneg (rep ξ₀ 0)]
  choose Kn hKnr hKna hKnb _ _ using fun i => exists_coefficients p (hn i) hc hr hrρ
  have hfilt : ∀ ε > 0, ∀ᶠ q : ι × PuncturedSections d hC p in l ×ˢ 𝓝 ξ₀,
      ∀ x ∈ puncturedStrip C, ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
      ‖an q.1 x (c, v) - a x (c, v)‖ ≤ ε ∧
      ‖fderiv ℝ (fun v => an q.1 x (c, v)) v - fderiv ℝ (fun v => a x (c, v)) v‖ ≤ ε ∧
      ‖scale C x • fderiv ℝ (fun v => bn q.1 x (c, v)) v -
        scale C x • fderiv ℝ (fun v => b x (c, v)) v‖ ≤ ε := fun ε hε =>
    (tendsto_fst.eventually (hclose ε hε)).mono fun q hq x hx v hv =>
      ⟨(hq x hx v hv).1, (hq x hx v hv).2.1, (hq x hx v hv).2.2.2⟩
  have hderiv := tendsto_fderiv_puncturedMap_slice hp hp' h
    (an := fun q : ι × PuncturedSections d hC p => an q.1) (bn := fun q => bn q.1)
    (fun q => hn q.1) hc hrρ hr₀ hξr hfilt tendsto_snd
  -- differentiability near the centre
  obtain ⟨σ, hσ, hsmall⟩ : ∃ σ > 0, J.supConst * σ ≤ r₀ / 2 := by
    refine ⟨r₀ / 2 / (J.supConst + 1), div_pos (half_pos hr₀) (by linarith [J.supConst_nonneg]),
      ?_⟩
    rw [← mul_div_assoc, div_le_iff₀ (by linarith [J.supConst_nonneg])]
    nlinarith [J.supConst_nonneg]
  have hdiff : ∀ i, ∀ w : PuncturedSections d hC p, ‖w‖ ≤ σ →
      DifferentiableAt ℝ (fun η => puncturedMap (an i) (bn i) (c, η)) (ξ₀ + w) := by
    intro i w hw
    have hv : ∀ᵐ x ∂puncturedMeasure C, ‖J.val (ξ₀ + w) x‖ + r₀ / 2 ≤ r := by
      filter_upwards [hJ ξ₀, J.ae_norm_val_le w,
        (J.val.map_add ξ₀ w) ▸ Lp.coeFn_add (J.val ξ₀) (J.val w)] with x h₁ h₂ h₃
      rw [h₃, Pi.add_apply]
      have := mul_le_mul_of_nonneg_left hw J.supConst_nonneg
      have h₄ : ‖J.val ξ₀ x‖ = ‖rep ξ₀ x‖ := congrArg norm h₁.1
      linarith [norm_add_le (J.val ξ₀ x) (J.val w x), hξr x]
    have hin : (Kn i).InBall J (ξ₀ + w) := hv.mono fun x hx => by
      rw [mem_closedBall_zero_iff, hKnr]; linarith
    exact (hasFDerivAt_puncturedMap_slice hJ (hKna i) (hKnb i) hin (half_pos hr₀)
      (hv.mono fun x hx => (hKnr i).symm ▸ hx)).differentiableAt
  obtain ⟨δ, hδ, η, hη, hev⟩ := Persistence.exists_zero_of_close e
    (N := fun i w => puncturedMap (an i) (bn i) (c, ξ₀ + w)) (l := l) (fun ε hε => by
      obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.1 ((Metric.tendsto_nhds
        (α := PuncturedSections d hC p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C))).1 hderiv ε hε)
      obtain ⟨δ, hδ, hδB⟩ := nhds_basis_closedBall.mem_iff.1 hB
      refine ⟨min δ σ, lt_min hδ hσ, eventually_of_mem hA fun i hi w hw => ?_⟩
      rw [mem_closedBall_zero_iff, le_min_iff] at hw
      refine ⟨fderiv ℝ (fun η => puncturedMap (an i) (bn i) (c, η)) (ξ₀ + w),
        by
          simpa [Function.comp_def] using (hdiff i w hw.2).hasFDerivAt.comp w
            ((hasFDerivAt_id w).const_add ξ₀), ?_⟩
      have := hAB (mk_mem_prod hi (hδB (show ξ₀ + w ∈ closedBall ξ₀ δ by simpa using hw.1)))
      exact ((dist_eq_norm (E := PuncturedSections d hC p →L[ℝ]
        Lp (Fin d → ℂ) p (puncturedMeasure C)) _ _).ge.trans this.le))
    (by
      have h0 := tendsto_puncturedMap_slice (ξ := ξ₀) hp hp' h hn hc hrρ hr₀ hξr
        fun ε hε => (hclose ε hε).mono fun i hi x hx v hv =>
          ⟨(hi x hx v hv).1, (hi x hx v hv).2.2.1, (hi x hx v hv).2.2.2⟩
      simpa [hzero] using h0)
  refine ⟨δ, hδ, fun i => ξ₀ + η i, by simpa using hη.const_add ξ₀,
    hev.mono fun i hi => ⟨hi.1, fun z hz z' hz' heq => ?_⟩⟩
  rw [mem_closedBall_iff_norm] at hz hz'
  have := hi.2 (mem_closedBall_zero_iff.2 hz) (mem_closedBall_zero_iff.2 hz')
    (by simpa using heq)
  simpa using this

end FloerAnalysis.Punctured
