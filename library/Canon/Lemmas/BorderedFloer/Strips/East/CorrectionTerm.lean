/-
The term that merging levels add to the equation at east infinity.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.Corrections
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Extension

/-!
# The equation across the merging of levels

A map with chords at the heights `t₀ + δ j` is the map with the merged chord times the exponential
of the correction, cut off away from the puncture.  In the chart at east infinity this adds to the
term of order zero the derivative of the cut-off times the correction.  That is smooth in the
heights `δ` of all signs and orders and vanishes with them, so the equation of the curves near a
collision is a smooth equation with the heights as parameters.

## Main definitions

* `BorderedFloer.Strips.East.cutCorrection`: the correction, cut off.
* `BorderedFloer.Strips.East.correctionTerm`: the term it adds.

## Main results

* `BorderedFloer.Strips.East.equation_cutCorrection`: it is that term.
* `BorderedFloer.Strips.East.contDiffOn_correctionTerm`: smoothness up to the puncture.
* `BorderedFloer.Strips.East.isSmoothStripCoeff_correction`: coefficients with the heights.
-/

open scoped ContDiff Topology
open Set Filter Metric SectorPuncture FloerAnalysis HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips.East

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

/-- The coordinate about `1 + i t₀` of a point of the plane, real on the edge at one. -/
def edgeCoord (t₀ : ℝ) (x : ℝ × ℝ) : ℂ :=
  -Complex.I * (toC x - 1 - t₀ * Complex.I)

variable {m : ℕ}

/-- The correction, cut off by `φ`. -/
def cutCorrection (κ : Fin m → ℝ) (t₀ : ℝ) (φ : ℝ × ℝ → ℝ) (δ : Fin m → ℝ) (x : ℝ × ℝ) : ℂ :=
  (φ x : ℂ) * correction κ δ (edgeCoord t₀ x)

/-- What the cut off correction adds to the equation. -/
def correctionTerm (κ : Fin m → ℝ) (t₀ : ℝ) (φ : ℝ × ℝ → ℝ) (δ : Fin m → ℝ) (x : ℝ × ℝ) : ℂ :=
  ((fderiv ℝ φ x (1, 0) : ℂ) + Complex.I * fderiv ℝ φ x (0, 1)) *
    correction κ δ (edgeCoord t₀ x)

variable {κ : Fin m → ℝ} {t₀ : ℝ} {φ : ℝ × ℝ → ℝ} {δ : Fin m → ℝ} {x : ℝ × ℝ}

/-- The coordinate is smooth. -/
theorem contDiff_edgeCoord {n : ℕ∞ω} : ContDiff ℝ n (edgeCoord t₀) :=
  contDiff_const.mul ((toC.contDiff.sub contDiff_const).sub contDiff_const)

/-- The derivative of the coordinate. -/
theorem hasFDerivAt_edgeCoord (x : ℝ × ℝ) :
    HasFDerivAt (edgeCoord t₀) ((-Complex.I) • toC.toContinuousLinearMap) x :=
  ((toC.hasFDerivAt.sub_const 1).sub_const (t₀ * Complex.I)).const_mul (-Complex.I)

/-- On the edge at one the coordinate is the height. -/
theorem edgeCoord_one (t₀ t : ℝ) : edgeCoord t₀ (1, t) = ((t - t₀ : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [edgeCoord]

/-- On that edge the cut off correction is real. -/
theorem cutCorrection_im (hδ : ∀ j, |δ j| < ‖edgeCoord t₀ x‖) (hx : x.1 = 1) :
    (cutCorrection κ t₀ φ δ x).im = 0 := by
  obtain ⟨s, t⟩ := x
  subst hx
  have h := correction_conj (κ := κ) hδ
  rw [edgeCoord_one, Complex.conj_ofReal] at h
  rw [cutCorrection, edgeCoord_one, Complex.mul_im, Complex.conj_eq_iff_im.1 h.symm]
  simp

/-- The term vanishes with the heights. -/
theorem correctionTerm_zero (κ : Fin m → ℝ) (t₀ : ℝ) (φ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    correctionTerm κ t₀ φ 0 x = 0 := by
  simp [correctionTerm, correction_zero]

/-- The term vanishes where the cut-off is constant. -/
theorem correctionTerm_of_eventuallyEq {c : ℝ} (h : φ =ᶠ[𝓝 x] fun _ => c) :
    correctionTerm κ t₀ φ δ x = 0 := by
  simp [correctionTerm, h.fderiv_eq]

/-- **The cut off correction solves the equation up to the term.** -/
theorem equation_cutCorrection (hφ : DifferentiableAt ℝ φ x)
    (hδ : ∀ j, |δ j| < ‖edgeCoord t₀ x‖) :
    fderiv ℝ (cutCorrection κ t₀ φ δ) x (1, 0) +
        Complex.I * fderiv ℝ (cutCorrection κ t₀ φ δ) x (0, 1) =
      correctionTerm κ t₀ φ δ x := by
  set D := deriv (correction κ δ) (edgeCoord t₀ x)
  have hc : HasFDerivAt (fun y => correction κ δ (edgeCoord t₀ y))
      (D • ((-Complex.I) • toC.toContinuousLinearMap)) x :=
    (differentiableAt_correction κ hδ).hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_edgeCoord x)
  have h : HasFDerivAt (cutCorrection κ t₀ φ δ)
      (((φ x : ℂ)) • (D • ((-Complex.I) • toC.toContinuousLinearMap)) +
        correction κ δ (edgeCoord t₀ x) • Complex.ofRealCLM.comp (fderiv ℝ φ x)) x :=
    ((Complex.ofRealCLM.hasFDerivAt).comp x hφ.hasFDerivAt).mul hc
  rw [h.fderiv]
  simp only [correctionTerm, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, Complex.ofRealCLM_apply, smul_eq_mul,
    Complex.equivRealProdCLM_symm_apply, Complex.ofReal_one, Complex.ofReal_zero]
  linear_combination (-(φ x : ℂ)) * D * Complex.I * Complex.I_sq

/-- **The term is smooth up to the puncture.** -/
theorem contDiffOn_correctionTerm (κ : Fin m → ℝ) (hφ : ContDiff ℝ ∞ φ) {ρ : ℝ} (hρ : 0 < ρ)
    (hone : ∀ y, ‖edgeCoord t₀ y‖ < 2 * ρ → φ y = 1) :
    ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin m → ℝ) => correctionTerm κ t₀ φ q.2 q.1)
      (univ ×ˢ ball 0 ρ) := by
  rintro ⟨y, δ⟩ ⟨-, hδ⟩
  have hO : IsOpen {y | ‖edgeCoord t₀ y‖ < 2 * ρ} :=
    isOpen_lt (contDiff_edgeCoord (n := (∞ : ℕ∞ω))).continuous.norm continuous_const
  rcases lt_or_ge ‖edgeCoord t₀ y‖ (2 * ρ) with hy | hy
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_ |>.contDiffWithinAt
    filter_upwards [(hO.preimage continuous_fst).mem_nhds (x := (y, δ)) hy] with q hq
    exact correctionTerm_of_eventuallyEq ((hO.eventually_mem hq).mono fun z hz => hone z hz)
  · have hj : ∀ j, |δ j| < ‖edgeCoord t₀ y‖ := fun j =>
      ((norm_le_pi_norm δ j).trans_lt (mem_ball_zero_iff.1 hδ)).trans_le (by linarith)
    have hd : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right le_rfl
    have h1 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × (Fin m → ℝ) =>
        (fderiv ℝ φ q.1 (1, 0) : ℂ) + Complex.I * fderiv ℝ φ q.1 (0, 1)) :=
      ((Complex.ofRealCLM.contDiff.comp (hd.clm_apply contDiff_const)).add
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hd.clm_apply contDiff_const)))).comp
          contDiff_fst
    have h2 : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × (Fin m → ℝ) =>
        correction κ q.2 (edgeCoord t₀ q.1)) (y, δ) :=
      (contDiffAt_correction κ hj).comp (f := fun q : (ℝ × ℝ) × (Fin m → ℝ) =>
        (q.2, edgeCoord t₀ q.1)) (y, δ)
        (contDiff_snd.prodMk (contDiff_edgeCoord.comp contDiff_fst)).contDiffAt
    exact (h1.contDiffAt.mul h2).contDiffWithinAt

/-- **The coefficients with the heights as parameters.** -/
theorem isSmoothStripCoeff_correction {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {U : Set Q} {ρ' R : ℝ} {a : TR.LeadCoeff 1 Q} {b : TR.ZeroCoeff 1 Q}
    (h : TR.IsSmoothStripCoeff U ρ' R a b) (κ : Fin m → ℝ) (hφ : ContDiff ℝ ∞ φ) {ρ : ℝ}
    (hρ : 0 < ρ) (hone : ∀ y, ‖edgeCoord t₀ y‖ < 2 * ρ → φ y = 1)
    (hsupp : tsupport φ ⊆ {y | |y.2| < R}) :
    TR.IsSmoothStripCoeff (U ×ˢ ball (0 : Fin m → ℝ) ρ) ρ' R (fun x z => a x (z.1.1, z.2))
      fun x z => b x (z.1.1, z.2) +
        scalarEquiv.symm (correctionTerm κ t₀ φ z.1.2 x) := by
  have hproj : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × (Q × (Fin m → ℝ)) × (Fin 1 → ℂ) =>
      (q.1, q.2.1.1, q.2.2)) :=
    contDiff_fst.prodMk ((contDiff_fst.comp (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd))
  have hmaps : MapsTo (fun q : (ℝ × ℝ) × (Q × (Fin m → ℝ)) × (Fin 1 → ℂ) =>
      (q.1, q.2.1.1, q.2.2)) (strip ×ˢ (U ×ˢ ball 0 ρ) ×ˢ ball 0 ρ')
      (strip ×ˢ U ×ˢ ball 0 ρ') := fun q hq => ⟨hq.1, hq.2.1.1, hq.2.2⟩
  have hzero : ∀ y : ℝ × ℝ, R ≤ |y.2| → ∀ δ, correctionTerm κ t₀ φ δ y = 0 := fun y hy δ =>
    correctionTerm_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 fun hy' =>
      (show |y.2| < R from hsupp hy').not_ge hy)
  refine ⟨h.isOpen.prod isOpen_ball, h.radius_pos, h.contDiffOn_lead.comp hproj.contDiffOn hmaps,
    (h.contDiffOn_zero.comp hproj.contDiffOn hmaps).add (scalarEquiv.symm.contDiff.comp_contDiffOn
      ((contDiffOn_correctionTerm κ hφ hρ hone).comp
        (contDiff_fst.prodMk (contDiff_snd.comp (contDiff_fst.comp contDiff_snd))).contDiffOn
        fun q hq => ⟨mem_univ _, hq.2.1.2⟩)),
    fun s hs t ht z hz => ?_, fun s hs t ht z hz => ?_, fun y hy hR c hc => ?_⟩
  · obtain ⟨e1, e2⟩ := h.static_pos s hs t ht (z.1.1, z.2) ⟨hz.1.1, hz.2⟩
    refine ⟨e1, ?_⟩
    show _ + _ = _ + _
    rw [e2, hzero _ (ht.trans (le_abs_self t)), hzero _ (le_abs_self R)]
  · obtain ⟨e1, e2⟩ := h.static_neg s hs t ht (z.1.1, z.2) ⟨hz.1.1, hz.2⟩
    refine ⟨e1, ?_⟩
    show _ + _ = _ + _
    rw [e2, hzero _ ((by linarith : R ≤ -t).trans (neg_le_abs t)),
      hzero _ (by simpa using le_abs_self R)]
  · simp [h.end_zero y hy hR c.1 hc.1, hzero y hR]

end BorderedFloer.Strips.East
