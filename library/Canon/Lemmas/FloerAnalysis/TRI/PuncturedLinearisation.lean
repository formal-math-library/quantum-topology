/-
The linearised equation on the punctured strip as a first order operator.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedEquation
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedOperator
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedQuasilinear
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedTest

/-!
# The linearised equation on the punctured strip

At a parameter `c` and a section `ξ` with stored `∂ξ/∂t` equal to `ζ` the derivative of the
equation in the section sends the stored jet `(v, α, β)` to `α + J β + S v`, with
`J x = a (x, c, ξ x)` and `S x = (D_v a (x, c, ξ x) ·) ζ + σ D_v b (x, c, ξ x)`.  Both are
continuous and bounded on the open strip when `ζ` is.

## Main definitions

* `FloerAnalysis.Punctured.linLead`, `FloerAnalysis.Punctured.linZero`: the two coefficients.

## Main results

* `FloerAnalysis.Punctured.linearisation_props`: continuity and bounds.
* `FloerAnalysis.Punctured.fderiv_puncturedMap_slice_ae`: the derivative in the section.
-/

open MeasureTheory Set Metric Filter HeegaardFloer
open scoped ENNReal ContDiff Topology

noncomputable section

namespace FloerAnalysis.Punctured

variable {d : ℕ} {C : Finset ℝ} {hC : IsSpaced C} {p : ℝ≥0∞} [Fact (1 ≤ p)] {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The leading coefficient of the linearised equation at `(c, ξ)`. -/
def linLead (a : TR.LeadCoeff d P) (z : P × PuncturedSections d hC p) (x : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  a x (z.1, rep z.2 x)

/-- The coefficient of order zero of the linearised equation at `(c, ξ)`, for the stored value
`ζ` of `∂ξ/∂t`. -/
def linZero (a : TR.LeadCoeff d P) (b : TR.ZeroCoeff d P) (z : P × PuncturedSections d hC p)
    (ζ : ℝ × ℝ → Fin d → ℂ) (x : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (ContinuousLinearMap.apply ℝ (Fin d → ℂ) (ζ x)).comp
      (fderiv ℝ (fun v => a x (z.1, v)) (rep z.2 x)) +
    scale C x • fderiv ℝ (fun v => b x (z.1, v)) (rep z.2 x)

/-- A bound almost everywhere on a continuous map of the open strip holds everywhere. -/
theorem norm_le_of_ae {G : Type*} [NormedAddCommGroup G] {f : ℝ × ℝ → G} {B : ℝ}
    (hf : ContinuousOn f openStrip) (h : ∀ᵐ x ∂puncturedMeasure C, ‖f x‖ ≤ B) :
    ∀ x ∈ openStrip, ‖f x‖ ≤ B := by
  have h₁ : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict openStrip, ‖f x‖ ≤ B :=
    ae_mono (Measure.restrict_mono (fun x hx => ⟨Ioo_subset_Icc_self hx.1, hx.2⟩ :
      openStrip ⊆ strip) le_rfl) ((restrict_strip_absolutelyContinuous C).ae_le h)
  have h' : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict openStrip, max ‖f x‖ B = B :=
    h₁.mono fun x hx => max_eq_right hx
  have key := Measure.eqOn_open_of_ae_eq h' isOpen_openStrip
    (continuous_max.comp_continuousOn (hf.norm.prodMk continuousOn_const)) continuousOn_const
  exact fun x hx => max_eq_right_iff.1 (key hx)

variable {U : Set P} {ρ R : ℝ} {a : TR.LeadCoeff d P} {b : TR.ZeroCoeff d P}
  {z : P × PuncturedSections d hC p} {ζ : ℝ × ℝ → Fin d → ℂ}

/-- The scale is continuous on the open strip. -/
theorem continuousOn_scale : ContinuousOn (scale C) openStrip := by
  have h : ContinuousOn (unscale C) openStrip :=
    (continuousOn_puncturedDensity.mono fun x hx =>
      interior_strip_subset (interior_strip_eq_openStrip.symm ▸ hx)).sqrt
  exact h.inv₀ fun x _ => (Real.sqrt_pos.2 (zero_lt_one.trans_le (one_le_puncturedDensity C x))).ne'

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The representative of a section in the domain has values in a smaller closed ball. -/
theorem exists_radius (hz : z ∈ puncturedDomain U ρ) (hρ : 0 < ρ) :
    ∃ r, 0 < r ∧ r < ρ ∧ ∀ x, rep z.2 x ∈ closedBall (0 : Fin d → ℂ) r := by
  obtain ⟨-, r, hr, hb⟩ := hz
  exact ⟨max r (ρ / 2), (half_pos hρ).trans_le (le_max_right _ _), max_lt hr (half_lt_self hρ),
    fun x => mem_closedBall_zero_iff.2 ((hb x).trans (le_max_left _ _))⟩

variable [FiniteDimensional ℝ P]

/-- **The coefficients of the linearised equation** are continuous and bounded, and the leading
one squares to `-1`. -/
theorem linearisation_props (h : IsPuncturedCoeff C U ρ R a b) (hz : z ∈ puncturedDomain U ρ)
    (hζc : ContinuousOn ζ openStrip) (hζb : ∃ B, ∀ x ∈ openStrip, ‖ζ x‖ ≤ B) :
    ContinuousOn (linLead a z) (puncturedStrip C) ∧
      (∃ B, ∀ x ∈ openStrip, ‖linLead a z x‖ ≤ B) ∧
      (∀ x ∈ puncturedStrip C, ∀ w, linLead a z x (linLead a z x w) = -w) ∧
      IsPuncturedTerm (linZero a b z ζ) := by
  obtain ⟨r, hr0, hrρ, hr⟩ := exists_radius hz h.radius_pos
  obtain ⟨ha, hb⟩ := contDiffOn_slice h hz.1
  obtain ⟨-, hfa⟩ := contDiffOn_fibreFDeriv (f := fun x v => a x (z.1, v)) ha
  obtain ⟨-, hfb⟩ := contDiffOn_fibreFDeriv (f := fun x v => b x (z.1, v)) hb
  obtain ⟨K, hKr, hKa, -, hKDa, hKDb⟩ := exists_coefficients p h hz.1 hr0 hrρ
  have hin : ∀ x, rep z.2 x ∈ ball (0 : Fin d → ℂ) ρ := fun x =>
    closedBall_subset_ball hrρ (hr x)
  have hι : ContinuousOn (fun x => (x, rep z.2 x)) (puncturedStrip C) :=
    continuousOn_id.prodMk (continuousOn_rep z.2)
  have hιm : MapsTo (fun x => (x, rep z.2 x)) (puncturedStrip C)
      (puncturedStrip C ×ˢ ball 0 ρ) := fun x hx => ⟨hx, hin x⟩
  have hsub : openStrip ⊆ puncturedStrip C := fun x hx =>
    interior_strip_subset (interior_strip_eq_openStrip.symm ▸ hx)
  have hJ : ContinuousOn (linLead a z) (puncturedStrip C) := ha.continuousOn.comp hι hιm
  have hA : ContinuousOn (fun x => fderiv ℝ (fun v => a x (z.1, v)) (rep z.2 x)) openStrip :=
    (hfa.continuousOn.comp hι hιm).mono hsub
  have hB : ContinuousOn (fun x => scale C x • fderiv ℝ (fun v => b x (z.1, v)) (rep z.2 x))
      openStrip :=
    continuousOn_scale.smul ((hfb.continuousOn.comp hι hιm).mono hsub)
  have hS : ContinuousOn (linZero a b z ζ) openStrip :=
    (((ContinuousLinearMap.apply ℝ (Fin d → ℂ)).continuous.comp_continuousOn hζc).clm_comp hA).add
      hB
  obtain ⟨Bζ, hBζ⟩ := hζb
  have hbd := K.ae_bound
  simp only [hKr, hKa, hKDa, hKDb] at hbd
  refine ⟨hJ, ⟨K.bound, norm_le_of_ae (hJ.mono hsub) (hbd.mono fun x hx => (hx _ (hr x)).1)⟩,
    fun x hx w => h.sq_lead x hx (z.1, rep z.2 x) ⟨hz.1, hin x⟩ w,
    interior_strip_eq_openStrip.symm ▸ hS, ⟨max Bζ 0 * K.bound + K.bound, fun x hx => ?_⟩⟩
  rw [interior_strip_eq_openStrip] at hx
  refine (norm_add_le _ _).trans (add_le_add ?_
    (norm_le_of_ae hB (hbd.mono fun y hy => (hy _ (hr y)).2.2) x hx))
  have hA' := norm_le_of_ae (f := fun y => fderiv ℝ (fun v => a y (z.1, v)) (rep z.2 y)) hA
    (hbd.mono fun y hy => (hy _ (hr y)).2.1) x hx
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity [K.bound_nonneg]) fun v => ?_
  refine ((fderiv ℝ (fun v => a x (z.1, v)) (rep z.2 x) v).le_opNorm (ζ x)).trans ?_
  calc ‖fderiv ℝ (fun v => a x (z.1, v)) (rep z.2 x) v‖ * ‖ζ x‖
      ≤ K.bound * ‖v‖ * max Bζ 0 :=
        mul_le_mul (ContinuousLinearMap.le_of_opNorm_le _ hA' v)
          ((hBζ x hx).trans (le_max_left _ _)) (norm_nonneg _)
          (mul_nonneg K.bound_nonneg (norm_nonneg _))
    _ = max Bζ 0 * K.bound * ‖v‖ := by ring

/-- **The derivative in the section** is the first order operator of the two coefficients. -/
theorem fderiv_puncturedMap_slice_ae (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsPuncturedCoeff C U ρ R a b) (hz : z ∈ puncturedDomain U ρ)
    (hζ : (fun x => ((z.2 : Lp (TR.Jet d) p (puncturedMeasure C)) x).2.2)
      =ᵐ[puncturedMeasure C] ζ)
    (η : PuncturedSections d hC p) :
    (fderiv ℝ (puncturedMap a b) z).comp
        (ContinuousLinearMap.inr ℝ P (PuncturedSections d hC p)) η
      =ᵐ[puncturedMeasure C] fun x =>
        ((η : Lp (TR.Jet d) p (puncturedMeasure C)) x).2.1 +
          linLead a z x ((η : Lp (TR.Jet d) p (puncturedMeasure C)) x).2.2 +
          linZero a b z ζ x ((η : Lp (TR.Jet d) p (puncturedMeasure C)) x).1 := by
  obtain ⟨r, -, hrρ, hr⟩ := exists_radius hz h.radius_pos
  filter_upwards [fderiv_puncturedMap_ae hp hp' h hz (0, η), hζ, rep_ae_eq z.2,
    ae_mem_puncturedStrip C] with x h₁ h₂ h₃ hx
  refine h₁.trans ?_
  set j : TR.Jet d := (z.2 : Lp (TR.Jet d) p (puncturedMeasure C)) x
  have hj : j.1 ∈ ball (0 : Fin d → ℂ) ρ := h₃ ▸ closedBall_subset_ball hrρ (hr x)
  have hmem : ((z.1, j.1) : P × (Fin d → ℂ)) ∈ U ×ˢ ball 0 ρ := ⟨hz.1, hj⟩
  have hO : IsOpen (U ×ˢ ball (0 : Fin d → ℂ) ρ) := h.isOpen.prod isOpen_ball
  have hsl : ContDiffOn ℝ ∞ (fun q : P × (Fin d → ℂ) => (a x q, b x q)) (U ×ˢ ball 0 ρ) :=
    (h.contDiffOn_lead.comp (contDiffOn_const.prodMk contDiffOn_id)
      fun q hq => ⟨hx, hq⟩).prodMk
        (h.contDiffOn_zero.comp (contDiffOn_const.prodMk contDiffOn_id) fun q hq => ⟨hx, hq⟩)
  have hd : DifferentiableAt ℝ (fun q : P × (Fin d → ℂ) => (a x q, b x q)) (z.1, j.1) :=
    (hsl.contDiffAt (hO.mem_nhds hmem)).differentiableAt (by simp)
  have hπ : DifferentiableAt ℝ (fun w : P × TR.Jet d => (w.1, w.2.1)) (z.1, j) :=
    differentiableAt_fst.prodMk (differentiableAt_snd.fst)
  have hfull : DifferentiableAt ℝ (TR.jetExpr a (scaledZero C b) x) (z.1, j) :=
    ((differentiableAt_snd.snd.fst).add
      ((hd.fst.comp (z.1, j) hπ).clm_apply differentiableAt_snd.snd.snd)).add
        ((hd.snd.comp (z.1, j) hπ).const_smul (scale C x))
  have hA : HasFDerivAt (fun v => a x (z.1, v)) (fderiv ℝ (fun v => a x (z.1, v)) j.1) j.1 :=
    (hd.fst.comp j.1 ((differentiableAt_const z.1).prodMk differentiableAt_id)).hasFDerivAt
  have hB : HasFDerivAt (fun v => b x (z.1, v)) (fderiv ℝ (fun v => b x (z.1, v)) j.1) j.1 :=
    (hd.snd.comp j.1 ((differentiableAt_const z.1).prodMk differentiableAt_id)).hasFDerivAt
  set π₁ := ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))
  set π₂ := (ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
    (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))
  set π₃ := (ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
    (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))
  have hslice : HasFDerivAt (fun w : TR.Jet d => TR.jetExpr a (scaledZero C b) x (z.1, w))
      (π₂ + ((a x (z.1, j.1)).comp π₃ +
        ((fderiv ℝ (fun v => a x (z.1, v)) j.1).comp π₁).flip j.2.2) +
        scale C x • (fderiv ℝ (fun v => b x (z.1, v)) j.1).comp π₁) j :=
    (π₂.hasFDerivAt.add ((hA.comp j π₁.hasFDerivAt).clm_apply π₃.hasFDerivAt)).add
      ((hB.comp j π₁.hasFDerivAt).const_smul (scale C x))
  have key := (hfull.hasFDerivAt.comp j (hasFDerivAt_prodMk_right z.1 j)).unique hslice
  refine (DFunLike.congr_fun key ((η : Lp (TR.Jet d) p (puncturedMeasure C)) x)).trans ?_
  simp only [linLead, linZero, ← h₂, ← h₃, π₁, π₂, π₃, j, _root_.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.apply_apply,
    _root_.smul_apply]
  abel

end FloerAnalysis.Punctured
