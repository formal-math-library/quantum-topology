/-
Coefficient fields of the triangle in a gauge.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Fields
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.SignConstant
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.OperatorMap
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.GaugeSign
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.FrameConjugation

/-!
# Operators in gauges as fields

An operator in a gauge is given by two fields on the triangle: the gauge `Q` and the term `B` of
order zero.  These have limits at the three ends and the potential in `Q` has given ends.  Then the
structure to which `Q` carries `i` and `B` are coefficient fields, and `Q` changes sections to
those of the normal form.

## Main definitions

* `FarFloer.Signs.IsGaugedFields`: operators in gauges with given ends.
* `FarFloer.Signs.IsGaugedFields.change`: the change of sections.

## Main results

* `FarFloer.Signs.IsTriangleGauge.isGaugedFields`: those of representatives.
* `FarFloer.Signs.IsGaugedFields.exists_weightedBound`: their weighted bounds.
* `FarFloer.Signs.IsGaugedFields.isTriangleField`: the coefficient fields.
* `FarFloer.Signs.IsGaugedFields.isTriangleFraming`: borders framing the operator frame the normal
  form.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter HeegaardFloer FloerAnalysis.Orientation
open FloerAnalysis.Transverse (endMap)
open FarFloer.ContactIndependence (triangleStrip triangleWeight cornerPoint cornerDerivative scaleBy
  IsOverTriangle
  triangleSections triangleTargets triangleForms)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- The fields `Q`, `B` give an operator in a gauge whose potential has the ends `a`, `b`, `c`. -/
structure IsGaugedFields (a b c : Fin d → ℝ) (Q B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    Prop where
  contDiffOn : ContDiffOn ℝ ∞ Q triangleStrip
  contDiffOn_term : ContDiffOn ℝ ∞ B triangleStrip
  isUnit : ∀ p ∈ triangleStrip, IsUnit (Q p)
  endLimit : ∀ σ : ℤˣ, ∃ m n, (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (m s)) ∧ EndLimit Q m σ ∧
    EndLimit B n σ
  corner : ∃ m n, (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (m s)) ∧ EndLimit (Q ∘ cornerPoint) m (-1) ∧
    EndLimit (cornerField (gaugedLead Q) B) n (-1)
  mem_realVectors : ∀ p ∈ triangleStrip, p.1 = 0 ∨ p.1 = 1 → ∀ w ∈ realVectors d,
    Q p w ∈ realVectors d ∧ Ring.inverse (Q p) w ∈ realVectors d
  isPotential : IsTrianglePotential a b c (gaugedPotential Q B)

namespace IsGaugedFields

variable {a b c : Fin d → ℝ} {Q B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The field and its inverse are bounded. -/
theorem exists_bound (h : IsGaugedFields a b c Q B) :
    ∃ C, 1 ≤ C ∧ ∀ p ∈ triangleStrip, ‖Q p‖ ≤ C ∧ ‖Ring.inverse (Q p)‖ ≤ C := by
  obtain ⟨m₁, -, hu₁, hm₁, -⟩ := h.endLimit (-1)
  obtain ⟨m₂, -, hu₂, hm₂, -⟩ := h.endLimit 1
  obtain ⟨m₃, -, hu₃, hm₃, -⟩ := h.corner
  obtain ⟨C, hC⟩ := exists_bound_triangle h.contDiffOn.continuousOn hm₁ hm₂ hm₃
  obtain ⟨C', hC'⟩ := exists_bound_triangle
    (contDiffOn_inverse h.contDiffOn h.isUnit).continuousOn (hm₁.inverse hu₁) (hm₂.inverse hu₂)
    (hm₃.inverse hu₃)
  exact ⟨max (max C C') 1, le_max_right _ _, fun p hp =>
    ⟨(hC p hp).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (hC' p hp).trans ((le_max_right _ _).trans (le_max_left _ _))⟩⟩

/-- **The weighted bounds.**  After multiplication by the weight the term of order zero and the
derivative of the field in time are bounded. -/
theorem exists_weightedBound (h : IsGaugedFields a b c Q B) :
    ∃ C, ∀ p ∈ triangleStrip, ‖triangleWeight p • B p‖ ≤ C ∧
      ‖triangleWeight p • fderivWithin ℝ Q strip p (0, 1)‖ ≤ C := by
  obtain ⟨mc, bc, hmu, hmc, hbc⟩ := h.corner
  obtain ⟨l, -, hl, -⟩ := exists_endLimit_cornerFactor
  have hcj := hl.comp_contDiff (Φ := fun z : ℂ => conj z) Complex.conjCLE.contDiff
  have hρ : ContDiffOn ℝ ∞ triangleWeight triangleStrip := fun p hp =>
    (contDiffAt_triangleWeight hp.2).contDiffWithinAt
  have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ Q strip) triangleStrip :=
    (h.contDiffOn.fderivWithin uniqueDiffOn_triangleStrip le_rfl).congr fun p hp =>
      (fderivWithin_triangleStrip Q hp).symm
  obtain ⟨mx, bx, -, hmx, hbx⟩ := h.endLimit (-1)
  obtain ⟨mv, bv, -, hmv, hbv⟩ := h.endLimit 1
  have hsm : ∀ {σ : ℤˣ} {f : ℝ × ℝ → ℝ} {g : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {a : ℝ → ℝ}
      {b : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, EndLimit f a σ → EndLimit g b σ →
      EndLimit (fun p => f p • g p) (fun s => a s • b s) σ := fun hf hg =>
    (hf.prodMk hg).comp_contDiff (Φ := fun a : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => a.1 • a.2)
      (contDiff_fst.smul contDiff_snd)
  have hAc : EndLimit (fun q => gaugedLead Q (cornerPoint q))
      (fun s => mc s * FloerAnalysis.Gauge.mulI d * Ring.inverse (mc s)) (-1) :=
    (hmc.mul (EndLimit.const _ _)).mul (hmc.inverse hmu)
  obtain ⟨b₃, hb₃⟩ :
      ∃ b, EndLimit (fun q => triangleWeight (cornerPoint q) • B (cornerPoint q)) b
        (-1) := by
    refine ⟨_, (((hcj.prodMk hAc).comp_contDiff
      (Φ := fun a : ℂ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => scaleBy a.1 a.2)
      (((Complex.reCLM.contDiff.comp contDiff_fst).smul contDiff_const).add
        ((Complex.imCLM.contDiff.comp contDiff_fst).smul contDiff_snd))).mul hbc).congr
      (T₀ := 1) fun q hq hT => ?_⟩
    have hτ : q.2 < 0 := by simp at hT; linarith
    have hp := (cornerPoint_mem hq hτ).1
    set p := cornerPoint q
    set A := gaugedLead Q p
    have hsq : ∀ w, A (A w) = -w := fun w =>
      DFunLike.congr_fun (gaugedLead_mul_self (h.isUnit _ hp)) w
    have hc := cornerDerivative_ne_zero hτ
    ext w : 1
    show triangleWeight p • B p w = scaleBy (conj ((triangleWeight p : ℂ) /
      cornerDerivative q)) A (scaleBy (conj (cornerDerivative q)) A (B p w))
    set z := (triangleWeight p : ℂ) / cornerDerivative q
    set c := cornerDerivative q
    have e : conj z * conj c = (triangleWeight p : ℂ) := by
      rw [← map_mul, div_mul_cancel₀ _ hc, Complex.conj_ofReal]
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at e1 e2
    simp only [scaleBy, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
      map_add, map_smul, hsq]
    linear_combination (norm := module) (-e1) • B p w - e2 • A (B p w)
  obtain ⟨C₃, hC₃⟩ := exists_bound_triangle (hρ.continuousOn.smul h.contDiffOn_term.continuousOn)
    (hsm (endLimit_triangleWeight (-1)).1 hbx) (hsm (endLimit_triangleWeight 1).1 hbv) hb₃
  -- the derivative
  obtain ⟨b₄, hb₄⟩ : ∃ b, EndLimit (fun q => triangleWeight (cornerPoint q) •
      fderivWithin ℝ Q strip (cornerPoint q) (0, 1)) b (-1) := by
    refine ⟨_, ((hsm (hl.comp_contDiff Complex.reCLM.contDiff) (hmc.fderivWithin_apply (0, 1))).sub
      (hsm (hl.comp_contDiff Complex.imCLM.contDiff) (hmc.fderivWithin_apply (1, 0)))).congr
      (T₀ := 1) fun q hq hT => ?_⟩
    have hτ : q.2 < 0 := by simp at hT; linarith
    have hp := (cornerPoint_mem hq hτ).1
    have hdq : DifferentiableWithinAt ℝ Q strip (cornerPoint q) :=
      (differentiableWithinAt_inter (isOpen_compl_singleton.mem_nhds hp.2)).1
        ((h.contDiffOn _ hp).differentiableWithinAt (by simp))
    show _ = Complex.reCLM _ • fderivWithin ℝ (Q ∘ cornerPoint) strip q (0, 1) -
      Complex.imCLM _ • fderivWithin ℝ (Q ∘ cornerPoint) strip q (1, 0)
    rw [fderivWithin_comp_cornerPoint hq hτ hdq, fderivWithin_comp_cornerPoint hq hτ hdq]
    set c := cornerDerivative q
    set z := (triangleWeight (cornerPoint q) : ℂ) / c
    have e : z * c = (triangleWeight (cornerPoint q) : ℂ) :=
      div_mul_cancel₀ _ (cornerDerivative_ne_zero hτ)
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at e1 e2
    simp only [Complex.reCLM_apply, Complex.imCLM_apply, mul_one, mul_zero, sub_zero, zero_sub,
      add_zero, zero_add]
    linear_combination (norm := module) (-e1) • fderivWithin ℝ Q strip (cornerPoint q) (0, 1) +
      e2 • fderivWithin ℝ Q strip (cornerPoint q) (1, 0)
  obtain ⟨C₄, hC₄⟩ := exists_bound_triangle
    (f := fun p => triangleWeight p • fderivWithin ℝ Q strip p (0, 1))
    (hρ.continuousOn.smul (hd.clm_apply contDiffOn_const).continuousOn)
    (hsm (endLimit_triangleWeight (-1)).1 (hmx.fderivWithin_apply (0, 1)))
    (hsm (endLimit_triangleWeight 1).1 (hmv.fderivWithin_apply (0, 1))) hb₄
  exact ⟨max C₃ C₄, fun p hp =>
    ⟨(hC₃ p hp).trans (le_max_left _ _), (hC₄ p hp).trans (le_max_right _ _)⟩⟩

/-- **The coefficient fields.** -/
theorem isTriangleField (h : IsGaugedFields a b c Q B) : IsTriangleField (gaugedLead Q) B := by
  refine ⟨(h.contDiffOn.clm_comp contDiffOn_const).clm_comp
    (contDiffOn_inverse h.contDiffOn h.isUnit),
    h.contDiffOn_term, fun p hp w => DFunLike.congr_fun (gaugedLead_mul_self (h.isUnit p hp)) w,
    ?_, fun σ => ?_, ?_⟩
  · obtain ⟨C, hC1, hC⟩ := h.exists_bound
    refine ⟨C * C, fun p hp he w => ?_⟩
    obtain ⟨hn, hi⟩ := hC p hp
    have hC0 : 0 ≤ C := zero_le_one.trans hC1
    set z := Ring.inverse (Q p) w with hz
    have hw : Q p z = w := DFunLike.congr_fun (Ring.mul_inverse_cancel _ (h.isUnit p hp)) w
    have hI : FloerAnalysis.Gauge.mulI d z = Ring.inverse (Q p) (gaugedLead Q p w) :=
      (DFunLike.congr_fun (Ring.inverse_mul_cancel _ (h.isUnit p hp))
        (FloerAnalysis.Gauge.mulI d z)).symm
    have him : ∀ u, ‖FloerAnalysis.TorusChart.coordIm d (Ring.inverse (Q p) u)‖ ≤
        C * ‖FloerAnalysis.TorusChart.coordIm d u‖ := fun u =>
      (norm_coordIm_le_of_real (fun z' hz' => (h.mem_realVectors p hp he z' hz').2) u).trans
        (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
    calc ‖w‖ = ‖Q p z‖ := by rw [hw]
      _ ≤ C * ‖z‖ := ((Q p).le_opNorm z).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
      _ ≤ C * (C * ‖FloerAnalysis.TorusChart.coordIm d w‖ +
          C * ‖FloerAnalysis.TorusChart.coordIm d (gaugedLead Q p w)‖) := by
        refine mul_le_mul_of_nonneg_left ((norm_le_coordIm_mulI z).trans ?_) hC0
        rw [hI]
        exact add_le_add (him w) (him _)
      _ = _ := by ring
  · obtain ⟨m, n, hu, hm, hn⟩ := h.endLimit σ
    have hA : EndLimit (gaugedLead Q) _ σ :=
      (hm.mul (EndLimit.const (FloerAnalysis.Gauge.mulI d) σ)).mul (hm.inverse hu)
    obtain ⟨T₁, -, -, -, -, -, -, hb₁, -⟩ := hA.exists_bounds_ge 0
    obtain ⟨T₂, -, -, -, -, -, -, hb₂, -⟩ := hn.exists_bounds_ge 0
    exact ⟨max T₁ T₂, FloerAnalysis.Transverse.hasBoundedDerivs_mono (le_max_left _ _) hb₁,
      FloerAnalysis.Transverse.hasBoundedDerivs_mono (le_max_right _ _) hb₂⟩
  · obtain ⟨m, n, hu, hm, hn⟩ := h.corner
    have hA : EndLimit (gaugedLead Q ∘ cornerPoint) _ (-1) :=
      (hm.mul (EndLimit.const (FloerAnalysis.Gauge.mulI d) (-1))).mul (hm.inverse hu)
    obtain ⟨T₁, -, -, -, -, -, -, hb₁, -⟩ := hA.exists_bounds_ge 0
    obtain ⟨T₂, -, -, -, -, -, -, hb₂, -⟩ := hn.exists_bounds_ge 0
    exact ⟨max T₁ T₂, FloerAnalysis.Transverse.hasBoundedDerivs_mono (le_max_left _ _) hb₁,
      FloerAnalysis.Transverse.hasBoundedDerivs_mono (le_max_right _ _) hb₂⟩

/-- The change of sections by the field. -/
def change (h : IsGaugedFields a b c Q B) :
    SectionChange (triangleSectionSubmodule d) (triangleTargetSubmodule d) (triangleForms d)
      (triangleSectionSubmodule d) (triangleTargetSubmodule d) (triangleForms d) :=
  triangleFieldChange h.contDiffOn h.isUnit
    (fun σ => let ⟨m, _, hu, hm, _⟩ := h.endLimit σ; ⟨m, hu, hm⟩)
    (let ⟨m, _, hu, hm, _⟩ := h.corner; ⟨m, hu, hm⟩) h.mem_realVectors

/-- **The normal form of the operator.** -/
theorem triangleModelOperator_eq (h : IsGaugedFields a b c Q B) {ξ : ℝ × ℝ → Fin d → ℂ}
    (hξ : ContDiffOn ℝ ∞ ξ triangleStrip) :
    triangleModelOperator (gaugedPotential Q B) ξ =
      h.change.out (triangleFieldOperator (gaugedLead Q) B (h.change.back ξ)) := by
  funext p
  show _ = Ring.inverse (Q p) (triangleFieldOperator (gaugedLead Q) B (fieldMul Q ξ) p)
  by_cases hp : p ∈ triangleStrip
  · have hu : UniqueDiffWithinAt ℝ strip p :=
      ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) p hp.1
    have hd := fderivWithin_clm_apply hu
      ((differentiableWithinAt_inter (isOpen_compl_singleton.mem_nhds hp.2)).1
        ((h.contDiffOn p hp).differentiableWithinAt (by simp)))
      (differentiableWithinAt_strip hξ hp)
    have hinv : ∀ w, Ring.inverse (Q p) (Q p w) = w := fun w =>
      DFunLike.congr_fun (Ring.inverse_mul_cancel _ (h.isUnit p hp)) w
    have hcomm : ∀ w, Ring.inverse (Q p) (gaugedLead Q p w) =
        FloerAnalysis.Gauge.mulI d (Ring.inverse (Q p) w) := fun w =>
      hinv (FloerAnalysis.Gauge.mulI d (Ring.inverse (Q p) w))
    simp only [triangleModelOperator, triangleFieldOperator, if_pos hp,
      show fieldMul Q ξ = fun q => Q q (ξ q) from rfl, hd, _root_.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, map_add, map_smul, hinv,
      hcomm]
    congr 1
    show _ + _ + Ring.inverse (Q p) (fderivWithin ℝ Q strip p (1, 0) (ξ p) +
      gaugedLead Q p (fderivWithin ℝ Q strip p (0, 1) (ξ p)) + B p (Q p (ξ p))) = _
    rw [map_add, map_add, hcomm]
    abel
  · simp [triangleModelOperator, triangleFieldOperator, hp]

/-- **A border framing the operator** frames, changed, the normal form. -/
theorem isTriangleFraming (h : IsGaugedFields a b c Q B) {f : StripBorder d}
    (hf : f.IsFraming (triangleFieldOperator (gaugedLead Q) B) (triangleSections d)
      (triangleTargets d) (triangleForms d)) :
    IsTriangleFraming (changeBorder Q (fun p => Ring.inverse (Q p)) f) (gaugedPotential Q B) :=
  h.change.isFraming ⟨isLinearMap_triangleFieldOperator _ _,
    fun u hu => triangleFieldOperator_mem_targets h.isTriangleField ⟨u, hu⟩,
    fun _ hu => h.triangleModelOperator_eq hu.1.2.1⟩ hf

end IsGaugedFields

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x y v : X} {r : StripRep d X} {K : FloerAnalysis.EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v} {F : FramedTriple (d := d) Tα Tβ Tγ} {k : ℤ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- A gauge and the potential of the representative are such fields. -/
theorem IsTriangleGauge.isGaugedFields (hG : IsTriangleGauge F r x y v k G)
    (hr : IsOverTriangle r K ψ) (hK : IsComplexFamily K) :
    IsGaugedFields (F.ab.angle x) (F.bc.angle y) (shiftEnd k (F.ac.angle v)) G r.potential where
  contDiffOn := hG.contDiffOn
  contDiffOn_term := hr.2.2.2.1
  isUnit _ hp := hG.isUnit hp
  endLimit := (hG.exists_fieldLimits hr hK).1
  corner := (hG.exists_fieldLimits hr hK).2
  mem_realVectors _ hp he _ hw := hG.mem_realVectors hr hp he hw
  isPotential :=
    (hG.isTrianglePotential hr hK).congr fun _ hp => hG.gaugedPotential_eq hr hp

end FarFloer.Signs
