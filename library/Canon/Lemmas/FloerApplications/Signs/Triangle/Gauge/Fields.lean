/-
The fields of an operator on the triangle in a gauge and their limits.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Unique
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.EndFactors
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeInterpolate

/-!
# The fields of an operator in a gauge

The potential in a field read at the middle corner is the potential in the field read there.  A
gauge and the term of order zero of the representative have limits at the three ends.

## Main results

* `FarFloer.Signs.gaugedPotential_segment`: the potential in a segment of fields.
* `FarFloer.Signs.gaugedPotential_comp_cornerPoint`: the potential read at the middle corner.
* `FarFloer.Signs.IsTriangleGauge.exists_fieldLimits`: the limits of the fields.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter HeegaardFloer FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip triangleWeight cornerPoint cornerDerivative
  cornerRep scaleBy IsOverTriangle)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {G B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {p q : ℝ × ℝ}

/-- The structure that a field carries `i` to squares to minus one. -/
theorem gaugedLead_mul_self (hu : IsUnit (G p)) : gaugedLead G p * gaugedLead G p = -1 := by
  have e : FloerAnalysis.Gauge.mulI d * FloerAnalysis.Gauge.mulI d = -1 := by
    ext w : 1
    simp [smul_smul]
  rw [gaugedLead, ← mul_assoc, ← mul_assoc, mul_assoc (G p * FloerAnalysis.Gauge.mulI d),
    Ring.inverse_mul_cancel _ hu, mul_one, mul_assoc (G p), e]
  ext w : 1
  show G p (-(Ring.inverse (G p) w)) = -w
  rw [map_neg]
  exact congrArg Neg.neg (DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu) w)

/-- **The potential in a segment of fields**, when the terms of order zero are interpolated up to
`D`. -/
theorem gaugedPotential_segment {Q₀ Q₁ B₀ B₁ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {u : ℝ}
    {D : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hp : p ∈ strip)
    (h₀ : DifferentiableWithinAt ℝ Q₀ strip p) (h₁ : DifferentiableWithinAt ℝ Q₁ strip p)
    (hu₀ : IsUnit (Q₀ p)) (hu₁ : IsUnit (Q₁ p))
    (hB : B p * ((1 - u) • Q₀ p + u • Q₁ p) =
      (1 - u) • (B₀ p * Q₀ p) + u • (B₁ p * Q₁ p) + D) :
    gaugedPotential (fun q => (1 - u) • Q₀ q + u • Q₁ q) B p =
      Ring.inverse ((1 - u) • Q₀ p + u • Q₁ p) *
        ((1 - u) • (Q₀ p * gaugedPotential Q₀ B₀ p +
            (gaugedLead (fun q => (1 - u) • Q₀ q + u • Q₁ q) p - gaugedLead Q₀ p) *
              fderivWithin ℝ Q₀ strip p (0, 1)) +
          u • (Q₁ p * gaugedPotential Q₁ B₁ p +
            (gaugedLead (fun q => (1 - u) • Q₀ q + u • Q₁ q) p - gaugedLead Q₁ p) *
              fderivWithin ℝ Q₁ strip p (0, 1)) + D) := by
  set Q := fun q => (1 - u) • Q₀ q + u • Q₁ q
  have hd : ∀ v, fderivWithin ℝ Q strip p v =
      (1 - u) • fderivWithin ℝ Q₀ strip p v + u • fderivWithin ℝ Q₁ strip p v := fun v => by
    simp only [Q]
    rw [((h₀.hasFDerivWithinAt.fun_const_smul (1 - u)).fun_add
      (h₁.hasFDerivWithinAt.fun_const_smul u)).fderivWithin (uniqueDiffOn_strip p hp)]
    rfl
  rw [gaugedPotential, gaugedPotential, gaugedPotential, hd, hd,
    Ring.mul_inverse_cancel_left _ _ hu₀, Ring.mul_inverse_cancel_left _ _ hu₁]
  refine congrArg (Ring.inverse (Q p) * ·) ?_
  rw [show B p * Q p = _ from hB]
  simp only [sub_mul, mul_add, mul_smul_field]
  module

/-- **The potential read at the middle corner** is that in the field read there. -/
theorem gaugedPotential_comp_cornerPoint (hq : q ∈ strip) (hτ : q.2 < 0)
    (hd : DifferentiableWithinAt ℝ G strip (cornerPoint q)) (hu : IsUnit (G (cornerPoint q))) :
    gaugedPotential (fun a => G (cornerPoint a)) (cornerField (gaugedLead G) B) q =
      cornerPotential (gaugedPotential G B) q := by
  set p := cornerPoint q
  set c := cornerDerivative q
  set P := fderivWithin ℝ G strip p (1, 0)
  set T := fderivWithin ℝ G strip p (0, 1)
  set A := gaugedLead G p
  have e : ∀ v : ℝ × ℝ, fderivWithin ℝ (fun a => G (cornerPoint a)) strip q v =
      (c.re * v.1 - c.im * v.2) • P + (c.re * v.2 + c.im * v.1) • T := fun v =>
    fderivWithin_comp_cornerPoint hq hτ hd v
  have hsq : ∀ w, A (A w) = -w := fun w => DFunLike.congr_fun (gaugedLead_mul_self hu) w
  have hcomm : ∀ w, Ring.inverse (G p) (A w) =
      FloerAnalysis.Gauge.mulI d (Ring.inverse (G p) w) := fun w =>
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ hu)
      (FloerAnalysis.Gauge.mulI d (Ring.inverse (G p) w))
  ext w : 1
  show Ring.inverse (G p) (fderivWithin ℝ (fun a => G (cornerPoint a)) strip q (1, 0) w +
      A (fderivWithin ℝ (fun a => G (cornerPoint a)) strip q (0, 1) w) +
      scaleBy (conj c) A (B p (G p w))) =
    scaleBy (conj c) (FloerAnalysis.Gauge.mulI d) (Ring.inverse (G p)
      (P w + A (T w) + B p (G p w)))
  rw [e, e]
  have hi : ∀ z : Fin d → ℂ, FloerAnalysis.Gauge.mulI d (FloerAnalysis.Gauge.mulI d z) = -z :=
    fun z => by simp [smul_smul]
  simp only [scaleBy, mul_one, mul_zero, sub_zero, zero_sub, add_zero, zero_add, _root_.add_apply,
    _root_.smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul, map_neg, neg_smul, hcomm,
    hi, Complex.conj_re, Complex.conj_im]
  module

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The potential of a representative with an end has a limit there with all derivatives. -/
theorem exists_endLimit_potential {r : StripRep d X} {z : X} {σ : ℤˣ} {R : ℝ}
    (he : r.HasEnd z σ) (hs : ContDiffOn ℝ ∞ r.potential (endRegion σ R)) :
    ∃ b, EndLimit r.potential b σ := by
  obtain ⟨l, l', hll, hl, -, -, -, hp⟩ := he
  have hu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s) := fun s hs' =>
    ⟨⟨l s, l' s, (hll s hs').1, (hll s hs').2⟩, rfl⟩
  have hl' : ContDiffOn ℝ ∞ (fun s => (l' s).comp (derivWithin l (Icc 0 1) s)) (Icc 0 1) :=
    ((contDiffOn_inverse hl hu).mul
      (hl.derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)).congr fun s hs' => by
      rw [show Ring.inverse (l s) = l' s from
        Ring.inverse_unit (⟨l s, l' s, (hll s hs').1, (hll s hs').2⟩ : ((Fin d → ℂ) →L[ℝ]
          (Fin d → ℂ))ˣ)]
      rfl
  exact ⟨_, endLimit_of_convergesAtEnd hs hl' hp⟩

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X} {x y v : X} {r : StripRep d X}
  {K : FloerAnalysis.EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v} {F : FramedTriple (d := d) Tα Tβ Tγ} {k : ℤ}

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The structure in the frame is the one that a gauge carries `i` to. -/
theorem IsTriangleGauge.gaugedLead_eq (hG : IsTriangleGauge F r x y v k G)
    (hr : IsOverTriangle r K ψ) (hp : p ∈ triangleStrip) :
    gaugedLead G p = frameStructure r p := by
  rw [gaugedLead, ← hG.frameStructure_mul hr hp, mul_assoc,
    Ring.mul_inverse_cancel _ (hG.isUnit hp), mul_one]

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The potential in a gauge in terms of its fields. -/
theorem IsTriangleGauge.gaugedPotential_eq (hG : IsTriangleGauge F r x y v k G)
    (hr : IsOverTriangle r K ψ) (hp : p ∈ triangleStrip) :
    gaugedPotential G r.potential p = gaugePotential r G p := by
  rw [gaugedPotential, hG.gaugedLead_eq hr hp]
  rfl

/-- **The limits of the fields** of the operator at the three ends. -/
theorem IsTriangleGauge.exists_fieldLimits (hG : IsTriangleGauge F r x y v k G)
    (hr : IsOverTriangle r K ψ) (hK : IsComplexFamily K) :
    (∀ σ : ℤˣ, ∃ m b, (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (m s)) ∧ EndLimit G m σ ∧
      EndLimit r.potential b σ) ∧
    ∃ m b, (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (m s)) ∧ EndLimit (G ∘ cornerPoint) m (-1) ∧
      EndLimit (cornerField (gaugedLead G) r.potential) b (-1) := by
  obtain ⟨he, m, hmu, hm⟩ := hG.exists_endLimit hr hK
  have hend : ∀ σ : ℤˣ, ∃ z, r.HasEnd z σ := fun σ => by
    rcases Int.units_eq_one_or σ with rfl | rfl
    exacts [⟨v, hr.2.2.2.2.2.2.1⟩, ⟨x, hr.2.2.2.2.2.1⟩]
  refine ⟨fun σ => ?_, ?_⟩
  · obtain ⟨l, hlu, hl⟩ := he σ
    obtain ⟨z, hz⟩ := hend σ
    obtain ⟨b, hb⟩ := exists_endLimit_potential hz
      (hr.2.2.2.1.mono (endRegion_subset_triangleStrip σ))
    exact ⟨l, b, hlu, hl, hb⟩
  · have hsub : endRegion (-1) 0 ⊆ {q : ℝ × ℝ | q.2 < 0} := fun q hq => by simpa using hq.2
    have hc : ContDiffOn ℝ ∞ (cornerRep r K).potential (endRegion (-1) 0) := by
      have hA : ContDiffOn ℝ ∞ (fun q => frameStructure r (cornerPoint q)) (endRegion (-1) 0) :=
        (contDiffOn_triangleStructure hr).comp (contDiffOn_cornerPoint.mono hsub)
          mapsTo_cornerPoint
      have hk := Complex.conjCLE.contDiff.comp_contDiffOn
        (contDiffOn_cornerDerivative.mono hsub)
      refine ((((Complex.reCLM.contDiff.comp_contDiffOn hk).smul (contDiffOn_const
        (c := ContinuousLinearMap.id ℝ (Fin d → ℂ)))).add
          ((Complex.imCLM.contDiff.comp_contDiffOn hk).smul hA)).clm_comp
            (hr.2.2.2.1.comp (contDiffOn_cornerPoint.mono hsub) mapsTo_cornerPoint)).congr
              fun q hq => ?_
      show (scaleBy _ (ContactIndependence.frameStructure r K (cornerPoint q))).comp _ = _
      rw [hK.frameStructure_eq (mapsTo_cornerPoint hq)]
      rfl
    obtain ⟨b, hb⟩ := exists_endLimit_potential hr.2.2.2.2.2.2.2 hc
    refine ⟨m, b, hmu, hm, hb.congr (T₀ := 1) fun q hq hT => ?_⟩
    have hqm := (cornerPoint_mem hq (show q.2 < 0 by simp at hT; linarith)).1
    show (scaleBy _ (gaugedLead G (cornerPoint q))).comp _ =
      (scaleBy _ (ContactIndependence.frameStructure r K (cornerPoint q))).comp _
    rw [hG.gaugedLead_eq hr hqm, hK.frameStructure_eq hqm]

end FarFloer.Signs
