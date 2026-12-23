/-
Coefficients of one fibre coordinate extended from a part of the strip to all of it.
-/
import Canon.Lemmas.FloerAnalysis.TR.StripEquation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.Equiv

/-!
# Extending coefficients to the strip

The equation of a curve in a chart of its source is known on a part of the strip only.  A cut-off
`χ` extends it: the complex structures of the plane that turn `1` upwards form, after the
normalisation of the determinant, a convex set, so at the reference parameter the leading
coefficient is deformed to `i` through complex structures, and the dependence on the parameter is
cut off linearly.  The term of order zero is completed by `i π/2`, which has no oscillating
solution real on both edges.

## Main definitions

* `BorderedFloer.Strips.mixStructure`: the deformation to `i`.
* `BorderedFloer.Strips.scalarEquiv`: vectors with one component as numbers.
* `BorderedFloer.Strips.extendLead`, `BorderedFloer.Strips.extendZero`: the extended coefficients.

## Main results

* `BorderedFloer.Strips.isSmoothStripCoeff_extend`: they are smooth coefficients on the strip.
* `BorderedFloer.Strips.extendLead_sq`: at the reference parameter they are elliptic.
-/

open scoped ContDiff Topology
open Set Metric Filter HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips

/-- The vectors with one component as numbers. -/
def scalarEquiv : (Fin 1 → ℂ) ≃L[ℝ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℂ

/-- A vector with one component is its component. -/
theorem scalarEquiv_apply (w : Fin 1 → ℂ) : scalarEquiv w = w 0 := rfl

/-- A number as a vector has that component. -/
theorem scalarEquiv_symm_apply (z : ℂ) (j : Fin 1) : scalarEquiv.symm z j = z := rfl

/-- The multiplication by `i` as a real-linear map. -/
abbrev mulI : ℂ →L[ℝ] ℂ := Complex.I • ContinuousLinearMap.id ℝ ℂ

/-- The convex combination of a structure of the plane with `i`, divided by the root of its
determinant. -/
def mixStructure (t : ℝ) (L : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ :=
  (√(-((t • L + (1 - t) • mulI) ((t • L + (1 - t) • mulI) 1)).re))⁻¹ • (t • L + (1 - t) • mulI)

/-- A real-linear map of the plane through its values at `1` and `i`. -/
theorem planeMap_apply (A : ℂ →L[ℝ] ℂ) (v : ℂ) : A v = v.re • A 1 + v.im • A Complex.I := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  simp [Complex.real_smul, Complex.re_add_im]

/-- A structure that turns `1` upwards has trace zero and determinant one, and turns `i`
downwards. -/
theorem structure_entries {L : ℂ →L[ℝ] ℂ} (hL : ∀ v, L (L v) = -v) (hpos : 0 < (L 1).im) :
    (L Complex.I).im = -(L 1).re ∧ (L 1).re ^ 2 + (L Complex.I).re * (L 1).im = -1 ∧
      (L Complex.I).re < 0 := by
  have h := hL 1
  rw [planeMap_apply L (L 1)] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, neg_zero] at hre him
  have h2 : (L 1).im * ((L 1).re + (L Complex.I).im) = 0 := by linear_combination him
  have h3 := (mul_eq_zero.1 h2).resolve_left hpos.ne'
  refine ⟨by linarith, by linear_combination hre, ?_⟩
  nlinarith [sq_nonneg (L 1).re]

/-- The combination has square minus a positive number. -/
theorem mix_facts {L : ℂ →L[ℝ] ℂ} (hL : ∀ v, L (L v) = -v) (hpos : 0 < (L 1).im) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < -((t • L + (1 - t) • mulI) ((t • L + (1 - t) • mulI) 1)).re ∧
      0 < ((t • L + (1 - t) • mulI) 1).im ∧
      ∀ v, (t • L + (1 - t) • mulI) ((t • L + (1 - t) • mulI) v) =
        ((t • L + (1 - t) • mulI) ((t • L + (1 - t) • mulI) 1)).re • v := by
  obtain ⟨h1, h2, h3⟩ := structure_entries hL hpos
  obtain ⟨ht0, ht1⟩ := ht
  set A := t • L + (1 - t) • mulI with hA
  have e1 : A 1 = t • L 1 + (1 - t) • Complex.I := by simp [hA]
  have e2 : A Complex.I = t • L Complex.I + (1 - t) • (-1 : ℂ) := by simp [hA]
  have ea : (A 1).re = t * (L 1).re := by simp [e1]
  have ec : (A 1).im = t * (L 1).im + (1 - t) := by simp [e1]
  have eb : (A Complex.I).re = t * (L Complex.I).re - (1 - t) := by simp [e2]; ring
  have ed : (A Complex.I).im = t * (L Complex.I).im := by simp [e2]
  have hre : (A (A 1)).re = (A 1).re * (A 1).re + (A 1).im * (A Complex.I).re := by
    rw [planeMap_apply A (A 1)]
    simp
  have hc : 0 < (A 1).im := by
    rw [ec]
    rcases eq_or_lt_of_le ht0 with h | h
    · subst h; simp
    · nlinarith [mul_pos h hpos]
  refine ⟨?_, hc, fun v => ?_⟩
  · rw [hre, ea, eb, ec]
    nlinarith [mul_nonneg (mul_nonneg ht0 (sub_nonneg.2 ht1)) hpos.le,
      mul_nonneg (mul_nonneg ht0 (sub_nonneg.2 ht1)) (neg_nonneg.2 h3.le), sq_nonneg t,
      sq_nonneg (1 - t)]
  · rw [hre, planeMap_apply A (A v), planeMap_apply A v]
    have hd : (A Complex.I).im = -(A 1).re := by rw [ed, h1, ea]; ring
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
        hd] <;>
      ring

/-- The combination, normalised, is a structure of the plane that turns `1` upwards. -/
theorem mixStructure_facts {L : ℂ →L[ℝ] ℂ} (hL : ∀ v, L (L v) = -v) (hpos : 0 < (L 1).im) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (∀ v, mixStructure t L (mixStructure t L v) = -v) ∧ 0 < (mixStructure t L 1).im := by
  obtain ⟨hδ, hc, hsq⟩ := mix_facts hL hpos ht
  set A := t • L + (1 - t) • mulI
  set δ := -(A (A 1)).re with hδdef
  have hr : 0 < √δ := Real.sqrt_pos.2 hδ
  refine ⟨fun v => ?_, ?_⟩
  · show (√δ)⁻¹ • A ((√δ)⁻¹ • A v) = -v
    rw [map_smul, hsq, smul_smul, smul_smul,
      show (A (A 1)).re = -(√δ * √δ) by rw [Real.mul_self_sqrt hδ.le]; simp [δ]]
    rw [show (√δ)⁻¹ * (√δ)⁻¹ * -(√δ * √δ) = -1 by field_simp, neg_one_smul]
  · simp only [mixStructure, smul_apply, Complex.smul_im, smul_eq_mul]
    exact mul_pos (inv_pos.2 hr) hc

/-- Nothing is changed at one. -/
theorem mixStructure_one {L : ℂ →L[ℝ] ℂ} (hL : ∀ v, L (L v) = -v) : mixStructure 1 L = L := by
  ext v; simp [mixStructure, hL]

/-- At zero the combination is `i`. -/
theorem mixStructure_zero (L : ℂ →L[ℝ] ℂ) : mixStructure 0 L = mulI := by
  ext v; simp [mixStructure]

/-- The normalised combination is smooth where the determinant is positive. -/
theorem contDiffWithinAt_mixStructure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {x : E} {f : E → ℝ} {g : E → ℂ →L[ℝ] ℂ} (hf : ContDiffWithinAt ℝ ∞ f s x)
    (hg : ContDiffWithinAt ℝ ∞ g s x) (hL : ∀ v, g x (g x v) = -v) (hpos : 0 < (g x 1).im)
    (ht : f x ∈ Icc (0 : ℝ) 1) :
    ContDiffWithinAt ℝ ∞ (fun y => mixStructure (f y) (g y)) s x := by
  have hA : ContDiffWithinAt ℝ ∞ (fun y => f y • g y + (1 - f y) • mulI) s x :=
    (hf.smul hg).add ((contDiffWithinAt_const.sub hf).smul contDiffWithinAt_const)
  have hδ : ContDiffWithinAt ℝ ∞ (fun y => -((f y • g y + (1 - f y) • mulI)
      ((f y • g y + (1 - f y) • mulI) 1)).re) s x :=
    (Complex.reCLM.contDiff.comp_contDiffWithinAt
      (hA.clm_apply (hA.clm_apply contDiffWithinAt_const))).neg
  have hpos' := (mix_facts hL hpos ht).1
  exact ((hδ.sqrt hpos'.ne').inv (Real.sqrt_pos.2 hpos').ne').smul hA

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The leading coefficient extended by the cut-off `χ`, with reference parameter `c₀`. -/
def extendLead (χ : ℝ × ℝ → ℝ) (c₀ : Q) (a : TR.LeadCoeff 1 Q) : TR.LeadCoeff 1 Q := fun x z =>
  scalarEquiv.symm.toContinuousLinearMap.comp ((mixStructure (χ x)
    (scalarEquiv.toContinuousLinearMap.comp
      ((a x (c₀, z.2)).comp scalarEquiv.symm.toContinuousLinearMap))).comp
      scalarEquiv.toContinuousLinearMap) + χ x • (a x z - a x (c₀, z.2))

/-- The term of order zero extended by the cut-off `χ`. -/
def extendZero (χ : ℝ × ℝ → ℝ) (b : TR.ZeroCoeff 1 Q) : TR.ZeroCoeff 1 Q := fun x z =>
  χ x • b x z + ((1 - χ x) * (Real.pi / 2)) • (Complex.I • z.2)

variable {χ : ℝ × ℝ → ℝ} {c₀ : Q} {a : TR.LeadCoeff 1 Q} {b : TR.ZeroCoeff 1 Q}

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
/-- Where the cut-off is zero the extended coefficient is `i`. -/
theorem extendLead_of_zero {x : ℝ × ℝ} (hx : χ x = 0) (z : Q × (Fin 1 → ℂ)) :
    extendLead χ c₀ a x z = scalarEquiv.symm.toContinuousLinearMap.comp (mulI.comp
      scalarEquiv.toContinuousLinearMap) := by
  ext w; simp [extendLead, hx, mixStructure_zero]

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
/-- Where the cut-off is one nothing is changed. -/
theorem extend_of_one {x : ℝ × ℝ} (hx : χ x = 1) {z : Q × (Fin 1 → ℂ)}
    (hsq : ∀ w, a x (c₀, z.2) (a x (c₀, z.2) w) = -w) :
    extendLead χ c₀ a x z = a x z ∧ extendZero χ b x z = b x z := by
  refine ⟨?_, by simp [extendZero, hx]⟩
  have h : ∀ v : ℂ, (scalarEquiv.toContinuousLinearMap.comp ((a x (c₀, z.2)).comp
      scalarEquiv.symm.toContinuousLinearMap))
        ((scalarEquiv.toContinuousLinearMap.comp ((a x (c₀, z.2)).comp
      scalarEquiv.symm.toContinuousLinearMap)) v) = -v := fun v => by simp [hsq]
  rw [extendLead, hx, mixStructure_one h, one_smul]
  ext w
  simp

variable {U : Set Q} {W : Set (ℝ × ℝ)} {ρ R : ℝ}
  (hW : IsOpen W) (hχ : ContDiff ℝ ∞ χ) (hχ01 : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
  (hχW : tsupport χ ∩ strip ⊆ W) (hc₀ : c₀ ∈ U)
  (hsq : ∀ x ∈ strip ∩ W, ∀ v ∈ ball (0 : Fin 1 → ℂ) ρ, ∀ w,
    a x (c₀, v) (a x (c₀, v) w) = -w)
  (hpos : ∀ x ∈ strip ∩ W, ∀ v ∈ ball (0 : Fin 1 → ℂ) ρ, 0 < (a x (c₀, v) (fun _ => 1) 0).im)

include hW hχ hχ01 hχW hc₀ hsq hpos in
/-- **Extension.**  The extended coefficients are smooth on the whole strip and static where the
data are. -/
theorem isSmoothStripCoeff_extend (hU : IsOpen U) (hρ : 0 < ρ)
    (ha : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × Q × (Fin 1 → ℂ) => a q.1 q.2)
      ((strip ∩ W) ×ˢ U ×ˢ ball 0 ρ))
    (hb : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × Q × (Fin 1 → ℂ) => b q.1 q.2)
      ((strip ∩ W) ×ˢ U ×ˢ ball 0 ρ))
    (hpos' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≥ R, χ (s, t) = χ (s, R) ∧ (χ (s, R) ≠ 0 →
      ∀ z ∈ U ×ˢ ball 0 ρ, a (s, t) z = a (s, R) z ∧ b (s, t) z = b (s, R) z))
    (hneg' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R, χ (s, t) = χ (s, -R) ∧ (χ (s, -R) ≠ 0 →
      ∀ z ∈ U ×ˢ ball 0 ρ, a (s, t) z = a (s, -R) z ∧ b (s, t) z = b (s, -R) z))
    (hzero : ∀ x ∈ strip, R ≤ |x.2| → χ x ≠ 0 → ∀ c ∈ U, b x (c, 0) = 0) :
    TR.IsSmoothStripCoeff U ρ R (extendLead χ c₀ a) (extendZero χ b) := by
  set S : Set ((ℝ × ℝ) × Q × (Fin 1 → ℂ)) := strip ×ˢ U ×ˢ ball 0 ρ with hS
  have hglue : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {f g : (ℝ × ℝ) × Q × (Fin 1 → ℂ) → F}, ContDiff ℝ ∞ g →
      (∀ q, χ q.1 = 0 → f q = g q) →
      (∀ q ∈ S, q.1 ∈ W →
        ContDiffWithinAt ℝ ∞ f ((strip ∩ W) ×ˢ U ×ˢ ball 0 ρ) q) → ContDiffOn ℝ ∞ f S := by
    intro F _ _ f g hg h0 hin q hq
    by_cases hqW : q.1 ∈ W
    · refine (hin q hq hqW).mono_of_mem_nhdsWithin ?_
      filter_upwards [inter_mem_nhdsWithin S ((hW.preimage continuous_fst).mem_nhds hqW)] with y hy
      exact ⟨⟨hy.1.1, hy.2⟩, hy.1.2⟩
    · have hev : ∀ᶠ y in 𝓝 q, χ y.1 = 0 :=
        continuous_fst.continuousAt.eventually
          (notMem_tsupport_iff_eventuallyEq.1 fun h => hqW (hχW ⟨h, hq.1⟩))
      exact hg.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq
        ((hev.filter_mono nhdsWithin_le_nhds).mono fun y hy => h0 y hy)
        (h0 q hev.self_of_nhds)
  have hsel : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × Q × (Fin 1 → ℂ) => (q.1, (c₀, q.2.2)) :=
    contDiff_fst.prodMk (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd))
  refine ⟨hU, hρ, ?_, ?_, fun s hs t ht z hz => ?_, fun s hs t ht z hz => ?_,
    fun x hx hxR c hc => ?_⟩
  · refine hglue contDiff_const (fun q hq => extendLead_of_zero hq q.2) fun q hq hqW => ?_
    have hq' : q ∈ (strip ∩ W) ×ˢ U ×ˢ ball (0 : Fin 1 → ℂ) ρ := ⟨⟨hq.1, hqW⟩, hq.2⟩
    have h0 : ContDiffWithinAt ℝ ∞ (fun y : (ℝ × ℝ) × Q × (Fin 1 → ℂ) => a y.1 (c₀, y.2.2))
        ((strip ∩ W) ×ˢ U ×ˢ ball 0 ρ) q := by
      exact (ha.comp hsel.contDiffOn fun y hy => ⟨hy.1, hc₀, hy.2.2⟩) q hq'
    have hχ' : ContDiffWithinAt ℝ ∞ (fun y : (ℝ × ℝ) × Q × (Fin 1 → ℂ) => χ y.1)
        ((strip ∩ W) ×ˢ U ×ˢ ball 0 ρ) q :=
      (hχ.comp contDiff_fst).contDiffAt.contDiffWithinAt
    refine ContDiffWithinAt.add (contDiffWithinAt_const.clm_comp
      (ContDiffWithinAt.clm_comp (contDiffWithinAt_mixStructure hχ'
        (contDiffWithinAt_const.clm_comp (h0.clm_comp contDiffWithinAt_const)) (fun v => ?_) ?_
        (hχ01 _)) contDiffWithinAt_const)) (hχ'.smul ((ha q hq').sub h0))
    · simp [hsq q.1 ⟨hq.1, hqW⟩ q.2.2 hq.2.2]
    · exact hpos q.1 ⟨hq.1, hqW⟩ q.2.2 hq.2.2
  · have hI : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × Q × (Fin 1 → ℂ) => Complex.I • q.2.2 :=
      (contDiff_snd.comp contDiff_snd).const_smul Complex.I
    refine hglue (g := fun q => (Real.pi / 2) • (Complex.I • q.2.2)) (hI.const_smul _)
      (fun q hq => by simp [extendZero, hq]) fun q hq hqW => ?_
    have hχ' : ContDiffWithinAt ℝ ∞ (fun y : (ℝ × ℝ) × Q × (Fin 1 → ℂ) => χ y.1)
        ((strip ∩ W) ×ˢ U ×ˢ ball 0 ρ) q :=
      (hχ.comp contDiff_fst).contDiffAt.contDiffWithinAt
    exact (hχ'.smul (hb q ⟨⟨hq.1, hqW⟩, hq.2⟩)).add
      (((contDiffWithinAt_const.sub hχ').mul contDiffWithinAt_const).smul
        hI.contDiffAt.contDiffWithinAt)
  · obtain ⟨h1, h2⟩ := hpos' s hs t ht
    rcases eq_or_ne (χ (s, R)) 0 with h | h
    · simp [extendZero, extendLead_of_zero h, extendLead_of_zero (h1.trans h), h, h1]
    · simp [extendLead, extendZero, h1, h2 h z hz, (h2 h (c₀, z.2) ⟨hc₀, hz.2⟩).1]
  · obtain ⟨h1, h2⟩ := hneg' s hs t ht
    rcases eq_or_ne (χ (s, -R)) 0 with h | h
    · simp [extendZero, extendLead_of_zero h, extendLead_of_zero (h1.trans h), h, h1]
    · simp [extendLead, extendZero, h1, h2 h z hz, (h2 h (c₀, z.2) ⟨hc₀, hz.2⟩).1]
  · rcases eq_or_ne (χ x) 0 with h | h
    · simp [extendZero, h]
    · simp [extendZero, hzero x hx hxR h c hc]

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
include hχ01 hχW hsq hpos in
/-- At the reference parameter the extended coefficient squares to minus one and turns `1`
upwards. -/
theorem extendLead_sq {x : ℝ × ℝ} (hx : x ∈ strip) {v : Fin 1 → ℂ} (hv : v ∈ ball 0 ρ) :
    (∀ w, extendLead χ c₀ a x (c₀, v) (extendLead χ c₀ a x (c₀, v) w) = -w) ∧
      0 < (extendLead χ c₀ a x (c₀, v) (fun _ => 1) 0).im := by
  by_cases hxW : x ∈ W
  · obtain ⟨h1, h2⟩ := mixStructure_facts (L := scalarEquiv.toContinuousLinearMap.comp
      ((a x (c₀, v)).comp scalarEquiv.symm.toContinuousLinearMap))
      (fun w => by simp [hsq x ⟨hx, hxW⟩ v hv]) (hpos x ⟨hx, hxW⟩ v hv) (hχ01 x)
    refine ⟨fun w => ?_, ?_⟩
    · simp [extendLead, h1]
    · simpa [extendLead, scalarEquiv_apply, scalarEquiv_symm_apply] using h2
  · have h : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hxW (hχW ⟨h, hx⟩)
    refine ⟨fun w => ?_, ?_⟩
    · simp [extendLead_of_zero h, ← mul_assoc]
    · simp [extendLead_of_zero h, scalarEquiv_apply, scalarEquiv_symm_apply]

end BorderedFloer.Strips
