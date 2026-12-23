/-
Bundle maps that intertwine two normal forms, as equations between fields of linear maps.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.ModelSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SectionMaps
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.FieldOperator
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Intertwining maps of normal forms

A complex linear field `M` carries the normal form with potential `S` to that with potential `S'`
exactly when `∂̄M + S' M = M S` pointwise, `∂̄ = ∂_s + i ∂_t`.  So these equations compose, and
they determine `S'` where `M` is invertible.

## Main definitions

* `FloerAnalysis.Orientation.dbarField`: `∂̄` of a field of linear maps.
* `FloerAnalysis.Orientation.Intertwines`: the pointwise equation.
* `FloerAnalysis.Orientation.changePotential`: the potential after a change by an invertible map.

## Main results

* `FloerAnalysis.Orientation.intertwines_of_operator_comp`: the equation from the operators.
* `FloerAnalysis.Orientation.Intertwines.operator_comp`: the operators from the equation.
-/

open Set Filter Topology HeegaardFloer
open scoped ContDiff

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- `∂M/∂s + i ∂M/∂t` within the strip. -/
def dbarField (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (q : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  fderivWithin ℝ M strip q (1, 0) + Gauge.mulI d * fderivWithin ℝ M strip q (0, 1)

/-- The field `M` is complex linear on the strip and satisfies `∂̄M + S' M = M S` there. -/
structure Intertwines (S S' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ M strip
  commute : ∀ q ∈ strip, Commute (M q) (Gauge.mulI d)
  eq : ∀ q ∈ strip, dbarField M q + S' q * M q = M q * S q

/-- The potential that a change by `M` makes out of `S`. -/
def changePotential (M S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (q : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (M q * S q - dbarField M q) * Ring.inverse (M q)

/-- Complex linearity as a commutation with `i`. -/
theorem commute_mulI_iff {A : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))} :
    Commute A (Gauge.mulI d) ↔ ∀ w, A (Complex.I • w) = Complex.I • A w := by
  refine ⟨fun h w => ?_, fun h => ContinuousLinearMap.ext fun w => h w⟩
  have := DFunLike.congr_fun h.eq w
  simpa using this

/-- The derivatives of a complex linear field are complex linear. -/
theorem commute_fderivWithin {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hM : DifferentiableOn ℝ M strip)
    (hc : ∀ q ∈ strip, Commute (M q) (Gauge.mulI d)) {q : ℝ × ℝ} (hq : q ∈ strip) (v : ℝ × ℝ) :
    Commute (fderivWithin ℝ M strip q v) (Gauge.mulI d) := by
  have hu := uniqueDiffOn_strip q hq
  have hd := (hM q hq).hasFDerivWithinAt
  have hR : HasFDerivWithinAt (fun x => M x * Gauge.mulI d) _ strip q :=
    (((ContinuousLinearMap.compL ℝ (Fin d → ℂ) (Fin d → ℂ) (Fin d → ℂ)).flip
      (Gauge.mulI d)).hasFDerivAt).comp_hasFDerivWithinAt q hd
  have hL : HasFDerivWithinAt (fun x => Gauge.mulI d * M x) _ strip q :=
    ((ContinuousLinearMap.compL ℝ (Fin d → ℂ) (Fin d → ℂ) (Fin d → ℂ)
      (Gauge.mulI d)).hasFDerivAt).comp_hasFDerivWithinAt q hd
  have h := hu.eq (hR.congr (fun x hx => (hc x hx).eq.symm) (hc q hq).eq.symm) hL
  have h' := DFunLike.congr_fun h v
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply] at h'
  exact h'

/-- The product rule. -/
theorem dbarField_mul {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {q : ℝ × ℝ} (hq : q ∈ strip)
    (hA : ContDiffOn ℝ ∞ A strip) (hB : ContDiffOn ℝ ∞ B strip)
        (hc : Commute (A q) (Gauge.mulI d)) :
    dbarField (fun x => A x * B x) q = dbarField A q * B q + A q * dbarField B q := by
  have hu := uniqueDiffOn_strip q hq
  simp only [dbarField, fderivWithin_fun_mul' hu ((hA q hq).differentiableWithinAt (by simp))
    ((hB q hq).differentiableWithinAt (by simp)), add_apply, smul_apply, op_smul_eq_mul,
    smul_eq_mul, mul_add, add_mul, ← mul_assoc, hc.eq]
  abel

namespace Intertwines

variable {S S' S'' M N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- Intertwining maps compose. -/
theorem comp (hM : Intertwines S S' M) (hN : Intertwines S' S'' N) :
    Intertwines S S'' fun q => N q * M q where
  contDiffOn := hN.contDiffOn.clm_comp hM.contDiffOn
  commute q hq := (hN.commute q hq).mul_left (hM.commute q hq)
  eq q hq := by
    rw [dbarField_mul hq hN.contDiffOn hM.contDiffOn (hN.commute q hq), mul_assoc (N q) (M q),
      ← hM.eq q hq, mul_add, ← mul_assoc (N q) (S' q), ← hN.eq q hq, add_mul, mul_assoc (S'' q)]
    abel

/-- The new potential where the map is invertible. -/
theorem eq_changePotential (hM : Intertwines S S' M) {q : ℝ × ℝ} (hq : q ∈ strip)
    (hu : IsUnit (M q)) : S' q = changePotential M S q := by
  rw [changePotential, ← hM.eq q hq, add_sub_cancel_left, mul_assoc,
    Ring.mul_inverse_cancel _ hu, mul_one]

/-- The operators correspond on sections that are differentiable on the strip. -/
theorem operator_comp (hM : Intertwines S S' M) {ξ : ℝ × ℝ → Fin d → ℂ}
    (hξ : DifferentiableOn ℝ ξ strip) :
    modelOperator S' (fieldMul M ξ) = fieldMul M (modelOperator S ξ) := by
  funext q
  by_cases hq : q ∈ strip
  · have hMd := (hM.contDiffOn q hq).differentiableWithinAt (by simp)
    have e := DFunLike.congr_fun (hM.eq q hq) (ξ q)
    have hd : ∀ v : ℝ × ℝ, fderivWithin ℝ (fieldMul M ξ) strip q v =
        M q (fderivWithin ℝ ξ strip q v) + fderivWithin ℝ M strip q v (ξ q) := fun v => by
      rw [show (fieldMul M ξ : ℝ × ℝ → Fin d → ℂ) = fun x => M x (ξ x) from rfl,
        fderivWithin_clm_apply (uniqueDiffOn_strip q hq) hMd (hξ q hq)]
      rfl
    have hI := commute_mulI_iff.1 (hM.commute q hq)
    simp only [dbarField, add_apply] at e
    repeat rw [show ∀ (A B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (x : Fin d → ℂ), (A * B) x = A (B x)
        from fun _ _ _ => rfl] at e
    simp only [modelOperator, fieldMul_apply, fieldOperator_apply _ _ _ hq, hd, map_add,
      Gauge.mulI_apply, hI] at e ⊢
    rw [← e]
    abel
  · simp [modelOperator, fieldMul_apply, fieldOperator_of_notMem _ _ _ hq]

end Intertwines

/-- A change by an invertible field intertwines. -/
theorem intertwines_changePotential {S M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hM : ContDiffOn ℝ ∞ M strip)
    (hc : ∀ q ∈ strip, Commute (M q) (Gauge.mulI d)) (hu : ∀ q ∈ strip, IsUnit (M q)) :
    Intertwines S (changePotential M S) M where
  contDiffOn := hM
  commute := hc
  eq q hq := by
    rw [changePotential, mul_assoc, Ring.inverse_mul_cancel _ (hu q hq), mul_one]
    abel

/-- Near an interior point a decaying section has any given constant value, and it vanishes
outside any given neighbourhood. -/
theorem exists_bumpSection {q : ℝ × ℝ} (hq : q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 q) (w : Fin d → ℂ) :
    ∃ ξ ∈ stripSections d, (∀ᶠ x in 𝓝 q, ξ x = w) ∧ ∀ x ∉ U, ξ x = 0 := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem hU ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq))
  let χ : ContDiffBump q := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  set g : ℝ × ℝ → Fin d → ℂ := fun x => χ x • w
  have hsupp : ∀ x ∉ U ∩ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), g x = 0 := fun x hx => by
    simp [g, χ.zero_of_le_dist (not_lt.1 fun h => hx (hsub h))]
  have hval : ∀ x ∉ U ∩ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), indicator strip g x = 0 := fun x hx => by
    by_cases hxs : x ∈ strip
    · rw [indicator_of_mem hxs]; exact hsupp x hx
    · exact indicator_of_notMem hxs g
  refine ⟨indicator strip g, ⟨indicator_mem_stripTargets χ.hasCompactSupport.smul_right
    (χ.contDiff.smul contDiff_const), fun t => ⟨?_, ?_⟩⟩, ?_, fun x hx => hval x fun h => hx h.1⟩
  · rw [hval (0, t) fun h => lt_irrefl (0 : ℝ) h.2.1.1]
    exact fun _ => rfl
  · rw [hval (1, t) fun h => lt_irrefl (1 : ℝ) h.2.1.2]
    exact fun _ => rfl
  · filter_upwards [χ.eventuallyEq_one, (isOpen_Ioo.prod isOpen_univ).mem_nhds hq] with x hx hx'
    rw [indicator_of_mem (show x ∈ strip from ⟨Ioo_subset_Icc_self hx'.1, hx'.2⟩)]
    simp only [g, hx, Pi.one_apply, one_smul]

/-- When the operators correspond on decaying sections the pointwise equation holds. -/
theorem intertwines_of_operator_comp {S S' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hS : ContinuousOn S strip)
    (hS' : ContinuousOn S' strip) (hM : ContDiffOn ℝ ∞ M strip)
    (hc : ∀ q ∈ strip, Commute (M q) (Gauge.mulI d))
    (h : ∀ ξ ∈ stripSections d, modelOperator S' (fieldMul M ξ) = fieldMul M (modelOperator S ξ)) :
    Intertwines S S' M := by
  refine ⟨hM, hc, ?_⟩
  have hder : ∀ v : ℝ × ℝ, ContinuousOn (fun q => fderivWithin ℝ M strip q v) strip := fun v =>
    (hM.continuousOn_fderivWithin uniqueDiffOn_strip (by simp)).clm_apply continuousOn_const
  refine Set.EqOn.of_subset_closure (s := Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ?_
    (((hder _).add (continuousOn_const.clm_comp (hder _))).add (hS'.clm_comp hM.continuousOn))
    (hM.continuousOn.clm_comp hS) (fun q hq => ⟨Ioo_subset_Icc_self hq.1, hq.2⟩)
    (by rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]; rfl)
  intro q hq
  have hqstrip : q ∈ strip := ⟨Ioo_subset_Icc_self hq.1, hq.2⟩
  refine ContinuousLinearMap.ext fun w => ?_
  obtain ⟨ξ, hξ, hev, -⟩ := exists_bumpSection hq Filter.univ_mem w
  have hev' : ξ =ᶠ[𝓝[strip] q] fun _ => w := hev.filter_mono nhdsWithin_le_nhds
  have h1 : ∀ v, fderivWithin ℝ ξ strip q v = 0 := fun v => by
    rw [hev'.fderivWithin_eq hev.self_of_nhds, fderivWithin_fun_const]
    rfl
  have h2 : ∀ v, fderivWithin ℝ (fieldMul M ξ) strip q v = fderivWithin ℝ M strip q v w :=
      fun v => by
    have he : (fieldMul M ξ : ℝ × ℝ → Fin d → ℂ) =ᶠ[𝓝[strip] q] fun x => M x w :=
      (hev.mono fun x hx => by simp [fieldMul_apply, hx]).filter_mono nhdsWithin_le_nhds
    rw [he.fderivWithin_eq (by simp [fieldMul_apply, hev.self_of_nhds]),
      fderivWithin_clm_apply (uniqueDiffOn_strip q hqstrip)
        ((hM q hqstrip).differentiableWithinAt (by simp)) (differentiableWithinAt_const w)]
    simp
  have h3 := congrFun (h ξ hξ) q
  simp only [modelOperator, fieldMul_apply, fieldOperator_apply _ _ _ hqstrip, h1, h2,
    hev.self_of_nhds, map_zero, add_zero, zero_add] at h3
  simpa [dbarField] using h3

end FloerAnalysis.Orientation
