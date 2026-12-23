/-
Two operators in uniformly close gauges are joined by a path of operators in gauges.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeExists
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeHomotopy
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.UniformEnds

/-!
# Interpolating operators in gauges

Between two uniformly close gauges the segment consists of invertible fields, real on the edges.
Each carries `i` to a structure near the first one; the terms of order zero are interpolated and
corrected near the ends, so that the potentials keep their ends.  Only the values of the two
gauges and potentials need be close, not their derivatives.

## Main definitions

* `FloerAnalysis.Orientation.gaugedLead`: the structure that a field carries `i` to.
* `FloerAnalysis.Orientation.gaugedPotential`: the potential of an operator in a field.
* `FloerAnalysis.Orientation.IsGaugedPath`: paths of operators in gauges.

## Main results

* `FloerAnalysis.Orientation.IsGaugedPath.modelOperator_eq`: the operators in the gauges.
* `FloerAnalysis.Orientation.IsGauge.exists_gaugedPath`: the interpolation.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- A limit is bounded by a bound of the function. -/
theorem EndLimit.norm_limit_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {l : ℝ → F} {σ : ℤˣ} (h : EndLimit f l σ) {C : ℝ}
    (hC : ∀ p ∈ HeegaardFloer.strip, ‖f p‖ ≤ C) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ‖l s‖ ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨T, hT⟩ := h.exists_norm_sub_le hε
  have e : ((σ : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * T) = T := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have hp : (s, ((σ : ℤ) : ℝ) * T) ∈ HeegaardFloer.strip := ⟨hs, mem_univ _⟩
  have := norm_le_norm_add_norm_sub' (l s) (f (s, ((σ : ℤ) : ℝ) * T))
  rw [norm_sub_rev] at this
  linarith [hT _ hp e.ge, hC _ hp]

/-- Differences have the difference of the limits. -/
theorem EndLimit.sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f g : ℝ × ℝ → F} {l m : ℝ → F} {σ : ℤˣ} (hf : EndLimit f l σ) (hg : EndLimit g m σ) :
    EndLimit (fun p => f p - g p) (fun s => l s - m s) σ :=
  (hf.prodMk hg).comp_contDiff (contDiff_fst.sub contDiff_snd)

/-- Real combinations. -/
theorem EndLimit.combination {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f g : ℝ × ℝ → F} {l m : ℝ → F} {σ : ℤˣ} (hf : EndLimit f l σ)
    (hg : EndLimit g m σ) (u v : ℝ) :
    EndLimit (fun p => u • f p + v • g p) (fun s => u • l s + v • m s) σ :=
  (hf.comp_contDiff (contDiff_const_smul u)).add (hg.comp_contDiff (contDiff_const_smul v))

/-- A map with inverse bounded by `C` keeps an inverse bounded by `2C` nearby. -/
theorem isUnit_and_norm_inverse_le {R : Type*} [NormedRing R] [CompleteSpace R] {x y : R} {C : ℝ}
    (hy : IsUnit y) (hC : ‖Ring.inverse y‖ ≤ C) (hxy : C * ‖x - y‖ ≤ 1 / 2) :
    IsUnit x ∧ ‖Ring.inverse x‖ ≤ 2 * C := by
  have hn : ‖Ring.inverse y * (y - x)‖ ≤ 1 / 2 := by
    refine (norm_mul_le _ _).trans ?_
    rw [norm_sub_rev]
    exact (mul_le_mul_of_nonneg_right hC (norm_nonneg _)).trans hxy
  have hx : IsUnit x := by
    have e : x = y * (1 - Ring.inverse y * (y - x)) := by
      rw [mul_sub, mul_one, ← mul_assoc, Ring.mul_inverse_cancel _ hy, one_mul, sub_sub_cancel]
    rw [e]
    exact hy.mul (Units.oneSub _ (hn.trans_lt (by norm_num))).isUnit
  refine ⟨hx, ?_⟩
  have e : Ring.inverse x = Ring.inverse y + Ring.inverse y * (y - x) * Ring.inverse x := by
    rw [mul_sub (Ring.inverse y), Ring.inverse_mul_cancel _ hy, sub_mul, one_mul, mul_assoc,
      Ring.mul_inverse_cancel _ hx, mul_one, add_sub_cancel]
  have h : ‖Ring.inverse x‖ ≤ C + 1 / 2 * ‖Ring.inverse x‖ := by
    conv_lhs => rw [e]
    exact (norm_add_le _ _).trans (add_le_add hC
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))))
  linarith

/-- A real linear map of `ℂ^d` that keeps the real vectors and is injective has an inverse that
keeps them. -/
theorem inverse_mem_realVectors {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : IsUnit A)
    (h : ∀ v ∈ realVectors d, A v ∈ realVectors d) {v : Fin d → ℂ} (hv : v ∈ realVectors d) :
    Ring.inverse A v ∈ realVectors d := by
  set f : CR.realSubspace d →ₗ[ℝ] CR.realSubspace d :=
    ((A : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ)).comp (CR.realSubspace d).subtype).codRestrict
      (CR.realSubspace d) (fun w => h w w.2) with hf
  have hinj : Function.Injective f := fun a b hab =>
    Subtype.ext ((ContinuousLinearMap.isUnit_iff_bijective.1 hA).1 (congrArg Subtype.val hab))
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨v, hv⟩
  have hw' : A w = v := congrArg Subtype.val hw
  rw [← hw', ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hA]
  exact w.2

/-- The structure to which the field `Q` carries `i`. -/
def gaugedLead (Q : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  Q p * Gauge.mulI d * Ring.inverse (Q p)

/-- The potential in `Q` of the operator with this structure and the term `B` of order zero. -/
def gaugedPotential (Q B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  Ring.inverse (Q p) * (fderivWithin ℝ Q HeegaardFloer.strip p (1, 0) +
    gaugedLead Q p * fderivWithin ℝ Q HeegaardFloer.strip p (0, 1) + B p * Q p)

/-- A path of operators in gauges with potentials of given ends, continuous uniformly on the
strip. -/
structure IsGaugedPath (a b : Fin d → ℝ) (Q B : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    Prop where
  isUnit : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p ∈ HeegaardFloer.strip, IsUnit (Q σ p)
  hasBoundedDeriv : ∀ σ ∈ Icc (0 : ℝ) 1, HasBoundedDeriv (Q σ) HeegaardFloer.strip ∧
    HasBoundedDeriv (fun p => Ring.inverse (Q σ p)) HeegaardFloer.strip ∧
    HasBoundedDeriv (B σ) HeegaardFloer.strip
  mem_realVectors : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p ∈ HeegaardFloer.strip, p.1 = 0 ∨ p.1 = 1 →
    ∀ v ∈ realVectors d, Q σ p v ∈ realVectors d ∧ Ring.inverse (Q σ p) v ∈ realVectors d
  isPotential : ∀ σ ∈ Icc (0 : ℝ) 1, IsPotential a b (gaugedPotential (Q σ) (B σ))
  continuous_field : IsSupContinuous Q (Icc 0 1)
  continuous_lead : IsSupContinuous (fun σ => gaugedLead (Q σ)) (Icc 0 1)
  continuous_term : IsSupContinuous B (Icc 0 1)
  continuous_potential : IsSupContinuous (fun σ => gaugedPotential (Q σ) (B σ)) (Icc 0 1)

namespace IsGaugedPath

variable {a b : Fin d → ℝ} {Q B : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {σ : ℝ}

/-- The structures have bounded derivatives. -/
theorem hasBoundedDeriv_lead (h : IsGaugedPath a b Q B) (hσ : σ ∈ Icc (0 : ℝ) 1) :
    HasBoundedDeriv (gaugedLead (Q σ)) HeegaardFloer.strip := by
  obtain ⟨hQ, hi, -⟩ := h.hasBoundedDeriv σ hσ
  have hu := TR.uniqueDiffOn_strip
  set M := ContinuousLinearMap.compL ℝ (Fin d → ℂ) (Fin d → ℂ) (Fin d → ℂ)
  exact ((hQ.bilinear M (g := fun _ => Gauge.mulI d)
    ⟨contDiffOn_const, fun n => ⟨‖Gauge.mulI d‖, fun p _ => by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp [iteratedFDerivWithin_const_of_ne hn]⟩⟩ hu).bilinear M hi hu)

/-- The change of sections by a member. -/
def change (h : IsGaugedPath a b Q B) (hσ : σ ∈ Icc (0 : ℝ) 1) :
    SectionChange (sectionSubmodule d) (targetSubmodule d) (stripForms d) (sectionSubmodule d)
      (targetSubmodule d) (stripForms d) :=
  fieldChange (h.hasBoundedDeriv σ hσ).1 (h.hasBoundedDeriv σ hσ).2.1
    (fun _p hp v =>
      ⟨DFunLike.congr_fun (Ring.inverse_mul_cancel _ (h.isUnit σ hσ _ hp)) v,
        DFunLike.congr_fun (Ring.mul_inverse_cancel _ (h.isUnit σ hσ _ hp)) v⟩)
    fun p hp he v hv => h.mem_realVectors σ hσ p hp he v hv

/-- **The operator in a member** is the normal form. -/
theorem modelOperator_eq (h : IsGaugedPath a b Q B) (hσ : σ ∈ Icc (0 : ℝ) 1)
    {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ContDiffOn ℝ ∞ ξ HeegaardFloer.strip) :
    modelOperator (gaugedPotential (Q σ) (B σ)) ξ =
      (h.change hσ).out (fieldOperator (gaugedLead (Q σ)) (B σ) ((h.change hσ).back ξ)) := by
  have e : fieldOperator (gaugedLead (Q σ)) (B σ) (fieldMul (Q σ) ξ) =
      fieldMul (Q σ) (modelOperator (gaugedPotential (Q σ) (B σ)) ξ) := by
    refine fieldOperator_fieldMul (h.hasBoundedDeriv σ hσ).1.1 hξ (fun p hp v => ?_)
      fun p hp v => (DFunLike.congr_fun (Ring.mul_inverse_cancel _ (h.isUnit σ hσ p hp)) _).symm
    show (Q σ p * Gauge.mulI d * Ring.inverse (Q σ p) * Q σ p) v = (Q σ p * Gauge.mulI d) v
    rw [mul_assoc, Ring.inverse_mul_cancel _ (h.isUnit σ hσ p hp), mul_one]
  funext p
  show _ = Ring.inverse (Q σ p) (fieldOperator _ _ (fieldMul (Q σ) ξ) p)
  rw [e]
  by_cases hp : p ∈ HeegaardFloer.strip
  · rw [fieldMul_apply, ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ (h.isUnit σ hσ p hp)]
    rfl
  · simp [fieldOperator, hp]

end IsGaugedPath

variable {Q B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {m c : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {θ : Fin d → ℝ} {ε : ℤˣ}

/-- The potential in a field is smooth. -/
theorem contDiffOn_gaugedPotential (hQ : ContDiffOn ℝ ∞ Q HeegaardFloer.strip)
    (hu : ∀ p ∈ HeegaardFloer.strip, IsUnit (Q p)) (hB : ContDiffOn ℝ ∞ B HeegaardFloer.strip) :
    ContDiffOn ℝ ∞ (gaugedPotential Q B) HeegaardFloer.strip := by
  have hd := hQ.fderivWithin uniqueDiffOn_strip (m := ∞) le_rfl
  exact (contDiffOn_inverse hQ hu).clm_comp (((hd.clm_apply contDiffOn_const).add
    (((hQ.clm_comp contDiffOn_const).clm_comp (contDiffOn_inverse hQ hu)).clm_comp
      (hd.clm_apply contDiffOn_const))).add (hB.clm_comp hQ))

/-- The limit of the potential in a field. -/
theorem endLimit_gaugedPotential (hQ : EndLimit Q m ε) (hm : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (m s))
    (hB : EndLimit B c ε)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, derivWithin m (Icc 0 1) s + c s * m s = m s * diagI θ) :
    EndLimit (gaugedPotential Q B) (fun _ => diagI θ) ε := by
  have hA : EndLimit (gaugedLead Q)
      (fun s => m s * Gauge.mulI d * Ring.inverse (m s)) ε :=
    (hQ.mul (EndLimit.const _ ε)).mul (hQ.inverse hm)
  refine (((hQ.inverse hm).mul (((hQ.fderivWithin_apply (1, 0)).add
    (hA.mul (hQ.fderivWithin_apply (0, 1)))).add (hB.mul hQ))).congr (T₀ := 0)
      fun p _ _ => rfl).congr_limit fun s hs => ?_
  beta_reduce
  rw [show ((1 : ℝ), (0 : ℝ)).1 • derivWithin m (Icc 0 1) s = derivWithin m (Icc 0 1) s from
      one_smul ℝ _, show ((0 : ℝ), (1 : ℝ)).1 • derivWithin m (Icc 0 1) s = 0 by simp only; module,
    mul_zero, add_zero, h s hs, Ring.inverse_mul_cancel_left _ _ (hm s hs)]

/-- The limit of the term of order zero from that of the potential. -/
theorem endLimit_gaugedTerm (hQ : EndLimit Q m ε) (hm : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (m s))
    (hu : ∀ p ∈ HeegaardFloer.strip, IsUnit (Q p))
    (hS : EndLimit (gaugedPotential Q B) (fun _ => diagI θ) ε) :
    EndLimit B (fun s => (m s * diagI θ - derivWithin m (Icc 0 1) s) * Ring.inverse (m s)) ε := by
  have hA : EndLimit (gaugedLead Q)
      (fun s => m s * Gauge.mulI d * Ring.inverse (m s)) ε :=
    (hQ.mul (EndLimit.const _ ε)).mul (hQ.inverse hm)
  refine ((((hQ.mul hS).sub ((hQ.fderivWithin_apply (1, 0)).add
    (hA.mul (hQ.fderivWithin_apply (0, 1))))).mul (hQ.inverse hm)).congr (T₀ := 0)
      fun p hp _ => ?_).congr_limit fun s hs => ?_
  · rw [gaugedPotential, Ring.mul_inverse_cancel_left _ _ (hu p hp), add_sub_cancel_left,
      mul_assoc, Ring.mul_inverse_cancel _ (hu p hp), mul_one]
  · beta_reduce
    rw [show ((1 : ℝ), (0 : ℝ)).1 • derivWithin m (Icc 0 1) s = derivWithin m (Icc 0 1) s from
      one_smul ℝ _, show ((0 : ℝ), (1 : ℝ)).1 • derivWithin m (Icc 0 1) s = 0 by simp only; module,
      mul_zero, add_zero]

/-- The correction at an end of the interpolated term of order zero. -/
theorem exists_endCorrection {Q₀ Q₁ B₀ B₁ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {m₀ m₁ : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {C δ : ℝ} (hQ₀ : EndLimit Q₀ m₀ ε)
    (hQ₁ : EndLimit Q₁ m₁ ε) (hm₀ : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (m₀ s))
    (hm₁ : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (m₁ s))
    (hu₀ : ∀ p ∈ HeegaardFloer.strip, IsUnit (Q₀ p))
    (hu₁ : ∀ p ∈ HeegaardFloer.strip, IsUnit (Q₁ p))
    (hS₀ : EndLimit (gaugedPotential Q₀ B₀) (fun _ => diagI θ) ε)
    (hS₁ : EndLimit (gaugedPotential Q₁ B₁) (fun _ => diagI θ) ε)
    (hm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit ((1 - u) • m₀ s + u • m₁ s) ∧
      ‖Ring.inverse ((1 - u) • m₀ s + u • m₁ s)‖ ≤ C)
    (hm1 : ∀ s ∈ Icc (0 : ℝ) 1, ‖m₁ s‖ ≤ C)
    (hδ : ∀ p ∈ HeegaardFloer.strip, ‖B₁ p - B₀ p‖ ≤ δ) :
    ∃ c : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      ContinuousOn (Function.uncurry c) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ ∞ (c u) (Icc 0 1)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, c 0 s = 0 ∧ c 1 s = 0) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ‖c u s‖ ≤ (C * C + 1) * δ) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ D : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
        EndLimit D (c u) ε → EndLimit (gaugedPotential (fun p => (1 - u) • Q₀ p + u • Q₁ p)
          (fun p => (1 - u) • B₀ p + u • B₁ p + D p)) (fun _ => diagI θ) ε := by
  have hU := uniqueDiffOn_Icc (zero_lt_one (α := ℝ))
  have hB₀ := endLimit_gaugedTerm hQ₀ hm₀ hu₀ hS₀
  have hB₁ := endLimit_gaugedTerm hQ₁ hm₁ hu₁ hS₁
  set b₀ : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun s => (m₀ s * diagI θ - derivWithin m₀ (Icc 0 1) s) * Ring.inverse (m₀ s)
  set b₁ : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun s => (m₁ s * diagI θ - derivWithin m₁ (Icc 0 1) s) * Ring.inverse (m₁ s)
  have h0 := hB₀.contDiffOn_limit
  have h1 := hB₁.contDiffOn_limit
  have g0 := hQ₀.contDiffOn_limit
  have g1 := hQ₁.contDiffOn_limit
  set M : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun u s => (1 - u) • m₀ s + u • m₁ s
  set c : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun u s =>
    ((1 - u) • (b₀ s * m₀ s) + u • (b₁ s * m₁ s)) * Ring.inverse (M u s) -
      ((1 - u) • b₀ s + u • b₁ s) with hc
  have hMs : ∀ u, ContDiffOn ℝ ∞ (M u) (Icc 0 1) := fun u =>
    (g0.const_smul _).add (g1.const_smul _)
  have hcs : ∀ u ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ ∞ (c u) (Icc 0 1) := fun u hu =>
    ((((h0.clm_comp g0).const_smul _).add ((h1.clm_comp g1).const_smul _)).clm_comp
      (contDiffOn_inverse (hMs u) fun s hs => (hm u hu s hs).1)).sub
        ((h0.const_smul _).add (h1.const_smul _))
  refine ⟨c, ?_, hcs, fun s hs => ⟨?_, ?_⟩, fun u hu s hs => ?_, fun u hu D hD => ?_⟩
  · have f : ∀ {g : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, ContDiffOn ℝ ∞ g (Icc 0 1) →
        ContinuousOn (fun a : ℝ × ℝ => g a.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := fun hg =>
      hg.continuousOn.comp continuous_snd.continuousOn fun a ha => ha.2
    have hu : ContinuousOn (fun a : ℝ × ℝ => 1 - a.1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      (continuous_const.sub continuous_fst).continuousOn
    have hv : ContinuousOn (fun a : ℝ × ℝ => a.1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      continuous_fst.continuousOn
    refine (((hu.smul (f (h0.clm_comp g0))).add (hv.smul (f (h1.clm_comp g1)))).clm_comp ?_).sub
      ((hu.smul (f h0)).add (hv.smul (f h1)))
    intro a ha
    obtain ⟨w, hw⟩ := (hm a.1 ha.1 a.2 ha.2).1
    exact w.continuousAt_ringInverse.comp_continuousWithinAt_of_eq
      (((hu.smul (f g0)).add (hv.smul (f g1))) a ha) hw.symm
  · show ((1 - (0 : ℝ)) • (b₀ s * m₀ s) + (0 : ℝ) • (b₁ s * m₁ s)) *
      Ring.inverse ((1 - (0 : ℝ)) • m₀ s + (0 : ℝ) • m₁ s) -
        ((1 - (0 : ℝ)) • b₀ s + (0 : ℝ) • b₁ s) = 0
    rw [show ∀ v w : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), (1 - (0 : ℝ)) • v + (0 : ℝ) • w = v from
      fun v w => by module]
    rw [show ∀ v w : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), (1 - (0 : ℝ)) • v + (0 : ℝ) • w = v from
      fun v w => by module, show ∀ v w : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      (1 - (0 : ℝ)) • v + (0 : ℝ) • w = v from fun v w => by module, mul_assoc,
      Ring.mul_inverse_cancel _ (hm₀ s hs), mul_one, sub_self]
  · show ((1 - (1 : ℝ)) • (b₀ s * m₀ s) + (1 : ℝ) • (b₁ s * m₁ s)) *
      Ring.inverse ((1 - (1 : ℝ)) • m₀ s + (1 : ℝ) • m₁ s) -
        ((1 - (1 : ℝ)) • b₀ s + (1 : ℝ) • b₁ s) = 0
    rw [show ∀ v w : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), (1 - (1 : ℝ)) • v + (1 : ℝ) • w = w from
      fun v w => by module, show ∀ v w : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      (1 - (1 : ℝ)) • v + (1 : ℝ) • w = w from fun v w => by module,
      show ∀ v w : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), (1 - (1 : ℝ)) • v + (1 : ℝ) • w = w from
      fun v w => by module, mul_assoc, Ring.mul_inverse_cancel _ (hm₁ s hs), mul_one, sub_self]
  · have e : c u s = u • ((b₁ s - b₀ s) * (m₁ s * Ring.inverse (M u s))) - u • (b₁ s - b₀ s) := by
      have hid : b₀ s * M u s * Ring.inverse (M u s) = b₀ s := by
        rw [mul_assoc, Ring.mul_inverse_cancel _ (hm u hu s hs).1, mul_one]
      have hexp : (1 - u) • (b₀ s * m₀ s) + u • (b₁ s * m₁ s) =
          b₀ s * M u s + u • ((b₁ s - b₀ s) * m₁ s) := by
        ext v : 1
        simp [M, smul_sub, sub_smul]
      have h3 : (b₀ s * M u s + u • ((b₁ s - b₀ s) * m₁ s)) * Ring.inverse (M u s) =
          b₀ s + u • ((b₁ s - b₀ s) * (m₁ s * Ring.inverse (M u s))) := by
        rw [add_mul, hid]
        congr 1
      show ((1 - u) • (b₀ s * m₀ s) + u • (b₁ s * m₁ s)) * Ring.inverse (M u s) -
        ((1 - u) • b₀ s + u • b₁ s) = _
      rw [hexp, h3]
      module
    have hb : ‖b₁ s - b₀ s‖ ≤ δ := (hB₁.sub hB₀).norm_limit_le hδ hs
    have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hb
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hm1 s hs)
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hu.1]
    have h2 : ‖(b₁ s - b₀ s) * (m₁ s * Ring.inverse (M u s))‖ ≤ δ * (C * C) :=
      (norm_mul_le _ _).trans (mul_le_mul hb ((norm_mul_le _ _).trans
        (mul_le_mul (hm1 s hs) (hm u hu s hs).2 (norm_nonneg _) hC0)) (norm_nonneg _) hδ0)
    nlinarith [hu.1, hu.2, mul_le_of_le_one_left (norm_nonneg ((b₁ s - b₀ s) *
      (m₁ s * Ring.inverse (M u s)))) hu.2, mul_le_of_le_one_left (norm_nonneg (b₁ s - b₀ s)) hu.2]
  · have hD' : EndLimit (fun p => (1 - u) • B₀ p + u • B₁ p + D p)
        (fun s => ((1 - u) • (b₀ s * m₀ s) + u • (b₁ s * m₁ s)) * Ring.inverse (M u s)) ε :=
      (((hB₀.combination hB₁ (1 - u) u)).add hD).congr_limit fun s _ => by
        simp only [hc, add_sub_cancel]
    refine endLimit_gaugedPotential (hQ₀.combination hQ₁ (1 - u) u) (fun s hs => (hm u hu s hs).1)
      hD' fun s hs => ?_
    beta_reduce
    rw [mul_assoc, Ring.inverse_mul_cancel _ (hm u hu s hs).1, mul_one]
    have hd : derivWithin (fun s => (1 - u) • m₀ s + u • m₁ s) (Icc 0 1) s =
        (1 - u) • derivWithin m₀ (Icc 0 1) s + u • derivWithin m₁ (Icc 0 1) s := by
      have d0 := ((g0 s hs).differentiableWithinAt (by simp)).hasDerivWithinAt
      have d1 := ((g1 s hs).differentiableWithinAt (by simp)).hasDerivWithinAt
      exact ((d0.fun_const_smul (1 - u)).fun_add (d1.fun_const_smul u)).derivWithin (hU s hs)
    have k0 : b₀ s * m₀ s = m₀ s * diagI θ - derivWithin m₀ (Icc 0 1) s := by
      simp only [b₀, mul_assoc, Ring.inverse_mul_cancel _ (hm₀ s hs), mul_one]
    have k1 : b₁ s * m₁ s = m₁ s * diagI θ - derivWithin m₁ (Icc 0 1) s := by
      simp only [b₁, mul_assoc, Ring.inverse_mul_cancel _ (hm₁ s hs), mul_one]
    rw [hd, k0, k1]
    ext v : 1
    simp [smul_sub]
    abel

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X} {x y : X}
  {r r₀ : StripRep d X} {φ φ₀ : WhitneyClass Tα Tβ x y} {F : FramedTori (d := d) Tα Tβ} {k : ℤ}
  {G G₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- A gauge carries `i` to the structure in the frame. -/
theorem IsGauge.gaugedLead_eq (hr : r.IsOver φ) (hG : IsGauge F r x y k G) :
    EqOn (gaugedLead G) (frameStructure r) HeegaardFloer.strip := fun p hp => by
  rw [gaugedLead, ← hG.frameStructure_mul hr hp, mul_assoc,
    Ring.mul_inverse_cancel _ (hG.isUnit hp), mul_one]

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The two forms of the potential in a gauge agree. -/
theorem IsGauge.gaugedPotential_eq (hr : r.IsOver φ) (hG : IsGauge F r x y k G) :
    EqOn (gaugedPotential G r.potential) (gaugePotential r G) HeegaardFloer.strip := fun p hp => by
  rw [gaugedPotential, hG.gaugedLead_eq hr hp]
  rfl

/-- The limits of a gauge at the two ends. -/
theorem IsGauge.exists_limits (hr : r.IsOver φ) (hG : IsGauge F r x y k G) (ε : ℤˣ) :
    ∃ m : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (m s)) ∧
      EndLimit G m ε ∧ EndLimit (gaugedPotential G r.potential)
        (fun _ => diagI (if ε = 1 then shiftEnd k (F.angle y) else F.angle x)) ε := by
  obtain ⟨hxI, hyI⟩ := mem_inter_of_isOver hr
  have hS := (hG.isPotential hr)
  rcases Int.units_eq_one_or ε with rfl | rfl
  · obtain ⟨l, hlu, -, -, hl, -⟩ := exists_endLimit hr hG hr.2.2.2.2.2.2
      (H := fun s => ((F.frameβ y).restrictScalars ℝ) * TR.endRotation (shiftEnd k (F.angle y)) s)
      (contDiffOn_const.clm_comp (contDiffOn_rotation _)) hG.right
    refine ⟨_, fun s hs => (hlu s hs).ringInverse.mul
      ((ContinuousLinearMap.isUnit_iff_bijective (f := (F.frameβ y).restrictScalars ℝ)).2
        (F.bijective_β y hyI.2) |>.mul (isUnit_endRotation _ s)), hl, ?_⟩
    rw [if_pos rfl]
    exact hS.endLimit_right.congr (T₀ := 0) fun p hp _ => hG.gaugedPotential_eq hr hp
  · obtain ⟨l, hlu, -, -, hl, -⟩ := exists_endLimit hr hG hr.2.2.2.2.2.1
      (H := fun s => ((F.frameβ x).restrictScalars ℝ) * TR.endRotation (F.angle x) s)
      (contDiffOn_const.clm_comp (contDiffOn_rotation _)) hG.left
    refine ⟨_, fun s hs => (hlu s hs).ringInverse.mul
      ((ContinuousLinearMap.isUnit_iff_bijective (f := (F.frameβ x).restrictScalars ℝ)).2
        (F.bijective_β x hxI.2) |>.mul (isUnit_endRotation _ s)), hl, ?_⟩
    rw [if_neg (by decide)]
    exact hS.endLimit_left.congr (T₀ := 0) fun p hp _ => hG.gaugedPotential_eq hr hp

/-- **Interpolation.** A gauge of a representative and one, uniformly close to it, of a
representative with uniformly close potential are joined by a path of operators in gauges near
the first operator. -/
theorem IsGauge.exists_gaugedPath (hr₀ : r₀.IsOver φ₀) (hG₀ : IsGauge F r₀ x y k G₀) {η : ℝ}
    (hη : 0 < η) :
    ∃ δ > 0, ∀ (r : StripRep d X) (φ : WhitneyClass Tα Tβ x y)
      (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), r.IsOver φ → IsGauge F r x y k G →
      (∀ p ∈ HeegaardFloer.strip,
        ‖G p - G₀ p‖ ≤ δ ∧ ‖r.potential p - r₀.potential p‖ ≤ δ) →
      ∃ Q B : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
        IsGaugedPath (F.angle x) (shiftEnd k (F.angle y)) Q B ∧
        EqOn (Q 0) G₀ HeegaardFloer.strip ∧ EqOn (B 0) r₀.potential HeegaardFloer.strip ∧
        EqOn (Q 1) G HeegaardFloer.strip ∧ EqOn (B 1) r.potential HeegaardFloer.strip ∧
        ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p ∈ HeegaardFloer.strip,
          ‖gaugedLead (Q σ) p - frameStructure r₀ p‖ ≤ η ∧
            ‖B σ p - r₀.potential p‖ ≤ η := by
  obtain ⟨C₁, hC₁⟩ := (hG₀.hasBoundedDeriv hr₀).1.2 0
  obtain ⟨C₂, hC₂⟩ := (hG₀.hasBoundedDeriv hr₀).2.2 0
  set C := max 1 (max (max C₁ C₂) ‖Gauge.mulI d‖)
  have hC1 : (1 : ℝ) ≤ C := le_max_left _ _
  have hC0 : (0 : ℝ) < C := lt_of_lt_of_le one_pos hC1
  have hI : ‖Gauge.mulI d‖ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hG₀n : ∀ p ∈ HeegaardFloer.strip, ‖G₀ p‖ ≤ C ∧ ‖Ring.inverse (G₀ p)‖ ≤ C := fun p hp => by
    have a1 := hC₁ p hp
    have a2 := hC₂ p hp
    rw [norm_iteratedFDerivWithin_zero] at a1 a2
    exact ⟨a1.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)),
      a2.trans (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))⟩
  set δ := min (1 / (2 * C)) (η / (20 * C ^ 4))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ, fun r φ G hr hG hclose => ?_⟩
  have hδC : C * δ ≤ 1 / 2 := by
    calc C * δ ≤ C * (1 / (2 * C)) := by gcongr; exact min_le_left _ _
      _ = 1 / 2 := by field_simp
  have hδη : 20 * C ^ 4 * δ ≤ η := by
    calc 20 * C ^ 4 * δ ≤ 20 * C ^ 4 * (η / (20 * C ^ 4)) := by
          gcongr; exact min_le_right _ _
      _ = η := by field_simp
  have hδ1 : δ ≤ C := by nlinarith
  set Q : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun u p => (1 - u) • G₀ p + u • G p with hQ
  have hQn : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ HeegaardFloer.strip,
      ‖Q u p - G₀ p‖ ≤ δ ∧ IsUnit (Q u p) ∧ ‖Ring.inverse (Q u p)‖ ≤ 2 * C := by
    intro u hu p hp
    have e : Q u p - G₀ p = u • (G p - G₀ p) := by simp only [hQ]; module
    have h : ‖Q u p - G₀ p‖ ≤ δ := by
      rw [e, norm_smul, Real.norm_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans (hclose p hp).1
    exact ⟨h, isUnit_and_norm_inverse_le (hG₀.isUnit hp) (hG₀n p hp).2
      ((mul_le_mul_of_nonneg_left h hC0.le).trans hδC)⟩
  have hGn : ∀ p ∈ HeegaardFloer.strip, ‖G p‖ ≤ 2 * C := fun p hp => by
    have := norm_le_norm_add_norm_sub' (G p) (G₀ p)
    linarith [(hG₀n p hp).1, (hclose p hp).1]
  -- the corrections at the two ends
  have hend : ∀ ε : ℤˣ, ∃ (m₀ m₁ : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (c : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      EndLimit G₀ m₀ ε ∧ EndLimit G m₁ ε ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit ((1 - u) • m₀ s + u • m₁ s)) ∧
      ContinuousOn (Function.uncurry c) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ ∞ (c u) (Icc 0 1)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, c 0 s = 0 ∧ c 1 s = 0) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ‖c u s‖ ≤ 5 * C ^ 4 * δ) ∧
      (∃ b₀ b₁, EndLimit r₀.potential b₀ ε ∧ EndLimit r.potential b₁ ε) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ D : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), EndLimit D (c u) ε →
        EndLimit (gaugedPotential (Q u)
            (fun p => (1 - u) • r₀.potential p + u • r.potential p + D p))
          (fun _ => diagI (if ε = 1 then shiftEnd k (F.angle y) else F.angle x)) ε := by
    intro ε
    obtain ⟨m₀, hu₀, hl₀, hS₀⟩ := hG₀.exists_limits hr₀ ε
    obtain ⟨m₁, hu₁, hl₁, hS₁⟩ := hG.exists_limits hr ε
    have hm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit ((1 - u) • m₀ s + u • m₁ s) ∧
        ‖Ring.inverse ((1 - u) • m₀ s + u • m₁ s)‖ ≤ 2 * C := by
      intro u hu s hs
      refine isUnit_and_norm_inverse_le (y := m₀ s) (hu₀ s hs)
        ((hl₀.inverse hu₀).norm_limit_le (fun p hp => (hG₀n p hp).2) hs) ?_
      refine (mul_le_mul_of_nonneg_left ?_ hC0.le).trans hδC
      exact ((hl₀.combination hl₁ (1 - u) u).sub hl₀).norm_limit_le
        (fun p hp => (hQn u hu p hp).1) hs
    obtain ⟨c, hcc, hcs, hc0, hcn, hcS⟩ := exists_endCorrection hl₀ hl₁ hu₀ hu₁
      (fun p hp => hG₀.isUnit hp) (fun p hp => hG.isUnit hp) hS₀ hS₁ hm
      (fun s hs => hl₁.norm_limit_le hGn hs) (fun p hp => (hclose p hp).2)
    refine ⟨m₀, m₁, c, hl₀, hl₁, fun u hu s hs => (hm u hu s hs).1, hcc, hcs, hc0,
      fun u hu s hs => (hcn u hu s hs).trans ?_,
      ⟨_, _, endLimit_gaugedTerm hl₀ hu₀ (fun p hp => hG₀.isUnit hp) hS₀,
        endLimit_gaugedTerm hl₁ hu₁ (fun p hp => hG.isUnit hp) hS₁⟩, hcS⟩
    have h2 : (1 : ℝ) ≤ C ^ 2 := one_le_pow₀ hC1
    have h4 : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ hC1 (by norm_num)
    exact mul_le_mul_of_nonneg_right (by nlinarith) hδ.le
  choose m₀ m₁ c hl₀ hl₁ hmu hcc hcs hc0 hcn hbl hcS using hend
  -- the terms of order zero
  set ρ : ℤˣ → ℝ → ℝ := fun ε t => Real.smoothTransition (((ε : ℤ) : ℝ) * t) with hρ
  set B : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun u p =>
    (1 - u) • r₀.potential p + u • r.potential p +
      (ρ 1 p.2 • c 1 u p.1 + ρ (-1) p.2 • c (-1) u p.1) with hB
  have hρs : ∀ ε, ContDiff ℝ ∞ fun p : ℝ × ℝ => ρ ε p.2 := fun ε =>
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_snd)
  have hρn : ∀ ε t, 0 ≤ ρ ε t ∧ ρ ε t ≤ 1 := fun ε t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hlate : ∀ (ε : ℤˣ) (p : ℝ × ℝ), 1 ≤ ((ε : ℤ) : ℝ) * p.2 →
      ρ ε p.2 = 1 ∧ ρ (-ε) p.2 = 0 := fun ε p hp => by
    refine ⟨Real.smoothTransition.one_of_one_le hp, Real.smoothTransition.zero_of_nonpos ?_⟩
    push_cast
    linarith
  have hD : ∀ u ∈ Icc (0 : ℝ) 1, ∀ ε : ℤˣ, EndLimit
      (fun p => ρ 1 p.2 • c 1 u p.1 + ρ (-1) p.2 • c (-1) u p.1) (c ε u) ε := by
    intro u hu ε
    refine (EndLimit.of_fst (hcs ε u hu) ε).congr (T₀ := 1) fun p _ hpT => ?_
    obtain ⟨e1, e2⟩ := hlate ε p hpT
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [e1, e2]; module
    · rw [neg_neg] at e2; rw [e1, e2]; module
  have hBs : ∀ u ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ ∞ (B u) HeegaardFloer.strip := fun u hu =>
    ((hr₀.2.2.2.1.const_smul _).add (hr.2.2.2.1.const_smul _)).add
      (((hρs 1).contDiffOn.smul ((hcs 1 u hu).comp contDiff_fst.contDiffOn fun p hp => hp.1)).add
        ((hρs (-1)).contDiffOn.smul
          ((hcs (-1) u hu).comp contDiff_fst.contDiffOn fun p hp => hp.1)))
  have hQs : ∀ u, ContDiffOn ℝ ∞ (Q u) HeegaardFloer.strip := fun u =>
    (hG₀.contDiffOn.const_smul _).add (hG.contDiffOn.const_smul _)
  have hQu : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ HeegaardFloer.strip, IsUnit (Q u p) :=
    fun u hu p hp => (hQn u hu p hp).2.1
  have hQl : ∀ u ∈ Icc (0 : ℝ) 1, ∀ ε, EndLimit (Q u)
      (fun s => (1 - u) • m₀ ε s + u • m₁ ε s) ε := fun u _ ε =>
    (hl₀ ε).combination (hl₁ ε) (1 - u) u
  have hBl : ∀ u ∈ Icc (0 : ℝ) 1, HasBoundedDeriv (B u) HeegaardFloer.strip := fun u hu => by
    obtain ⟨a₀, a₁, h₀, h₁⟩ := hbl 1
    obtain ⟨b₀, b₁, k₀, k₁⟩ := hbl (-1)
    exact hasBoundedDeriv_of_endLimits (hBs u hu)
      ((h₀.combination h₁ (1 - u) u).add (hD u hu 1))
      ((k₀.combination k₁ (1 - u) u).add (hD u hu (-1)))
  have hQb : ∀ u ∈ Icc (0 : ℝ) 1, HasBoundedDeriv (Q u) HeegaardFloer.strip ∧
      HasBoundedDeriv (fun p => Ring.inverse (Q u p)) HeegaardFloer.strip := fun u hu =>
    ⟨hasBoundedDeriv_of_endLimits (hQs u) (hQl u hu 1) (hQl u hu (-1)),
      hasBoundedDeriv_of_endLimits (contDiffOn_inverse (hQs u) (hQu u hu))
        ((hQl u hu 1).inverse (hmu 1 u hu)) ((hQl u hu (-1)).inverse (hmu (-1) u hu))⟩
  have hbdd : ∀ {f : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      HasBoundedDeriv f HeegaardFloer.strip → ∃ K, ∀ p ∈ HeegaardFloer.strip, ‖f p‖ ≤ K :=
    fun hf => (hf.2 0).imp fun K hK p hp => by simpa using hK p hp
  have hbd1 : ∀ {f : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (v : ℝ × ℝ),
      HasBoundedDeriv f HeegaardFloer.strip →
      ∃ K, ∀ p ∈ HeegaardFloer.strip, ‖fderivWithin ℝ f HeegaardFloer.strip p v‖ ≤ K := by
    intro f v hf
    obtain ⟨K, hK⟩ := hf.2 1
    refine ⟨K * ‖v‖, fun p hp => ((fderivWithin ℝ f HeegaardFloer.strip p).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))⟩
    have := hK p hp
    rwa [norm_iteratedFDerivWithin_one _ (uniqueDiffOn_strip p hp)] at this
  -- continuity in the parameter
  have hQc : IsSupContinuous Q (Icc 0 1) := by
    obtain ⟨K, hK⟩ := hbdd (hG.hasBoundedDeriv hr).1
    exact isSupContinuous_segment continuousOn_id (C := K + C) fun p hp =>
      (norm_sub_le _ _).trans (add_le_add (hK p hp) (hG₀n p hp).1)
  have hQd : ∀ v, IsSupContinuous
      (fun u p => fderivWithin ℝ (Q u) HeegaardFloer.strip p v) (Icc 0 1) := fun v => by
    obtain ⟨K₀, hK₀⟩ := hbd1 v (hG₀.hasBoundedDeriv hr₀).1
    obtain ⟨K, hK⟩ := hbd1 v (hG.hasBoundedDeriv hr).1
    refine (isSupContinuous_segment (c := id) continuousOn_id (C := K + K₀)
      (S := fun p => fderivWithin ℝ G₀ HeegaardFloer.strip p v)
      (S' := fun p => fderivWithin ℝ G HeegaardFloer.strip p v) fun p hp =>
      (norm_sub_le _ _).trans (add_le_add (hK p hp) (hK₀ p hp))).congr fun u _ p hp => ?_
    have h1 := ((hG₀.contDiffOn p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have h2 := ((hG.contDiffOn p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
    simp only [hQ]
    rw [((h1.fun_const_smul (1 - u)).fun_add (h2.fun_const_smul u)).fderivWithin
      (uniqueDiffOn_strip p hp)]
    rfl
  have hQi : IsSupContinuous (fun u p => Ring.inverse (Q u p)) (Icc 0 1) :=
    hQc.inverse hQu fun u hu => hbdd (hQb u hu).2
  have hA : IsSupContinuous (fun u => gaugedLead (Q u)) (Icc 0 1) := by
    refine (hQc.mul (isSupContinuous_const fun _ => Gauge.mulI d) (fun u hu => hbdd (hQb u hu).1)
      fun _ _ => ⟨C, fun _ _ => hI⟩).mul hQi (fun u hu => ?_) fun u hu => hbdd (hQb u hu).2
    obtain ⟨K, hK⟩ := hbdd (hQb u hu).1
    exact ⟨K * C, fun p hp => (norm_mul_le _ _).trans
      (mul_le_mul (hK p hp) hI (norm_nonneg _) ((norm_nonneg _).trans (hK p hp)))⟩
  have hcorr : ∀ ε, IsSupContinuous
      (fun u (p : ℝ × ℝ) => ρ ε p.2 • c ε u p.1) (Icc 0 1) := fun ε => by
    refine isSupContinuous_of_uniform_ends (f := fun u (p : ℝ × ℝ) => ρ ε p.2 • c ε u p.1)
      (((hρs ε).continuous.comp continuous_snd).continuousOn.smul
        ((hcc ε).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
          fun a ha => ⟨ha.1, ha.2.1⟩)) fun ε' e he => ⟨1, fun u _ s _ t t' ht ht' => ?_⟩
    have : ρ ε t = ρ ε t' := by
      rcases eq_or_ne ε ε' with rfl | hne
      · rw [(hlate ε (s, t) ht).1, (hlate ε (s, t') ht').1]
      · obtain rfl : ε = -ε' := Int.units_ne_iff_eq_neg.1 hne
        rw [(hlate ε' (s, t) ht).2, (hlate ε' (s, t') ht').2]
    simp [this, he.le]
  have hBc : IsSupContinuous B (Icc 0 1) := by
    obtain ⟨a₀, a₁, h₀, h₁⟩ := hbl 1
    obtain ⟨b₀, b₁, k₀, k₁⟩ := hbl (-1)
    obtain ⟨K, hK⟩ := hbdd ((hasBoundedDeriv_of_endLimits hr.2.2.2.1 h₁ k₁))
    obtain ⟨K₀, hK₀⟩ := hbdd ((hasBoundedDeriv_of_endLimits hr₀.2.2.2.1 h₀ k₀))
    exact (isSupContinuous_segment (c := id) continuousOn_id (C := K + K₀) fun p hp =>
      (norm_sub_le _ _).trans (add_le_add (hK p hp) (hK₀ p hp))).add ((hcorr 1).add (hcorr (-1)))
  refine ⟨Q, B, ⟨hQu, fun u hu => ⟨(hQb u hu).1, (hQb u hu).2, hBl u hu⟩,
    fun u hu p hp he v hv => ?_, fun u hu => ?_, hQc, hA, hBc, ?_⟩, fun p _ => ?_, fun p hp => ?_,
    fun p _ => ?_, fun p hp => ?_, fun u hu p hp => ⟨?_, ?_⟩⟩
  · have key : ∀ w ∈ realVectors d, Q u p w ∈ realVectors d := fun w hw =>
      (CR.realSubspace d).add_mem
        ((CR.realSubspace d).smul_mem _ (hG₀.mem_realVectors hr₀ hp he hw).1)
        ((CR.realSubspace d).smul_mem _ (hG.mem_realVectors hr hp he hw).1)
    exact ⟨key v hv, inverse_mem_realVectors (hQu u hu p hp) key hv⟩
  · refine isPotential_of_endLimits (contDiffOn_gaugedPotential (hQs u) (hQu u hu) (hBs u hu))
      ?_ ?_
    · simpa [hB] using hcS (-1) u hu _ (hD u hu (-1))
    · simpa [hB] using hcS 1 u hu _ (hD u hu 1)
  · refine hQi.mul ((((hQd (1, 0)).add (hA.mul (hQd (0, 1)) (fun u hu => ?_)
      fun u hu => hbd1 _ (hQb u hu).1))).add (hBc.mul hQc (fun u hu => hbdd (hBl u hu))
        fun u hu => hbdd (hQb u hu).1)) (fun u hu => hbdd (hQb u hu).2) fun u hu => ?_
    · obtain ⟨K, hK⟩ := hbdd (hQb u hu).1
      obtain ⟨K', hK'⟩ := hbdd (hQb u hu).2
      refine ⟨K * C * K', fun p hp => (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul (hK p hp) hI (norm_nonneg _) ((norm_nonneg _).trans (hK p hp)))) (hK' p hp)
          (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans (hK p hp)) hC0.le))⟩
    · obtain ⟨K₁, hK₁⟩ := hbd1 (1, 0) (hQb u hu).1
      obtain ⟨K₂, hK₂⟩ := hbd1 (0, 1) (hQb u hu).1
      obtain ⟨K, hK⟩ := hbdd (hQb u hu).1
      obtain ⟨K', hK'⟩ := hbdd (hQb u hu).2
      obtain ⟨L, hL⟩ := hbdd (hBl u hu)
      refine ⟨K₁ + |K| * C * |K'| * K₂ + |L| * K, fun p hp => ?_⟩
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (hK₁ p hp)
        ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul
          ((norm_mul_le _ _).trans (mul_le_mul ((hK p hp).trans (le_abs_self K)) hI
            (norm_nonneg _) (abs_nonneg K))) ((hK' p hp).trans (le_abs_self K')) (norm_nonneg _)
              (mul_nonneg (abs_nonneg K) hC0.le))) (hK₂ p hp) (norm_nonneg _) (by positivity)))))
        ((norm_mul_le _ _).trans (mul_le_mul ((hL p hp).trans (le_abs_self L)) (hK p hp)
          (norm_nonneg _) (abs_nonneg L))))
  · simp only [hQ]; module
  · simp only [hB, (hc0 1 p.1 hp.1).1, (hc0 (-1) p.1 hp.1).1]; module
  · simp only [hQ]; module
  · simp only [hB, (hc0 1 p.1 hp.1).2, (hc0 (-1) p.1 hp.1).2]; module
  · rw [← hG₀.gaugedLead_eq hr₀ hp]
    obtain ⟨hd, hu', hi⟩ := hQn u hu p hp
    obtain ⟨hn, hin⟩ := hG₀n p hp
    have e : gaugedLead (Q u) p - gaugedLead G₀ p =
        (Q u p - G₀ p) * Gauge.mulI d * Ring.inverse (Q u p) + G₀ p * Gauge.mulI d *
          (Ring.inverse (G₀ p) * (G₀ p - Q u p) * Ring.inverse (Q u p)) := by
      have h2 : Ring.inverse (G₀ p) * (G₀ p - Q u p) * Ring.inverse (Q u p) =
          Ring.inverse (Q u p) - Ring.inverse (G₀ p) := by
        rw [mul_sub, Ring.inverse_mul_cancel _ (hG₀.isUnit hp), sub_mul, one_mul, mul_assoc,
          Ring.mul_inverse_cancel _ hu', mul_one]
      rw [h2, gaugedLead, gaugedLead, sub_mul (Q u p), sub_mul, mul_sub]
      abel
    rw [e]
    have h1 : ‖(Q u p - G₀ p) * Gauge.mulI d * Ring.inverse (Q u p)‖ ≤ δ * C * (2 * C) :=
      (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul hd hI (norm_nonneg _) hδ.le)) hi (norm_nonneg _) (by positivity))
    have h2 : ‖G₀ p * Gauge.mulI d *
        (Ring.inverse (G₀ p) * (G₀ p - Q u p) * Ring.inverse (Q u p))‖ ≤
          C * C * (C * δ * (2 * C)) :=
      (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul hn hI (norm_nonneg _) hC0.le)) ((norm_mul_le _ _).trans
          (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hin
            (by rw [norm_sub_rev]; exact hd) (norm_nonneg _) hC0.le)) hi (norm_nonneg _)
              (by positivity))) (norm_nonneg _) (by positivity))
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    have : C ^ 2 * δ ≤ C ^ 4 * δ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC1 (by norm_num)) hδ.le
    nlinarith [pow_pos hC0 4]
  · have e : B u p - r₀.potential p = u • (r.potential p - r₀.potential p) +
        (ρ 1 p.2 • c 1 u p.1 + ρ (-1) p.2 • c (-1) u p.1) := by simp only [hB]; module
    rw [e]
    have hsm : ∀ {t K : ℝ} {w : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, 0 ≤ t → t ≤ 1 → ‖w‖ ≤ K →
        ‖t • w‖ ≤ K := fun {t K w} h0 h1 hw => by
      rw [norm_smul, Real.norm_of_nonneg h0]
      exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans hw
    refine (norm_add_le _ _).trans ((add_le_add (hsm hu.1 hu.2 (hclose p hp).2)
      ((norm_add_le _ _).trans (add_le_add (hsm (hρn 1 p.2).1 (hρn 1 p.2).2 (hcn 1 u hu p.1 hp.1))
        (hsm (hρn (-1) p.2).1 (hρn (-1) p.2).2 (hcn (-1) u hu p.1 hp.1))))).trans ?_)
    have : δ ≤ C ^ 4 * δ := le_mul_of_one_le_left hδ.le (one_le_pow₀ hC1)
    nlinarith [pow_pos hC0 4]

end FloerAnalysis.Orientation
