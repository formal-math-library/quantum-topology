/-
Signs of normal forms along a path of operators in gauges.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.FamilyTransport

/-!
# Signs along a path of operators in gauges

Along a path of operators in gauges with potentials of fixed ends an orientation of the normal
forms, read in the gauges, changes by the transported sign of the operators.

## Main results

* `FarFloer.Signs.sign_gaugedPath_transport`: the signs at the two ends of the path.
-/

open scoped ContDiff
open Set HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {a b : Fin d → ℝ}
  {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
  {Q B : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {σ : ℝ}

/-- The operator of a member of a path of operators in gauges. -/
abbrev gaugedOperator (Q B : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (σ : ℝ) :
    (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ :=
  fieldOperator (gaugedLead (Q σ)) (B σ)

/-- A border read in the gauge of a member. -/
abbrev memberBorder (Q : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (σ : ℝ) (f : StripBorder d) :
    StripBorder d :=
  changeBorder (Q σ) (fun p => Ring.inverse (Q σ p)) f

/-- The gauge of a member carries its operator to the normal form. -/
theorem intertwines_gauged (h : IsGaugedPath a b Q B) (hσ : σ ∈ Icc (0 : ℝ) 1) :
    (h.change hσ).Intertwines (gaugedOperator Q B σ)
      (modelOperator (gaugedPotential (Q σ) (B σ))) where
  isLinearMap := isLinearMap_fieldOperator _ _
  mapsTo u hu := fieldOperator_mem_targets (h.hasBoundedDeriv_lead hσ).uniform
    (h.hasBoundedDeriv σ hσ).2.2.uniform ⟨u, hu⟩
  eq _ hu := h.modelOperator_eq hσ hu.1.2.1

variable (ha : IsGeneric a) (hb : IsGeneric b) (hs : IsModelSign a b sgn)
  (h : IsGaugedPath a b Q B)
include ha hb hs h

omit ha hb in
/-- The sign in one gauge changes by the relative sign. -/
theorem sign_memberBorder_relSign (hσ : σ ∈ Icc (0 : ℝ) 1) {f g : StripBorder d}
    (hf : f.IsFraming (gaugedOperator Q B σ) (stripSections d) (stripTargets d) (stripForms d))
    (hg : g.IsFraming (gaugedOperator Q B σ) (stripSections d) (stripTargets d) (stripForms d)) :
    sgn (gaugedPotential (Q σ) (B σ)) (memberBorder Q σ g) =
      sgn (gaugedPotential (Q σ) (B σ)) (memberBorder Q σ f) *
        relSign (gaugedOperator Q B σ) (stripSections d) (stripTargets d) (stripForms d) f g := by
  refine (hs.mul_relSign _ _ _ (h.isPotential σ hσ)
    ((h.change hσ).isFraming (intertwines_gauged h hσ) hf)
    ((h.change hσ).isFraming (intertwines_gauged h hσ) hg)).trans ?_
  exact congrArg _ ((h.change hσ).relSign_transport (intertwines_gauged h hσ) hf hg)

/-- A border that frames along an interval keeps its sign. -/
theorem sign_memberBorder_eq {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (huv : u ≤ v) {f : StripBorder d}
    (hf : ∀ τ ∈ Icc u v,
      f.IsFraming (gaugedOperator Q B τ) (stripSections d) (stripTargets d) (stripForms d)) :
    sgn (gaugedPotential (Q v) (B v)) (memberBorder Q v f) =
      sgn (gaugedPotential (Q u) (B u)) (memberBorder Q u f) := by
  set g : ℝ → ℝ := fun τ => u + τ * (v - u) with hg
  have hgc : Continuous g := continuous_const.add (continuous_id.mul continuous_const)
  have hguv : MapsTo g (Icc 0 1) (Icc u v) := fun τ hτ =>
    ⟨by simp only [hg]; nlinarith [hτ.1], by simp only [hg]; nlinarith [hτ.2]⟩
  have hgm : MapsTo g (Icc 0 1) (Icc 0 1) := fun τ hτ =>
    Icc_subset_Icc hu.1 hv.2 (hguv hτ)
  have hinv : IsSupContinuous (fun σ p => Ring.inverse (Q σ p)) (Icc 0 1) :=
    h.continuous_field.inverse h.isUnit fun σ hσ => by
      obtain ⟨C, hC⟩ := (h.hasBoundedDeriv σ hσ).2.1.2 0
      exact ⟨C, fun p hp => by simpa using hC p hp⟩
  have key := hs.fieldMul_eq ha hb (S := fun τ => gaugedPotential (Q (g τ)) (B (g τ)))
    (G := fun τ => Q (g τ)) (H := fun τ p => Ring.inverse (Q (g τ) p))
    (fun τ hτ => h.isPotential _ (hgm hτ)) (h.continuous_potential.comp hgc.continuousOn hgm)
    (h.continuous_field.comp hgc.continuousOn hgm) (hinv.comp hgc.continuousOn hgm) f
    (hf u ⟨le_rfl, huv⟩).1 (hf u ⟨le_rfl, huv⟩).2.1
    fun τ hτ => (h.change (hgm hτ)).isFraming (intertwines_gauged h (hgm hτ)) (hf _ (hguv hτ))
  simpa [hg, memberBorder] using key

/-- **The sign in gauges changes by the transported sign.** -/
theorem sign_gaugedPath_transport {f g : StripBorder d} {s : ℤ}
    (hf : f.IsFraming (gaugedOperator Q B 0) (stripSections d) (stripTargets d) (stripForms d))
    (hg : g.IsFraming (gaugedOperator Q B 1) (stripSections d) (stripTargets d) (stripForms d))
    (hσ : TransportSign (gaugedOperator Q B) (stripSections d) (stripTargets d) (stripForms d)
      f g s) :
    sgn (gaugedPotential (Q 1) (B 1)) (memberBorder Q 1 g) =
      s * sgn (gaugedPotential (Q 0) (B 0)) (memberBorder Q 0 f) := by
  obtain ⟨-, N, t, c, t0, t1, hm, hfr, -, rfl⟩ := hσ
  have ht : ∀ i, t i ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨t0 ▸ hm.monotone (Fin.zero_le i), t1 ▸ hm.monotone (Fin.le_last i)⟩
  have hle : ∀ i : Fin (N + 1), t i.castSucc ≤ t i.succ := fun i =>
    hm.monotone Fin.castSucc_lt_succ.le
  set P : Fin (N + 1) → ℤ := fun i =>
    sgn (gaugedPotential (Q (t i.castSucc)) (B (t i.castSucc)))
      (memberBorder Q (t i.castSucc) (c i))
  have hseg : ∀ i, sgn (gaugedPotential (Q (t i.succ)) (B (t i.succ)))
      (memberBorder Q (t i.succ) (c i)) = P i := fun i =>
    sign_memberBorder_eq ha hb hs h (ht _) (ht _) (hle i) (hfr i)
  have hstep : ∀ j : Fin N, P j.succ = P j.castSucc *
      relSign (gaugedOperator Q B (t j.succ.castSucc)) (stripSections d) (stripTargets d)
        (stripForms d) (c j.castSucc) (c j.succ) := fun j => by
    rw [← hseg j.castSucc, Fin.succ_castSucc]
    refine sign_memberBorder_relSign hs h (ht _) ?_ (hfr _ _ (left_mem_Icc.2 (hle _)))
    have := hfr j.castSucc _ (right_mem_Icc.2 (hle _))
    rwa [Fin.succ_castSucc] at this
  have hend : sgn (gaugedPotential (Q 1) (B 1)) (memberBorder Q 1 (c (Fin.last N))) =
      P (Fin.last N) := by
    have := hseg (Fin.last N)
    rwa [Fin.succ_last, t1] at this
  have hb0 : (c 0).IsFraming (gaugedOperator Q B 0) (stripSections d) (stripTargets d)
      (stripForms d) := by
    have := hfr 0 _ (left_mem_Icc.2 (hle 0))
    rwa [Fin.castSucc_zero, t0] at this
  have hb1 : (c (Fin.last N)).IsFraming (gaugedOperator Q B 1) (stripSections d) (stripTargets d)
      (stripForms d) := by
    have := hfr (Fin.last N) _ (right_mem_Icc.2 (hle _))
    rwa [Fin.succ_last, t1] at this
  have h0 : P 0 = sgn (gaugedPotential (Q 0) (B 0)) (memberBorder Q 0 (c 0)) := by
    simp only [P, Fin.castSucc_zero, t0]
  rw [sign_memberBorder_relSign hs h (right_mem_Icc.2 zero_le_one) hb1 hg, hend,
    eq_mul_prod_of_step hstep, h0,
    sign_memberBorder_relSign hs h (left_mem_Icc.2 zero_le_one) hf hb0]
  ring

end FarFloer.Signs

end
