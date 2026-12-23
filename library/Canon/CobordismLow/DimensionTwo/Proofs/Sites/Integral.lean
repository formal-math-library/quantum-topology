import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrals of families smooth along fibres

A family of functions smooth along the fibres, with one real parameter among the others, has an
integral over that parameter which is again smooth along the fibres: derivatives along the
fibres pass under the integral.

## Main results

* `CobordismLow.DimensionTwo.hasFDerivAt_unitIntegral`
* `CobordismLow.DimensionTwo.isSmoothAlongFibres_unitIntegral_of_mem`,
  `CobordismLow.DimensionTwo.isSmoothAlongFibres_unitIntegral`
-/

open Canon.Bordism MeasureTheory Set Filter
open scoped ContDiff Topology Interval

namespace CobordismLow.DimensionTwo

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Type*} [TopologicalSpace P]

/-- The derivative along the fibre of the integral over a unit interval of parameters is the
integral of the derivatives, when the family is defined near that interval. -/
theorem hasFDerivAt_unitIntegral {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E × (P × ℝ) → G} {V : Set (E × (P × ℝ))} (hV : IsOpen V)
    (hd : ∀ q ∈ V, DifferentiableAt ℝ (fun e ↦ f (e, q.2)) q.1)
    (hf : ContinuousOn f V) (hf' : ContinuousOn (fibreDeriv f) V) (e₀ : E) (p : P)
    (hseg : ∀ u ∈ Icc (0 : ℝ) 1, (e₀, p, u) ∈ V) :
    HasFDerivAt (fun e ↦ ∫ u in (0 : ℝ)..1, f (e, p, u))
      (∫ u in (0 : ℝ)..1, fibreDeriv f (e₀, p, u)) e₀ := by
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hslice : ∀ e, (∀ u ∈ uIcc (0 : ℝ) 1, (e, p, u) ∈ V) →
      ∀ {H : Type} [NormedAddCommGroup H] {g : E × (P × ℝ) → H}, ContinuousOn g V →
      ContinuousOn (fun u ↦ g (e, p, u)) (uIcc (0 : ℝ) 1) :=
    fun e he {H} _ g hg ↦ hg.comp (by fun_prop) he
  obtain ⟨C, hC⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hslice e₀ (hI ▸ hseg) hf')
  have hev : ∀ᶠ e in 𝓝 e₀, ∀ u ∈ uIcc (0 : ℝ) 1,
      (e, p, u) ∈ V ∧ ‖fibreDeriv f (e, p, u)‖ < C + 1 := by
    refine isCompact_uIcc.eventually_forall_of_forall_eventually fun u hu ↦ ?_
    have hc : Continuous fun z : E × ℝ ↦ (z.1, p, z.2) := by fun_prop
    have hVu : (e₀, p, u) ∈ V := hseg u (hI ▸ hu)
    exact (hc.continuousAt (x := (e₀, u))).eventually_mem (hV.mem_nhds hVu) |>.and
      (((hf'.continuousAt (hV.mem_nhds hVu)).comp_of_eq
          hc.continuousAt rfl).norm.eventually_lt_const
        (lt_add_of_le_of_pos (hC u hu) one_pos))
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun e u ↦ fibreDeriv f (e, p, u)) (bound := fun _ ↦ C + 1) hev
    (hev.mono fun e he ↦ ?_) ?_ ?_
    (Eventually.of_forall fun u hu e he ↦ (he u (uIoc_subset_uIcc hu)).2.le)
    intervalIntegrable_const
    (Eventually.of_forall fun u hu e he ↦ (hd _ (he u (uIoc_subset_uIcc hu)).1).hasFDerivAt)
  · exact ((hslice e (fun u hu ↦ (he u hu).1) hf).mono uIoc_subset_uIcc).aestronglyMeasurable
      measurableSet_uIoc
  · exact (hslice e₀ (hI ▸ hseg) hf).intervalIntegrable
  · exact ((hslice e₀ (hI ▸ hseg) hf').mono uIoc_subset_uIcc).aestronglyMeasurable
      measurableSet_uIoc

/-- The integral over a unit interval of parameters of a family smooth along the fibres on an open
set is smooth along the fibres where that set has the whole interval. -/
theorem isSmoothAlongFibres_unitIntegral_of_mem {G : Type} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : E × (P × ℝ) → G} {V : Set (E × (P × ℝ))} (hV : IsOpen V)
    (hf : IsSmoothAlongFibres f V) {U : Set (E × P)} (hU : IsOpen U)
    (hseg : ∀ q ∈ U, ∀ u ∈ Icc (0 : ℝ) 1, (q.1, q.2, u) ∈ V) :
    IsSmoothAlongFibres (fun q : E × P ↦ ∫ u in (0 : ℝ)..1, f (q.1, q.2, u)) U := by
  have h₀ : ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {g : E × (P × ℝ) → H},
      ContinuousOn g V → ContinuousOn (fun q : E × P ↦ ∫ u in (0 : ℝ)..1, g (q.1, q.2, u)) U := by
    intro H _ _ g hg
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have hc : Continuous fun z : U × ℝ ↦
        g (z.1.1.1, z.1.1.2, (projIcc 0 1 zero_le_one z.2 : ℝ)) :=
      hg.comp_continuous (by fun_prop) fun z ↦ hseg _ z.1.2 _ (Subtype.prop _)
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : U) (u : ℝ) ↦ g (q.1.1, q.1.2, (projIcc 0 1 zero_le_one u : ℝ)))
      (μ := volume) hc 0 1).congr fun q ↦ ?_
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le zero_le_one] at hu
    simp [projIcc_of_mem zero_le_one hu]
  refine isSmoothAlongFibres_iff_forall.2 fun k ↦ ?_
  induction k generalizing G with
  | zero => exact (IsContDiffAlongFibres.zero_iff hU).2 (h₀ hf.continuousOn)
  | succ k ih =>
    have hd : ∀ q ∈ U, HasFDerivAt (fun e ↦ ∫ u in (0 : ℝ)..1, f (e, q.2, u))
        (∫ u in (0 : ℝ)..1, fibreDeriv f (q.1, q.2, u)) q.1 := fun q hq ↦
      hasFDerivAt_unitIntegral hV (fun r hr ↦ (hf.hasFDerivAt hr).differentiableAt)
        hf.continuousOn (hf.fibreDeriv hV).continuousOn q.1 q.2 (hseg q hq)
    refine (IsContDiffAlongFibres.succ_iff hU).2
      ⟨h₀ hf.continuousOn, fun q hq ↦ (hd q hq).differentiableAt, ?_⟩
    exact (ih (hf.fibreDeriv hV)).congr hU fun q hq ↦ (hd q hq).fderiv

/-- The integral over a unit interval of parameters of a family smooth along the fibres is smooth
along the fibres. -/
theorem isSmoothAlongFibres_unitIntegral {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E × (P × ℝ) → G} (hf : IsSmoothAlongFibres f univ) :
    IsSmoothAlongFibres (fun q : E × P ↦ ∫ u in (0 : ℝ)..1, f (q.1, q.2, u)) univ :=
  isSmoothAlongFibres_unitIntegral_of_mem isOpen_univ hf isOpen_univ fun _ _ _ _ ↦ mem_univ _

end CobordismLow.DimensionTwo
