/-
Bounded solutions of scalar equations on the line.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.ScalarGreen
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Bounded solutions of scalar equations

The equation `θ' + c θ = ψ t θ` has a small solution on the whole line if `ψ t` is Lipschitz with a
constant less than `c` and small at zero.

## Main results

* `SemilinearFlow.exists_hasDerivAt_scalar_of_le`: a solution in an interval.
* `SemilinearFlow.exists_hasDerivAt_scalar`: a small solution.
* `SemilinearFlow.exists_hasDerivAt_linear`: linear equations with a positive coefficient.
-/

open MeasureTheory Set
open FarTopology.InstantonClosed.Cylinder
open scoped BoundedContinuousFunction

namespace SemilinearFlow

/-- **A bounded solution of a scalar equation** which keeps an interval. -/
theorem exists_hasDerivAt_scalar_of_le {ψ : ℝ → ℝ → ℝ} (hψ : Continuous fun p : ℝ × ℝ => ψ p.1 p.2)
    {a c η : ℝ} (ha : 0 < a) (hac : a ≤ c) (hη : 0 ≤ η)
    (hlip : ∀ t, ∀ s ∈ Icc (-η) η, ∀ s' ∈ Icc (-η) η, |ψ t s - ψ t s'| ≤ (c - a) * |s - s'|)
    (h0 : ∀ t, ∀ s ∈ Icc (-η) η, |ψ t s| ≤ c * η) :
    ∃ θ : ℝ → ℝ, (∀ t, |θ t| ≤ η) ∧ ∀ t, HasDerivAt θ (ψ t (θ t) - c * θ t) t := by
  have hc : 0 < c := ha.trans_le hac
  have hmem0 : (0 : ℝ) ∈ Icc (-η) η := ⟨neg_nonpos.2 hη, hη⟩
  have hcont (θ : ℝ →ᵇ Icc (-η) η) : Continuous fun t => ψ t (θ t) :=
    hψ.comp (continuous_id.prodMk (continuous_subtype_val.comp θ.continuous))
  have hb (θ : ℝ →ᵇ Icc (-η) η) (t : ℝ) : |ψ t (θ t)| ≤ c * η := h0 t _ (θ t).2
  let T (θ : ℝ →ᵇ Icc (-η) η) : ℝ →ᵇ Icc (-η) η :=
    .mkOfBound ⟨fun t => ⟨greenPos c (fun t => ψ t (θ t)) t, abs_le.1 (by
      simpa [mul_div_cancel_left₀ _ hc.ne'] using abs_greenPos_le hc (hb θ) t)⟩,
      (continuous_greenPos hc (hcont θ) (hb θ)).subtype_mk _⟩ (η - -η) fun s t =>
        Real.dist_le_of_mem_Icc (Subtype.prop _) (Subtype.prop _)
  have hca : 0 ≤ (c - a) / c := div_nonneg (sub_nonneg.2 hac) hc.le
  have hT : ContractingWith (Real.toNNReal ((c - a) / c)) T := by
    refine ⟨Real.toNNReal_lt_one.2 ((div_lt_one hc).2 (by linarith)),
      .of_dist_le_mul fun θ θ' => ?_⟩
    rw [Real.coe_toNNReal _ hca]
    refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun t => ?_
    show |greenPos c (fun t => ψ t (θ t)) t - greenPos c (fun t => ψ t (θ' t)) t| ≤ _
    have h1 : greenPos c (fun t => ψ t (θ t)) t - greenPos c (fun t => ψ t (θ' t)) t =
        greenPos c (fun t => ψ t (θ t) - ψ t (θ' t)) t := by
      simp only [greenPos, mul_sub]
      exact (integral_sub (integrableOn_kernel hc (hcont θ) (hb θ) t)
        (integrableOn_kernel hc (hcont θ') (hb θ') t)).symm
    rw [h1, div_mul_eq_mul_div]
    refine abs_greenPos_le hc (fun s => (hlip s _ (θ s).2 _ (θ' s).2).trans ?_) t
    exact mul_le_mul_of_nonneg_left
      (BoundedContinuousFunction.dist_coe_le_dist (f := θ) (g := θ') s) (sub_nonneg.2 hac)
  have : Nonempty (ℝ →ᵇ Icc (-η) η) := ⟨.const ℝ ⟨0, hmem0⟩⟩
  set θ := hT.fixedPoint
  have hθ (t : ℝ) : greenPos c (fun t => ψ t (θ t)) t = θ t :=
    congrArg (fun u : ℝ →ᵇ Icc (-η) η => (u t : ℝ)) hT.fixedPoint_isFixedPt
  refine ⟨fun t => θ t, fun t => abs_le.2 (θ t).2, fun t => ?_⟩
  have h := hasDerivAt_greenPos hc (hcont θ) (hb θ) t
  simpa only [funext hθ, hθ] using h

/-- **A bounded solution of a scalar equation** which is small at zero. -/
theorem exists_hasDerivAt_scalar {ψ : ℝ → ℝ → ℝ} (hψ : Continuous fun p : ℝ × ℝ => ψ p.1 p.2)
    {a c η : ℝ} (ha : 0 < a) (hac : a ≤ c) (hη : 0 ≤ η)
    (hlip : ∀ t, ∀ s ∈ Icc (-η) η, ∀ s' ∈ Icc (-η) η, |ψ t s - ψ t s'| ≤ (c - a) * |s - s'|)
    (h0 : ∀ t, |ψ t 0| ≤ a * η) :
    ∃ θ : ℝ → ℝ, (∀ t, |θ t| ≤ η) ∧ ∀ t, HasDerivAt θ (ψ t (θ t) - c * θ t) t := by
  refine exists_hasDerivAt_scalar_of_le hψ ha hac hη hlip fun t s hs => ?_
  have h1 := hlip t s hs 0 ⟨neg_nonpos.2 hη, hη⟩
  rw [sub_zero] at h1
  have h3 := mul_le_mul_of_nonneg_left (abs_le.2 hs) (sub_nonneg.2 hac)
  have h4 := abs_sub_abs_le_abs_sub (ψ t s) (ψ t 0)
  linarith [h0 t]

/-- **Linear equations** with a positive coefficient have bounded solutions. -/
theorem exists_hasDerivAt_linear {A r : ℝ → ℝ} (hA : Continuous A) (hr : Continuous r)
    {a c C : ℝ} (ha : 0 < a) (haA : ∀ t, a ≤ A t) (hAc : ∀ t, A t ≤ c) (hC : ∀ t, |r t| ≤ C) :
    ∃ θ : ℝ → ℝ, (∀ t, |θ t| ≤ C / a) ∧ ∀ t, HasDerivAt θ (r t - A t * θ t) t := by
  obtain ⟨θ, h1, h2⟩ := exists_hasDerivAt_scalar (ψ := fun t s => (c - A t) * s + r t)
    (by fun_prop) (η := C / a) ha ((haA 0).trans (hAc 0))
    (div_nonneg ((abs_nonneg _).trans (hC 0)) ha.le) (fun t s _ s' _ => by
      rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.2 (hAc t))]
      exact mul_le_mul_of_nonneg_right (by linarith [haA t]) (abs_nonneg _)) fun t => by
      rw [mul_zero, zero_add, mul_div_cancel₀ _ ha.ne']
      exact hC t
  exact ⟨θ, h1, fun t => (h2 t).congr_deriv (by ring)⟩

end SemilinearFlow
