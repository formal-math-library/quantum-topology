/-
Functions to the circle that a flow turns are fibre bundles.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Dynamics.Flow
import Mathlib.Topology.FiberBundle.Trivialization

/-!
# Flow-equivariant functions to the circle are fibre bundles

If a flow turns a function to the circle at the rate `c ≠ 0`, then flowing for the time given by a
branch of the angle carries each level set to any fixed one, continuously off one point of the
circle.

## Main results

* `Export.exists_angleBranch`
* `Export.exists_trivialization_of_flow`
-/

noncomputable section

open Set Topology

namespace Export

/-- For points `v, w` of the circle and a rate `c ≠ 0` there is a total choice of time `τ u` with
`exp (c τ u) v = u`, continuous on an open set containing `w`. -/
theorem exists_angleBranch {c : ℝ} (hc : c ≠ 0) (v w : Circle) :
    ∃ (τ : Circle → ℝ) (U : Set Circle), IsOpen U ∧ w ∈ U ∧ ContinuousOn τ U ∧
      ∀ u, Circle.exp (c * τ u) * v = u := by
  let θ : ℝ := Complex.arg ((w / v : Circle) : ℂ)
  have hdiv : Continuous fun u : Circle => ((u / w : Circle) : ℂ) :=
    continuous_subtype_val.comp (continuous_id.div' continuous_const)
  refine ⟨fun u => (θ + Complex.arg ((u / w : Circle) : ℂ)) / c,
    {u | ((u / w : Circle) : ℂ) ∈ Complex.slitPlane}, ?_, ?_, ?_, fun u => ?_⟩
  · exact Complex.isOpen_slitPlane.preimage hdiv
  · simp
  · refine ContinuousOn.div_const (continuousOn_const.add ?_) c
    exact Complex.continuousOn_arg.comp hdiv.continuousOn fun _ h => h
  · rw [mul_div_cancel₀ _ hc, Circle.exp_add, Circle.exp_arg, Circle.exp_arg,
      mul_right_comm, div_mul_cancel, mul_div_cancel]

/-- A function to the circle that a flow turns at a non-zero rate is a fibre bundle whose fibre is
any of its level sets. -/
theorem exists_trivialization_of_flow {M : Type*} [TopologicalSpace M] {φ : Flow ℝ M}
    {h : C(M, Circle)} {c : ℝ} (hc : c ≠ 0)
    (hφ : ∀ t x, h (φ t x) = Circle.exp (c * t) * h x) (v w : Circle) :
    ∃ e : Bundle.Trivialization (h ⁻¹' {v} : Set M) (h : M → Circle), w ∈ e.baseSet := by
  obtain ⟨τ, U, hU, hw, hτ, hτv⟩ := exists_angleBranch hc v w
  have hfibre : ∀ x, φ (-τ (h x)) x ∈ h ⁻¹' {v} := fun x => by
    rw [mem_preimage, mem_singleton_iff, hφ, mul_neg, Circle.exp_neg]
    conv_lhs => arg 2; rw [← hτv (h x)]
    rw [inv_mul_cancel_left]
  have hbase : ∀ p : Circle × (h ⁻¹' {v} : Set M), h (φ (τ p.1) p.2) = p.1 := fun p => by
    rw [hφ, show h (p.2 : M) = v from p.2.2, hτv]
  refine ⟨{
    toFun := fun x => (h x, ⟨φ (-τ (h x)) x, hfibre x⟩)
    invFun := fun p => φ (τ p.1) p.2
    source := h ⁻¹' U
    target := U ×ˢ univ
    map_source' := fun x hx => ⟨hx, trivial⟩
    map_target' := fun p hp => by
      rw [mem_preimage, hbase]
      exact hp.1
    left_inv' := fun x _ => by
      show φ (τ (h x)) (φ (-τ (h x)) x) = x
      rw [← φ.map_add, add_neg_cancel, φ.map_zero_apply]
    right_inv' := fun p _ => by
      refine Prod.ext (hbase p) (Subtype.ext ?_)
      show φ (-τ (h (φ (τ p.1) p.2))) (φ (τ p.1) p.2) = (p.2 : M)
      rw [hbase, ← φ.map_add, neg_add_cancel, φ.map_zero_apply]
    open_source := hU.preimage h.continuous
    open_target := hU.prod isOpen_univ
    continuousOn_toFun := by
      refine h.continuous.continuousOn.prodMk (Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_)
      exact φ.cont'.comp_continuousOn
        (((hτ.comp h.continuous.continuousOn fun _ hx => hx).neg).prodMk continuousOn_id)
    continuousOn_invFun := φ.cont'.comp_continuousOn
      ((hτ.comp continuousOn_fst fun _ hp => hp.1).prodMk
        (continuous_subtype_val.comp continuous_snd).continuousOn)
    baseSet := U
    open_baseSet := hU
    source_eq := rfl
    target_eq := rfl
    proj_toFun := fun _ _ => rfl }, hw⟩

end Export
