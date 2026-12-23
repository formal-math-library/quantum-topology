/-
Holomorphic functions on the components of a compact surface with boundary.
-/
import Canon.Lemmas.BareCurves.HolomorphicFunctions

/-!
# Holomorphic functions on one component

A compact surface with boundary may have many components. A holomorphic function is changed to a
constant outside one of them, so that the maximum principles hold for each component.

## Main results

* `BareCurves.IsHolomorphicFunction.exists_eqOn`: the change outside a component.
* `BareCurves.eq_of_norm_eq_of_mem`: functions without zeros with boundary values on one circle.
* `BareCurves.IsHolomorphicFunction.eq_zero_of_re_im`: functions whose boundary values are real on
  one part of the boundary and imaginary on the other one.
-/

open Complex Manifold Set SkeinCount TopologicalSpace Topology
open FurtherProofs.OoguriVafa (partialDeriv)

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {f : S → ℂ}
  {p : S}

/-- A function with a derivative at `p` takes another value on the component of `p`. -/
theorem exists_ne_of_partialDeriv_ne_zero (h : partialDeriv f 1 p ≠ 0) :
    ∃ q ∈ connectedComponent p, f q ≠ f p := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  by_contra! h1
  have h2 : f =ᶠ[𝓝 p] fun _ => f p := by
    filter_upwards [isOpen_connectedComponent.mem_nhds mem_connectedComponent] using h1
  exact h ((DFunLike.congr_fun h2.mfderiv_eq _).trans (DFunLike.congr_fun mfderiv_const _))

/-- A holomorphic function on one component, continued by a constant. -/
theorem IsHolomorphicFunction.exists_eqOn (hf : IsHolomorphicFunction f) (p : S) (c : ℂ) :
    ∃ g, IsHolomorphicFunction g ∧ (∀ q ∈ connectedComponent p, g q = f q) ∧
      ∀ q ∉ connectedComponent p, g q = c := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  let g : S → ℂ := (connectedComponent p).piecewise f fun _ => c
  have hg (q) (hq : q ∈ connectedComponent p) : g q = f q := piecewise_eq_of_mem _ _ _ hq
  have hg' (q) (hq : q ∉ connectedComponent p) : g q = c := piecewise_eq_of_notMem _ _ _ hq
  have h1 (q) (hq : q ∈ connectedComponent p) : g =ᶠ[𝓝 q] f := by
    filter_upwards [isOpen_connectedComponent.mem_nhds hq] using hg
  have h2 (q) (hq : q ∉ connectedComponent p) : g =ᶠ[𝓝 q] fun _ => c := by
    filter_upwards [isClosed_connectedComponent.isOpen_compl.mem_nhds hq] using hg'
  have h3 {h : S → ℂ} {q : S} (hq : g =ᶠ[𝓝 q] h) (j) : partialDeriv g j q = partialDeriv h j q :=
    DFunLike.congr_fun hq.mfderiv_eq _
  have h4 (q : S) (j) : partialDeriv (fun _ : S => c) j q = 0 := DFunLike.congr_fun mfderiv_const _
  refine ⟨g, ⟨fun q => ?_, fun q => ?_⟩, hg, hg'⟩ <;> by_cases hq : q ∈ connectedComponent p
  · exact (hf.1 q).congr_of_eventuallyEq (h1 q hq)
  · exact contMDiffAt_const.congr_of_eventuallyEq (h2 q hq)
  · rw [h3 (h1 q hq), h3 (h1 q hq), hf.2]
  · rw [h3 (h2 q hq), h3 (h2 q hq), h4, h4, mul_zero]

variable [BorderedRiemannSurface S] [CompactSpace S]

/-- A holomorphic function without zeros on a component is constant there if along the boundary of
this component it is on one circle. -/
theorem eq_of_norm_eq_of_mem (hf : IsHolomorphicFunction f)
    (h0 : ∀ q ∈ connectedComponent p, f q ≠ 0) {c : ℝ} (hc : 0 < c)
    (hb : ∀ q ∈ connectedComponent p, q ∈ (𝓡∂ 2).boundary S → ‖f q‖ = c) :
    ∀ q ∈ connectedComponent p, f q = f p := by
  obtain ⟨g, h5, hg, hg'⟩ := hf.exists_eqOn p c
  intro q hq
  rw [← hg q hq, ← hg p mem_connectedComponent]
  refine eq_of_norm_eq h5 (fun q => ?_) (c := c) (fun q h => .inl ?_) p q hq <;>
    by_cases hq : q ∈ connectedComponent p
  · rw [hg q hq]
    exact h0 q hq
  · rw [hg' q hq]
    exact ofReal_ne_zero.2 hc.ne'
  · rw [hg q hq]
    exact hb q hq h
  · rw [hg' q hq, norm_real, Real.norm_of_nonneg hc.le]

/-- Components without boundary have no holomorphic functions but constants. -/
theorem IsHolomorphicFunction.exists_mem_boundary (hf : IsHolomorphicFunction f)
    (h : ∃ q ∈ connectedComponent p, f q ≠ f p) :
    ∃ q ∈ connectedComponent p, q ∈ (𝓡∂ 2).boundary S := by
  obtain ⟨g, hg, h1, h2⟩ := hf.exists_eqOn p 0
  obtain ⟨q, hq, hqp⟩ := h
  by_contra! h3
  refine hqp ((h1 q hq).symm.trans ((eq_of_im_eq_zero hg (fun q hq => ?_) p q hq).trans
    (h1 p mem_connectedComponent)))
  rw [h2 q fun hq' => h3 q hq' hq, zero_im]

/-- A holomorphic function is zero if along the boundary it is real or imaginary, and both occur
on each component. -/
theorem IsHolomorphicFunction.eq_zero_of_re_im (hf : IsHolomorphicFunction f)
    (hb : ∀ p ∈ (𝓡∂ 2).boundary S, (f p).im = 0 ∨ (f p).re = 0)
    (h : ∀ p, (∃ q ∈ connectedComponent p, (f q).im = 0) ∧ ∃ q ∈ connectedComponent p, (f q).re = 0)
    (p : S) : f p = 0 := by
  have h1 := eq_of_im_eq_zero (hf.mul hf) (fun p hp => by
    rcases hb p hp with h | h <;> simp [h]) p
  have h2 (q) (hq : q ∈ connectedComponent p) : f q = f p :=
    isPreconnected_connectedComponent.constant_of_mapsTo (toFinite {f p, -f p}).isDiscrete
      hf.1.continuous.continuousOn (fun q hq => mul_self_eq_mul_self_iff.1 (h1 q hq)) hq
        mem_connectedComponent
  obtain ⟨⟨q, hq, h3⟩, q', hq', h4⟩ := h p
  exact Complex.ext (h2 q' hq' ▸ h4) (h2 q hq ▸ h3)

end BareCurves

end
