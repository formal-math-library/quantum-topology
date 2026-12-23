/-
Means and derivatives of vector-valued Sobolev functions on the circle.
-/
import Canon.Lemmas.Analysis.SobolevCircle.ValuedRegularity
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Means and primitives

A function of class `H^(s-1)` is in
exactly one way the derivative of a function of class `H^s` with prescribed value at zero, minus a
constant.

## Main results

* `SobolevCircle.Vec.exists_derivEquiv`: the isomorphism.
-/

open Filter Function Topology Module
open scoped ContDiff

noncomputable section

namespace SobolevCircle.Vec

variable {T : ℝ} [hT : Fact (0 < T)] {s : ℝ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The derivative as an isomorphism.** -/
theorem exists_derivEquiv (hs : 1 / 2 < s) :
    ∃ J : (Vec V s × V) ≃L[ℝ] (Vec V (s - 1) × V),
      ∀ p, J p = (deriv T p.1 - const T p.2, vals hs p.1 (0 : AddCircle T)) := by
  let p₁ : (Vec V s × V) →L[ℝ] Vec V s := ContinuousLinearMap.fst ℝ (Vec V s) V
  let p₂ : (Vec V s × V) →L[ℝ] V := ContinuousLinearMap.snd ℝ (Vec V s) V
  let L : (Vec V s × V) →L[ℝ] (Vec V (s - 1) × V) :=
    ContinuousLinearMap.prod ((deriv T).comp p₁ - (const T).comp p₂)
      ((ContinuousMap.evalCLM ℝ (0 : AddCircle T)).comp ((vals hs).comp p₁))
  have hL : ∀ p, L p = (deriv T p.1 - const T p.2, vals hs p.1 (0 : AddCircle T)) := fun p => rfl
  have hs1 : |s - 1| ≤ s := abs_le.2 ⟨by linarith, by linarith⟩
  have hinj : ∀ p, L p = 0 → p = 0 := fun ⟨w, v⟩ h => by
    rw [hL, Prod.mk_eq_zero, sub_eq_zero] at h
    have hv : v = 0 := (coordEquiv V).injective (funext fun i => by
      have h' := congrArg (fun c : Space (s - 1) => Space.coeff c 0) (congrFun h.1 i)
      simpa [const, Space.coeff_constCLM] using h'.symm)
    subst hv
    have hw := eq_const_of_deriv_eq_zero T hs w (by simpa using h.1)
    rw [h.2, map_zero] at hw
    simp [hw]
  have hsurj : ∀ q, ∃ p, L p = q := fun ⟨c, v⟩ => by
    let m : V := (coordEquiv V).symm fun i => -Space.constCoeff (c i)
    let w₀ : Vec V s := fun i => Space.primitive T (c i)
    refine ⟨(w₀ + const T (v - vals hs w₀ (0 : AddCircle T)), m), ?_⟩
    rw [hL, map_add, deriv_const T hs hs1, add_zero]
    refine Prod.ext (funext fun i => Space.coeff_injective (funext fun n => ?_)) ?_
    · simp only [Pi.sub_apply, deriv_apply, Space.coeff_sub, w₀, Space.coeff_deriv_primitive]
      simp only [const, m, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.proj_apply, Space.coeff_constCLM]
      split_ifs with hn
      · subst hn
        simp [Space.ofReal_constCoeff]
      · simp
    · simp
  refine ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot'.2 hinj)
    (LinearMap.range_eq_top.2 hsurj), fun p => hL p⟩

end SobolevCircle.Vec
