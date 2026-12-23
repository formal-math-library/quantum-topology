/-
Coordinates of the target of a generic map that keep the projections: a criterion.
-/
import Canon.Geometry.Manifold.GenericMap.Singularity
import Canon.Lemmas.Analysis.Hadamard
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Charts that keep the flag of projections

* `ComplementaryLemmas.FoldGraphic.isFlagChartAt_of_pos`: a map that is smooth near a point, triangular
  for the projections `ℝ² × I → ℝ × I → I` and has positive diagonal partial derivatives there is
  a flag chart; the derivative is then invertible.
* `ComplementaryLemmas.FoldGraphic.exists_eq_mul_add_mul`: Hadamard's lemma in the plane: a smooth
  function that vanishes at the origin is a combination of the two coordinates with smooth
  coefficients.
* `ComplementaryLemmas.FoldGraphic.exists_contDiff_eventuallyEq`: a function that is smooth near a point
  agrees near it with a function that is smooth everywhere.
-/

open Set Filter
open scoped ContDiff Topology

namespace ComplementaryLemmas.FoldGraphic

open GenericMap

/-- A partial derivative is read off along the line through the point. -/
theorem fderiv_apply_eq {n : ℕ} {ψ : (Fin n → ℝ) → Fin n → ℝ} {b v : Fin n → ℝ} {i : Fin n} {m : ℝ}
    (hψ : DifferentiableAt ℝ ψ b) (h : HasDerivAt (fun s : ℝ => ψ (b + s • v) i) m 0) :
    fderiv ℝ ψ b v i = m := by
  have hl : HasDerivAt (fun s : ℝ => b + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add b
  have hψ' : HasFDerivAt ψ (fderiv ℝ ψ b) (b + (0 : ℝ) • v) := by
    simpa using hψ.hasFDerivAt
  exact ((hasDerivAt_pi.1 (hψ'.comp_hasDerivAt (0 : ℝ) hl)) i).unique h

/-- A map that is smooth near `b`, triangular for the projections `ℝ² × I → ℝ × I → I` and has
positive diagonal partial derivatives at `b` is a chart of the target at `b` that keeps these
projections and all orientations. -/
theorem isFlagChartAt_of_pos {ψ : (Fin 3 → ℝ) → Fin 3 → ℝ} {b : Fin 3 → ℝ}
    (hψ : ∀ᶠ y in 𝓝 b, ContDiffAt ℝ ∞ ψ y) (h2 : ∀ y y' : Fin 3 → ℝ, y 2 = y' 2 → ψ y 2 = ψ y' 2)
    (h1 : ∀ y y' : Fin 3 → ℝ, y 1 = y' 1 → y 2 = y' 2 → ψ y 1 = ψ y' 1)
    (hpos : ∀ i : Fin 3, 0 < fderiv ℝ ψ b (Pi.single i 1) i) : IsFlagChartAt ψ b := by
  have hd : DifferentiableAt ℝ ψ b := hψ.self_of_nhds.differentiableAt (by simp)
  -- a component that does not change along a vector has derivative zero along it
  have key : ∀ (i : Fin 3) (v : Fin 3 → ℝ), (∀ s : ℝ, ψ (b + s • v) i = ψ b i) →
      fderiv ℝ ψ b v i = 0 := by
    intro i v hv
    refine fderiv_apply_eq hd ?_
    have hc : (fun s : ℝ => ψ (b + s • v) i) = fun _ => ψ b i := funext hv
    rw [hc]
    exact hasDerivAt_const _ _
  have e20 : fderiv ℝ ψ b (Pi.single 0 1) 2 = 0 := key 2 _ fun s => h2 _ _ (by simp)
  have e21 : fderiv ℝ ψ b (Pi.single 1 1) 2 = 0 := key 2 _ fun s => h2 _ _ (by simp)
  have e10 : fderiv ℝ ψ b (Pi.single 0 1) 1 = 0 := key 1 _ fun s => h1 _ _ (by simp) (by simp)
  have hsum : ∀ v : Fin 3 → ℝ, fderiv ℝ ψ b v = v 0 • fderiv ℝ ψ b (Pi.single 0 1) +
      v 1 • fderiv ℝ ψ b (Pi.single 1 1) + v 2 • fderiv ℝ ψ b (Pi.single 2 1) := by
    intro v
    have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_add, map_smul, map_smul, map_smul]
  have hinj : Function.Injective (fderiv ℝ ψ b : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' : fderiv ℝ ψ b v = 0 := hv
    have c2 : v 2 = 0 := by
      have := congrFun (hsum v) 2
      rw [hv'] at this
      simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e20, e21, mul_zero,
        zero_add] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (hpos 2).ne'
    have c1 : v 1 = 0 := by
      have := congrFun (hsum v) 1
      rw [hv'] at this
      simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e10, c2, mul_zero,
        zero_add, zero_mul, add_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (hpos 1).ne'
    have c0 : v 0 = 0 := by
      have := congrFun (hsum v) 0
      rw [hv'] at this
      simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, c1, c2,
        zero_mul, add_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (hpos 0).ne'
    ext i; fin_cases i <;> simp [c0, c1, c2]
  refine ⟨?_, ?_, h2, h1, hpos⟩
  · exact ⟨_, hψ, fun y hy => ContDiffAt.contDiffWithinAt hy⟩
  · let e : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
      (LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv
    refine ⟨e, ?_⟩
    have he : (e : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) = fderiv ℝ ψ b := by
      ext v i; rfl
    rw [he]
    exact hd.hasFDerivAt

/-- Hadamard's lemma in the plane: a smooth function that vanishes at the origin is a combination
of the two coordinates with smooth coefficients, whose values at the origin are its partial
derivatives. -/
theorem exists_eq_mul_add_mul {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0) :
    ∃ a b : ℝ × ℝ → ℝ, ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧ (∀ q, f q = a q * q.1 + b q * q.2) ∧
      a 0 = fderiv ℝ f 0 (1, 0) ∧ b 0 = fderiv ℝ f 0 (0, 1) := by
  have hm := Hadamard.contDiff_meanFDeriv hf
  refine ⟨fun q => Hadamard.meanFDeriv f q (1, 0), fun q => Hadamard.meanFDeriv f q (0, 1),
    hm.clm_apply contDiff_const, hm.clm_apply contDiff_const, fun q => ?_, ?_, ?_⟩
  · have h := Hadamard.meanFDeriv_apply hf q
    rw [h0, sub_zero] at h
    have hq : q = q.1 • ((1 : ℝ), (0 : ℝ)) + q.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [← h]
    conv_lhs => rw [show Hadamard.meanFDeriv f q q = Hadamard.meanFDeriv f q
      (q.1 • ((1 : ℝ), (0 : ℝ)) + q.2 • ((0 : ℝ), (1 : ℝ))) from congrArg _ hq]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  · exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) (Hadamard.meanFDeriv_zero f)
  · exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) (Hadamard.meanFDeriv_zero f)

/-- A function that is smooth near a point agrees near it with a function that is smooth
everywhere. -/
theorem exists_contDiff_eventuallyEq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ f z) : ∃ g : E → F, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hf
  let χ : ContDiffBump x := ⟨ε / 3, ε / 2, by positivity, by linarith⟩
  refine ⟨fun z => χ z • f z, contDiff_iff_contDiffAt.2 fun z => ?_, ?_⟩
  · by_cases hz : dist z x < ε
    · exact χ.contDiffAt.smul (hball z hz)
    · have hz' : z ∉ tsupport χ := by
        rw [χ.tsupport_eq, Metric.mem_closedBall]
        change ¬ dist z x ≤ ε / 2
        linarith
      exact (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.1 hz').mono fun w hw => by simp [hw])
  · filter_upwards [χ.eventuallyEq_one] with z hz
    simp [hz]

end ComplementaryLemmas.FoldGraphic
