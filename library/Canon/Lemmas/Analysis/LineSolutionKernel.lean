/-
Solution operators of linear differential equations on the line.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Analysis.LinearEquationLine
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Solution operators of linear differential equations on the line

A linear differential equation for vector functions on the line, with smooth coefficients and
leading coefficient one, is solved by an integral from a base point with a smooth kernel, and a
solution of the homogeneous equation that vanishes near a point is zero.

## Main results

* `LinearEquationLine.exists_fundamental`: the fundamental solution of a system of first order.
* `LinearEquationLine.exists_solutionOperator`: the solution operator of an equation of any order.
* `LinearEquationLine.eq_zero_of_eventuallyEq`: uniqueness.
-/

open Filter Set MeasureTheory
open scoped Topology ContDiff

noncomputable section

namespace LinearEquationLine

section FirstOrder

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The solutions of a linear system with smooth coefficients are smooth. -/
theorem contDiff_of_hasDerivAt {A G : ℝ → 𝔸} (hA : ContDiff ℝ ∞ A)
    (hG : ∀ s, HasDerivAt G (A s * G s) s) : ContDiff ℝ ∞ G := by
  refine contDiff_infty.2 fun n => ?_
  induction n with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun s => (hG s).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, show deriv G = fun s => A s * G s from
      funext fun s => (hG s).deriv]
    exact ⟨fun s => (hG s).differentiableAt, fun h => absurd h (by simp),
      (contDiff_infty.1 hA n).mul ih⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The fundamental solution** of a linear system with smooth coefficients, and its inverse. -/
theorem exists_fundamental {A : ℝ → V →L[ℝ] V} (hA : ContDiff ℝ ∞ A) :
    ∃ Φ Ψ : ℝ → V →L[ℝ] V, ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Ψ ∧ (∀ s, Φ s * Ψ s = 1) ∧
      (∀ s, HasDerivAt Φ (A s * Φ s) s) ∧ ∀ s, HasDerivAt Ψ (-(Ψ s * A s)) s := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨Φ, hΦ0, hΦ⟩ := exists_solution hA.continuous
  have hop : ContDiff ℝ ∞ fun s => MulOpposite.op (-A s) :=
    (MulOpposite.opContinuousLinearEquiv ℝ (M := V →L[ℝ] V)).contDiff.comp hA.neg
  obtain ⟨Θ, hΘ0, hΘ⟩ := exists_solution hop.continuous
  have hΨ : ∀ s, HasDerivAt (fun s => (Θ s).unop) (-((Θ s).unop * A s)) s := fun s =>
    ((MulOpposite.opContinuousLinearEquiv ℝ (M := V →L[ℝ] V)).symm.hasFDerivAt.comp_hasDerivAt
      s (hΘ s)).congr_deriv (by simp)
  have h1 : ∀ s, (Θ s).unop * Φ s = 1 := fun s => by
    have hd : ∀ s, HasDerivAt (fun s => (Θ s).unop * Φ s) 0 s := fun s =>
      ((hΨ s).mul (hΦ s)).congr_deriv (by noncomm_ring)
    rw [is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) s 0]
    simp [hΦ0, hΘ0]
  refine ⟨Φ, fun s => (Θ s).unop, contDiff_of_hasDerivAt hA hΦ,
    (MulOpposite.opContinuousLinearEquiv ℝ (M := V →L[ℝ] V)).symm.contDiff.comp
      (contDiff_of_hasDerivAt hop hΘ), fun s => ?_, hΦ, hΨ⟩
  exact ContinuousLinearMap.coe_injective (mul_eq_one_comm.1
    (congrArg (fun L : V →L[ℝ] V => (L : Module.End ℝ V)) (h1 s)))

end FirstOrder

section Equation

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {m : ℕ}

/-- The system of first order of an equation of order `m + 1` with coefficients `c k`. -/
def companion (c : Fin (m + 1) → ℝ → W →L[ℝ] W) (x : ℝ) :
    (Fin (m + 1) → W) →L[ℝ] Fin (m + 1) → W :=
  ContinuousLinearMap.pi (Fin.snoc (fun k : Fin m => ContinuousLinearMap.proj k.succ)
    (-∑ k, (c k x).comp (ContinuousLinearMap.proj k)) : Fin (m + 1) → (Fin (m + 1) → W) →L[ℝ] W)

variable {c : Fin (m + 1) → ℝ → W →L[ℝ] W}

theorem companion_castSucc (x : ℝ) (y : Fin (m + 1) → W) (k : Fin m) :
    companion c x y k.castSucc = y k.succ := by
  simp [companion]

theorem companion_last (x : ℝ) (y : Fin (m + 1) → W) :
    companion c x y (Fin.last m) = -∑ k, c k x (y k) := by
  simp [companion]

/-- The derivatives of the first component of a curve whose components are derivatives of the
components before. -/
theorem iteratedDeriv_apply_zero {Y : ℝ → Fin (m + 1) → W}
    (h : ∀ (k : Fin m) x, HasDerivAt (fun x => Y x k.castSucc) (Y x k.succ) x) (k : Fin (m + 1)) :
    iteratedDeriv k (fun x => Y x 0) = fun x => Y x k := by
  induction k using Fin.induction with
  | zero => exact iteratedDeriv_zero
  | succ k ih =>
    rw [Fin.val_succ, iteratedDeriv_succ, ← Fin.val_castSucc, ih]
    exact funext fun x => (h k x).deriv

variable [FiniteDimensional ℝ W]

theorem contDiff_companion (hc : ∀ k, ContDiff ℝ ∞ (c k)) : ContDiff ℝ ∞ (companion c) := by
  refine contDiff_clm_apply_iff.2 fun y => contDiff_pi.2 fun k => ?_
  induction k using Fin.lastCases with
  | last =>
    simp only [companion_last]
    exact (ContDiff.sum fun k _ => (hc k).clm_apply contDiff_const).neg
  | cast k =>
    simp only [companion_castSucc]
    exact contDiff_const

/-- The smooth kernel that solves an equation of order `m + 1` from every base point. -/
theorem exists_solutionKernel (hc : ∀ k, ContDiff ℝ ∞ (c k)) : ∃ K : ℝ → ℝ → W →L[ℝ] W,
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => K p.1 p.2) ∧ ∀ (x₀ : ℝ) (f : ℝ → W), Continuous f → ∀ x,
      iteratedDeriv (m + 1) (fun x => ∫ t in x₀..x, K x t (f t)) x + ∑ k : Fin (m + 1),
        c k x (iteratedDeriv k (fun x => ∫ t in x₀..x, K x t (f t)) x) = f x := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  obtain ⟨Φ, Ψ, hΦs, hΨs, h1, hΦ, hΨ⟩ := exists_fundamental (contDiff_companion hc)
  let S : W →L[ℝ] Fin (m + 1) → W := ContinuousLinearMap.single ℝ (fun _ => W) (Fin.last m)
  refine ⟨fun x t => (ContinuousLinearMap.proj 0).comp ((Φ x * Ψ t).comp S),
    contDiff_const.clm_comp (((hΦs.comp contDiff_fst).mul (hΨs.comp contDiff_snd)).clm_comp
      contDiff_const), fun x₀ f hf x => ?_⟩
  have hg : Continuous fun t => Ψ t (S (f t)) := hΨs.continuous.clm_apply (S.continuous.comp hf)
  let Y : ℝ → Fin (m + 1) → W := fun x => Φ x (∫ t in x₀..x, Ψ t (S (f t)))
  have hY : ∀ x, HasDerivAt Y (companion c x (Y x) + S (f x)) x := fun x => by
    refine ((hΦ x).clm_apply (hg.integral_hasStrictDerivAt x₀ x).hasDerivAt).congr_deriv ?_
    have h := DFunLike.congr_fun (h1 x) (S (f x))
    exact congrArg₂ _ rfl h
  have hu : (fun x => ∫ t in x₀..x, (ContinuousLinearMap.proj 0).comp ((Φ x * Ψ t).comp S) (f t)) =
      fun x => Y x 0 := funext fun x =>
    ((ContinuousLinearMap.proj 0).comp (Φ x)).intervalIntegral_comp_comm
      (hg.intervalIntegrable _ _)
  have hd := iteratedDeriv_apply_zero (Y := Y) fun k x =>
    (hasDerivAt_pi.1 (hY x) k.castSucc).congr_deriv (by simp [companion_castSucc, S])
  have hl := (hasDerivAt_pi.1 (hY x) (Fin.last m)).deriv
  rw [hu, iteratedDeriv_succ, show iteratedDeriv m (fun x => Y x 0) = fun x => Y x (Fin.last m) from
    hd (Fin.last m), hl, Finset.sum_congr rfl fun k _ => by rw [hd k]]
  simp [companion_last, S]

/-- **The solution operator** of an equation of order `m` from a base point: it is linear, takes
smooth families to smooth families, and its value at a point depends on the right side between the
base point and that point only. -/
theorem exists_solutionOperator {m : ℕ} {c : ℕ → ℝ → W →L[ℝ] W}
    (hc : ∀ k < m, ContDiff ℝ ∞ (c k)) (t₀ : ℝ) : ∃ G : (ℝ → W) → ℝ → W,
      (∀ f g, Continuous f → Continuous g → G (f + g) = G f + G g) ∧
      (∀ (a : ℝ) f, G (a • f) = a • G f) ∧
      (∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] (f : P → ℝ → W),
        ContDiff ℝ ∞ (fun q : P × ℝ => f q.1 q.2) →
          ContDiff ℝ ∞ fun q : P × ℝ => G (f q.1) q.2) ∧
      (∀ f, Continuous f → ∀ t, iteratedDeriv m (G f) t +
        ∑ k ∈ Finset.range m, c k t (iteratedDeriv k (G f) t) = f t) ∧
      ∀ f t, (∀ s ∈ uIcc t₀ t, f s = 0) → G f t = 0 := by
  cases m with
  | zero =>
    exact ⟨id, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ h => h, fun f _ t => by simp,
      fun f t h => h t right_mem_uIcc⟩
  | succ m =>
    have : CompleteSpace W := FiniteDimensional.complete ℝ W
    obtain ⟨K, hK, h⟩ := exists_solutionKernel (c := fun k : Fin (m + 1) => c k)
      fun k => hc k k.2
    have hKc : ∀ (x : ℝ) {f : ℝ → W}, Continuous f → Continuous fun t => K x t (f t) :=
      fun x f hf => (hK.continuous.comp (Continuous.prodMk_right x)).clm_apply hf
    refine ⟨fun f x => ∫ t in t₀..x, K x t (f t), fun f g hf hg => funext fun x => ?_,
      fun a f => funext fun x => ?_, fun P _ _ f hf => ?_, fun f hf t => ?_, fun f t h0 => ?_⟩
    · simp only [Pi.add_apply, map_add]
      exact intervalIntegral.integral_add ((hKc x hf).intervalIntegrable _ _)
        ((hKc x hg).intervalIntegrable _ _)
    · simp only [Pi.smul_apply, map_smul]
      exact intervalIntegral.integral_smul _ _
    · have e : (fun q : P × ℝ => ∫ t in t₀..q.2, K q.2 t (f q.1 t)) = fun q => (q.2 - t₀) •
          ∫ s in (0 : ℝ)..1, K q.2 (t₀ + (q.2 - t₀) * s) (f q.1 (t₀ + (q.2 - t₀) * s)) := by
        funext q
        rw [intervalIntegral.smul_integral_comp_add_mul (fun t => K q.2 t (f q.1 t))]
        simp
      have h1 : ContDiff ℝ ∞ fun r : (P × ℝ) × ℝ => t₀ + (r.1.2 - t₀) * r.2 := by fun_prop
      rw [e]
      refine (contDiff_snd.sub contDiff_const).smul (contDiff_intervalIntegral_of_contDiff ?_)
      exact (hK.comp ((contDiff_snd.comp contDiff_fst).prodMk h1)).clm_apply
        (hf.comp ((contDiff_fst.comp contDiff_fst).prodMk h1))
    · rw [Finset.sum_range fun k => c k t (iteratedDeriv k _ t)]
      exact h t₀ f hf t
    · refine (intervalIntegral.integral_congr fun s hs => ?_).trans intervalIntegral.integral_zero
      simp [h0 s hs]

/-- **Uniqueness**: a solution of the homogeneous equation that vanishes near a point is zero. -/
theorem eq_zero_of_eventuallyEq {m : ℕ} {c : ℕ → ℝ → W →L[ℝ] W} (hc : ∀ k < m, ContDiff ℝ ∞ (c k))
    {u : ℝ → W} (hu : ContDiff ℝ ∞ u) (h : ∀ t, iteratedDeriv m u t +
      ∑ k ∈ Finset.range m, c k t (iteratedDeriv k u t) = 0) {t₀ : ℝ} (h0 : u =ᶠ[𝓝 t₀] 0) :
    u = 0 := by
  cases m with
  | zero => exact funext fun t => by simpa using h t
  | succ m =>
  obtain ⟨Φ, Ψ, -, -, h1, -, hΨ⟩ := exists_fundamental (contDiff_companion
    (c := fun k : Fin (m + 1) => c k) fun k => hc k k.2)
  let Y : ℝ → Fin (m + 1) → W := fun x k => iteratedDeriv k u x
  have hd : ∀ (k : ℕ) x, HasDerivAt (iteratedDeriv k u) (iteratedDeriv (k + 1) u x) x :=
    fun k x => by
      rw [iteratedDeriv_succ]
      exact (hu.differentiable_iteratedDeriv k (by exact_mod_cast WithTop.coe_lt_top _)
        x).hasDerivAt
  have hY : ∀ x, HasDerivAt Y (companion (fun k : Fin (m + 1) => c k) x (Y x)) x := by
    refine fun x => hasDerivAt_pi.2 fun k => ?_
    refine (hd k x).congr_deriv ?_
    induction k using Fin.lastCases with
    | last =>
      rw [companion_last]
      refine eq_neg_of_add_eq_zero_left (Eq.trans ?_ (h x))
      rw [Finset.sum_range fun k => c k x (iteratedDeriv k u x)]
      rfl
    | cast k =>
      rw [companion_castSucc]
      rfl
  have hz : ∀ x, HasDerivAt (fun x => Ψ x (Y x)) 0 x := fun x =>
    ((hΨ x).clm_apply (hY x)).congr_deriv (by simp)
  have hY0 : Y t₀ = 0 := funext fun k => by
    have := (h0.iteratedDeriv k).eq_of_nhds
    simpa [Y] using this
  funext x
  have h2 := is_const_of_deriv_eq_zero (fun x => (hz x).differentiableAt)
    (fun x => (hz x).deriv) x t₀
  have h3 : Y x = 0 := by
    have h4 := DFunLike.congr_fun (h1 x) (Y x)
    rw [← show Φ x (Ψ x (Y x)) = Y x from h4, h2, hY0, map_zero, map_zero]
  simpa [Y] using congrFun h3 0

end Equation

end LinearEquationLine
