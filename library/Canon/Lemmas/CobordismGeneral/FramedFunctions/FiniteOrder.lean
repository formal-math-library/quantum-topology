import Canon.Lemmas.CobordismLow.Generic.AffineFamily
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Finite order along a vector in a family

Let a family of functions on a finite-dimensional space be smooth along the space and let a vector
`v` be given with a coordinate `φ` in which it has value one.  Polynomials in `φ` of degree at most
`r`, with small coefficients depending on the parameter and zero over the boundary of the simplex
of parameters, can be added so that afterwards at every point of a compact set some derivative of
order at most `r` along `v` is not zero, once `r` exceeds the dimensions of the space and of the
simplex and this holds over the boundary.

## Main results

* `CobordismGeneral.FramedFunctions.iteratedDeriv_line`: derivatives along a line.
* `CobordismGeneral.FramedFunctions.exists_finiteOrder`: finite order after a small change.
-/

open Set Filter Topology Module Polynomial
open scoped ContDiff

noncomputable section

namespace CobordismGeneral.FramedFunctions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivatives of a function along a line are its iterated derivative on the direction. -/
theorem iteratedDeriv_line (v : E) {g : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hg : ∀ y ∈ U, ContDiffAt ℝ ∞ g y) :
    ∀ (i : ℕ) {x : E} {s : ℝ}, x + s • v ∈ U →
      iteratedDeriv i (fun u => g (x + u • v)) s = iteratedFDeriv ℝ i g (x + s • v) fun _ => v
  | 0, x, s, _ => by simp
  | i + 1, x, s, h => by
    have he : iteratedDeriv i (fun u => g (x + u • v)) =ᶠ[𝓝 s]
        fun u => iteratedFDeriv ℝ i g (x + u • v) fun _ => v :=
      ((hU.preimage (by fun_prop : Continuous fun u : ℝ => x + u • v)).eventually_mem h).mono
        fun u hu => iteratedDeriv_line v hU hg i hu
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ i g) (x + s • v) :=
      ((hg _ h).iteratedFDeriv_right (m := 1) (i := i) (mod_cast le_top)).differentiableAt
        one_ne_zero
    have hline : HasDerivAt (fun u : ℝ => x + u • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add x
    have := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => E) ℝ fun _ => v).hasFDerivAt
      |>.comp_hasDerivAt s (hd.hasFDerivAt.comp_hasDerivAt s hline)
    rw [iteratedDeriv_succ, he.deriv_eq]
    refine this.deriv.trans ?_
    rw [iteratedFDeriv_succ_apply_left]
    rfl

/-- The derivatives of a polynomial function are those of the polynomial. -/
theorem iteratedDeriv_eval (p : ℝ[X]) : ∀ i : ℕ,
    iteratedDeriv i (fun x => p.eval x) = fun x => (derivative^[i] p).eval x
  | 0 => by simp
  | i + 1 => by
    rw [iteratedDeriv_succ, iteratedDeriv_eval p i]
    funext x
    rw [Polynomial.deriv, Function.iterate_succ_apply']

/-- Polynomials of degree at most `r` have any derivatives of order at most `r` at a point. -/
theorem exists_coeff_iterate_derivative_eval_eq (r : ℕ) (a : ℝ) (w : Fin (r + 1) → ℝ) :
    ∃ c : Fin (r + 1) → ℝ, ∀ i : Fin (r + 1),
      ∑ j, c j * (derivative^[(i : ℕ)] ((X : ℝ[X]) ^ (j : ℕ))).eval a = w i := by
  let p : ℝ[X] := ∑ k : Fin (r + 1), C (w k / Nat.factorial k) * (X - C a) ^ (k : ℕ)
  have hp : p.natDegree < r + 1 := Nat.lt_succ_of_le <| natDegree_sum_le_of_forall_le _ _
    fun k _ => (natDegree_C_mul_le _ _).trans <| natDegree_pow_le.trans <| by
      simpa [natDegree_X_sub_C] using Nat.le_of_lt_succ k.2
  refine ⟨fun j => p.coeff j, fun i => ?_⟩
  have hexp : p = ∑ j : Fin (r + 1), C (p.coeff j) * X ^ (j : ℕ) := by
    rw [Fin.sum_univ_eq_sum_range fun j => C (p.coeff j) * X ^ j]
    exact p.as_sum_range_C_mul_X_pow' hp
  trans (derivative^[(i : ℕ)] p).eval a
  · conv_rhs => rw [hexp]
    simp [iterate_derivative_sum, iterate_derivative_C_mul, eval_finsetSum]
  · simp only [p, iterate_derivative_sum, eval_finsetSum, iterate_derivative_C_mul, eval_mul,
      eval_C]
    rw [Finset.sum_eq_single i]
    · rw [iterate_derivative_X_sub_pow_self]
      simp [Nat.factorial_ne_zero]
    · intro k _ hk
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with h | h
      · simp [iterate_derivative_X_sub_pow, Nat.descFactorial_of_lt h]
      · simp [iterate_derivative_X_sub_pow, (Nat.sub_pos_of_lt h).ne']
    · simp

variable [FiniteDimensional ℝ E]

/-- **Finite order along a vector.** A family smooth along the space gets, by adding a polynomial
in a coordinate of the vector with small coefficients, zero over the boundary of the simplex of
parameters, some derivative of order at most `r` along the vector different from zero at every
point of a compact set, when `r` is at least one more than the dimensions and this holds over the
boundary. -/
theorem exists_finiteOrder {l r : ℕ} {f : E × stdSimplex ℝ (Fin (l + 1)) → ℝ}
    {U : Set (E × stdSimplex ℝ (Fin (l + 1)))} (hU : IsOpen U)
    (hf : ∀ q ∈ U, ContDiffAt ℝ ∞ (fun e => f (e, q.2)) q.1)
    (hfc : ∀ i : ℕ, ContinuousOn (fun q : E × stdSimplex ℝ (Fin (l + 1)) =>
      iteratedFDeriv ℝ i (fun e => f (e, q.2)) q.1) U)
    {C : Set (E × stdSimplex ℝ (Fin (l + 1)))} (hC : IsCompact C) (hCU : C ⊆ U) {v : E}
    {φ : E →L[ℝ] ℝ} (hφ : φ v = 1) (hr : finrank ℝ E + l < r) {ε : ℝ} (hε : 0 < ε)
    (hbd : ∀ q ∈ C, (∃ j, q.2 j = 0) →
      ∃ i ≤ r, iteratedFDeriv ℝ i (fun e => f (e, q.2)) q.1 (fun _ => v) ≠ 0) :
    ∃ c : C(stdSimplex ℝ (Fin (l + 1)), Fin (r + 1) → ℝ),
      (∀ s, (∃ j, s j = 0) → c s = 0) ∧ (∀ s, ‖c s‖ < ε) ∧
      ∀ q ∈ C, ∃ i ≤ r, iteratedFDeriv ℝ i
        (fun e => f (e, q.2) + ∑ j, c q.2 j * φ e ^ (j : ℕ)) q.1 (fun _ => v) ≠ 0 := by
  let d : E × stdSimplex ℝ (Fin (l + 1)) → Fin (r + 1) → ℝ := fun q i =>
    iteratedFDeriv ℝ i (fun e => f (e, q.2)) q.1 fun _ => v
  let M : E → (Fin (r + 1) → ℝ) →L[ℝ] Fin (r + 1) → ℝ := fun e => ∑ j,
    ContinuousLinearMap.smulRightL ℝ (Fin (r + 1) → ℝ) (Fin (r + 1) → ℝ)
      (ContinuousLinearMap.proj j) fun i => (derivative^[(i : ℕ)] ((X : ℝ[X]) ^ (j : ℕ))).eval (φ e)
  have hM : ∀ e (c : Fin (r + 1) → ℝ) i, M e c i =
      ∑ j, c j * (derivative^[(i : ℕ)] ((X : ℝ[X]) ^ (j : ℕ))).eval (φ e) := by simp [M]
  have hMd : ContDiff ℝ 1 M := ContDiff.sum fun j _ => (ContinuousLinearMap.contDiff _).comp <|
    contDiff_pi.2 fun i => by
      simpa [Polynomial.coe_aeval_eq_eval, Function.comp_def] using
        ((derivative^[(i : ℕ)] ((X : ℝ[X]) ^ (j : ℕ))).contDiff_aeval 1).comp φ.contDiff
  obtain ⟨c, hc0, hc, hcC⟩ := CobordismLow.exists_forall_add_apply_ne_zero
    (d := d) (L := fun q => M q.1) hU
    (continuousOn_pi.2 fun i => (continuous_eval_const fun _ => v).comp_continuousOn (hfc i))
    (hMd.continuous.comp continuous_fst).continuousOn
    (fun q hq => contDiffAt_pi.2 fun i =>
      ContDiffAt.continuousLinearMap_comp
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i : ℕ) => E) ℝ fun _ => v)
        ((hf q hq).iteratedFDeriv_right (m := 1) (i := (i : ℕ)) (mod_cast le_top)))
    (fun q _ => hMd.contDiffAt) hC hCU
    (fun q _ w => (exists_coeff_iterate_derivative_eval_eq r (φ q.1) w).imp
      fun c hc => funext fun i => (hM q.1 c i).trans (hc i))
    (by simp; omega) hε fun q hq hs h0 => by
      obtain ⟨i, hi, hne⟩ := hbd q hq hs
      exact hne (congrFun h0 ⟨i, by omega⟩)
  refine ⟨c, hc0, hc, fun q hq => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (hcC q hq)
  let g : E → ℝ := fun e => ∑ j, c q.2 j * φ e ^ (j : ℕ)
  have hg : ContDiff ℝ ∞ g := ContDiff.sum fun j _ => contDiff_const.mul (φ.contDiff.pow _)
  let p : ℝ[X] := (∑ j : Fin (r + 1), Polynomial.C (c q.2 j) * X ^ (j : ℕ)).comp
    (X + Polynomial.C (φ q.1))
  have hline : (fun u => g (q.1 + u • v)) = fun u => p.eval u := by
    funext u
    simp [g, p, hφ, eval_finsetSum, add_comm]
  have hsum : iteratedFDeriv ℝ (i : ℕ) g q.1 (fun _ => v) =
      ∑ j, c q.2 j * (derivative^[(i : ℕ)] ((X : ℝ[X]) ^ (j : ℕ))).eval (φ q.1) := by
    have h := iteratedDeriv_line v isOpen_univ (fun y _ => hg.contDiffAt) i (x := q.1) (s := 0)
      (mem_univ _)
    rw [zero_smul, add_zero, hline, iteratedDeriv_eval] at h
    rw [← h]
    simp [p, iterate_derivative_sum, iterate_derivative_C_mul, iterate_derivative_X_add_pow,
      iterate_derivative_X_pow_eq_natCast_mul, eval_finsetSum]
  refine ⟨i, Nat.le_of_lt_succ i.2, fun h0 => hi ?_⟩
  rw [fun_iteratedFDeriv_add_apply ((hf q (hCU hq)).of_le (mod_cast le_top))
    (hg.contDiffAt.of_le (mod_cast le_top))] at h0
  rw [Pi.add_apply, hM, ← hsum]
  exact h0

end CobordismGeneral.FramedFunctions
