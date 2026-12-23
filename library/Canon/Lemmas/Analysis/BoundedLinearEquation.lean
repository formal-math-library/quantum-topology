/-
Global solutions of linear differential equations with bounded continuous coefficients.
-/
import Canon.Lemmas.Analysis.LipschitzFlow
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Ring.Basic

/-!
# The equation `h' = h a` with bounded continuous coefficients

In a finite-dimensional normed algebra the equation `h' = h * a t` with bounded continuous
coefficients has exactly one solution on the whole line with a given initial value.  The field
`x ↦ x * a t` is cut off outside the ball that Grönwall's inequality allows on `[-n, n]`.

## Main result

* `BoundedLinearEquation.existsUnique_solution`.
-/

open Set Filter Topology
open scoped NNReal ContDiff

noncomputable section

namespace BoundedLinearEquation

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- A curve whose velocity is at most `M` times its norm grows at most exponentially. -/
theorem norm_le {f f' : ℝ → A} {M : ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hb : ∀ t, ‖f' t‖ ≤ M * ‖f t‖) (t : ℝ) : ‖f t‖ ≤ ‖f 0‖ * Real.exp (M * |t|) := by
  have key : ∀ (g g' : ℝ → A), (∀ t, HasDerivAt g (g' t) t) → (∀ t, ‖g' t‖ ≤ M * ‖g t‖) →
      ∀ t : ℝ, 0 ≤ t → ‖g t‖ ≤ ‖g 0‖ * Real.exp (M * t) := fun g g' hg hgb t ht => by
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := g) (f' := g') (δ := ‖g 0‖)
      (K := M) (ε := 0) (a := 0) (b := t) (fun s _ => (hg s).continuousAt.continuousWithinAt)
      (fun s _ => (hg s).hasDerivWithinAt) le_rfl (fun s _ => by simpa using hgb s) t
      ⟨ht, le_rfl⟩
    simpa [gronwallBound_ε0] using h
  rcases le_total 0 t with h | h
  · simpa [abs_of_nonneg h] using key f f' hf hb t h
  · have h' := key (fun s => f (-s)) (fun s => -f' (-s))
      (fun s => by simpa [Function.comp_def] using (hf (-s)).scomp s (hasDerivAt_neg s))
      (fun s => by simpa using hb (-s)) (-t) (neg_nonneg.2 h)
    simpa [abs_of_nonpos h] using h'

omit [NormedAlgebra ℝ A] in
/-- The field `x ↦ x * a` is Lipschitz with constant any bound of `‖a‖`. -/
theorem lipschitzWith_mul_right {a : A} {M : ℝ≥0} (ha : ‖a‖ ≤ M) :
    LipschitzWith M fun x : A => x * a :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← sub_mul, mul_comm (M : ℝ)]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _))

variable [FiniteDimensional ℝ A]

/-- A solution on `[-n, n]`, defined on the whole line. -/
theorem exists_solution_Icc {a : ℝ → A} (hc : Continuous a) {M : ℝ≥0} (hM : ∀ t, ‖a t‖ ≤ M)
    (h₀ : A) (n : ℕ) : ∃ h : ℝ → A, h 0 = h₀ ∧ Continuous h ∧
      ∀ t : ℝ, |t| ≤ n → HasDerivAt h (h t * a t) t := by
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  set R : ℝ := ‖h₀‖ * Real.exp (M * n) + 1
  have hR : 0 < R := by positivity
  let b : ContDiffBump (0 : A) := ⟨R, R + 1, hR, lt_add_one R⟩
  have hg : ContDiff ℝ ∞ fun x : A => b x • x := b.contDiff.smul contDiff_id
  obtain ⟨L, hL⟩ := hg.lipschitzWith_of_hasCompactSupport b.hasCompactSupport.smul_right (by simp)
  obtain ⟨C, hC⟩ := hg.continuous.norm.bounded_above_of_compact_support
    b.hasCompactSupport.smul_right.norm
  obtain ⟨h, h0, hd⟩ := LipschitzFlow.exists_isSol (v := fun t x => (b x • x) * a t)
    (K := M * L) (C := C.toNNReal * M)
    (fun t => (lipschitzWith_mul_right (hM t)).comp hL)
    (fun x => continuous_const.mul hc)
    (fun t x => (norm_mul_le _ _).trans (by
      rw [NNReal.coe_mul]
      exact mul_le_mul ((le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans
        ((hC x).trans (Real.le_coe_toNNReal C)))) (hM t) (norm_nonneg _) (NNReal.coe_nonneg _)))
    0 h₀
  refine ⟨h, h0, hd.continuous, fun t ht => ?_⟩
  have hbd := norm_le hd (M := M) (fun s => (norm_mul_le _ _).trans (by
    rw [mul_comm (M : ℝ)]
    refine mul_le_mul ?_ (hM s) (norm_nonneg _) (norm_nonneg _)
    rw [norm_smul, Real.norm_of_nonneg b.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) b.le_one)) t
  rw [h0] at hbd
  have hone : b (h t) = 1 := by
    refine b.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff]
    refine hbd.trans (le_trans ?_ (lt_add_one _).le)
    gcongr
  exact (hd t).congr_deriv (by simp only [hone, one_smul])

/-- The equation `h' = h * a t` with bounded continuous coefficients has exactly one solution on
the whole line with a given initial value. -/
theorem existsUnique_solution {a : ℝ → A} (hc : Continuous a) {M : ℝ≥0} (hM : ∀ t, ‖a t‖ ≤ M)
    (h₀ : A) : ∃! h : ℝ → A, h 0 = h₀ ∧ ∀ t, HasDerivAt h (h t * a t) t := by
  choose h h0 hcont hd using exists_solution_Icc hc hM h₀
  have hag : ∀ {m n : ℕ}, m ≤ n → EqOn (h n) (h m)
      (Icc (-(m : ℝ)) m) := fun {m n} hmn => by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · intro t ht
      have : t = 0 := le_antisymm (by simpa using ht.2) (by simpa using ht.1)
      rw [this, h0, h0]
    · refine ODE_solution_unique_of_mem_Icc
        (v := fun t x => x * a t) (s := fun _ => univ) (t₀ := 0) (K := M)
        (fun t _ => (lipschitzWith_mul_right (hM t)).lipschitzOnWith) ?_
        (hcont n).continuousOn (fun t ht => hd n t ?_) (fun _ _ => trivial)
        (hcont m).continuousOn (fun t ht => hd m t ?_) (fun _ _ => trivial) (by rw [h0, h0])
      · simp [hm]
      · exact (abs_le.2 ⟨ht.1.le, ht.2.le⟩).trans (Nat.cast_le.2 hmn)
      · exact abs_le.2 ⟨ht.1.le, ht.2.le⟩
  let N : ℝ → ℕ := fun t => ⌈|t|⌉₊ + 1
  have hN : ∀ t, |t| < N t := fun t => by
    have := Nat.le_ceil |t|
    simp only [N, Nat.cast_add, Nat.cast_one]
    linarith
  have hag' : ∀ {m n : ℕ}, m ≤ n → ∀ t : ℝ, |t| ≤ m → h n t = h m t := fun {m n} hmn t ht =>
    hag hmn (abs_le.1 ht)
  have hH : ∀ t, HasDerivAt (fun u => h (N u) u) (h (N t) t * a t) t := fun t => by
    refine (hd _ t (hN t).le).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Iio.preimage continuous_abs).mem_nhds (hN t)] with u hu
    rcases le_total (N u) (N t) with hle | hle
    · exact (hag' hle u (hN u).le).symm
    · exact hag' hle u (le_of_lt hu)
  refine ⟨fun u => h (N u) u, ⟨h0 _, hH⟩, fun g hg => ?_⟩
  exact LipschitzFlow.IsSol.eq_of_eq (v := fun t x => x * a t)
    (fun t => lipschitzWith_mul_right (hM t)) hg.2 hH (s := 0) (hg.1.trans (h0 _).symm)

end BoundedLinearEquation
