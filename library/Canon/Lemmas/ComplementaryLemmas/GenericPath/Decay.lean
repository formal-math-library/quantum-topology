import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Functions that tend to zero with their derivatives of low order alone

On `[0, 1]` the functions `exp(-(n + 1)s) / (n + 1)^m` tend uniformly to zero for `n → ∞`, and so do
their derivatives of order less than `m`; the derivative of order `m` has the value `(-1)^m` at `0`
for every `n`.  Their multiples of a fixed vector, as functions on `[0, 1] × E`, tell the `C^m`
topology from the coarser ones.

## Main results

* `ComplementaryLemmas.GenericPath.iteratedFDerivWithin_fst_smul_apply`: the derivatives of a function of
  `s` on `[0, 1] × E`.
* `ComplementaryLemmas.GenericPath.iteratedDeriv_decay`: the derivatives of the functions above.
-/

open scoped ContDiff

namespace ComplementaryLemmas.GenericPath

section Cylinder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (v : F) {p : ℝ × E}
  (hp : p.1 ∈ Set.Icc (0 : ℝ) 1) (k : ℕ)

include hg hp

/-- The derivatives on `[0, 1] × E` of a function of the first variable alone. -/
theorem iteratedFDerivWithin_fst_smul_apply (u : Fin k → ℝ × E) :
    iteratedFDerivWithin ℝ k (fun q : ℝ × E => g q.1 • v) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) p u =
      (∏ i, (u i).1) • iteratedDeriv k g p.1 • v := by
  have hs := uniqueDiffOn_Icc (zero_lt_one (α := ℝ))
  have hk : ((k : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have h := (ContinuousLinearMap.fst ℝ ℝ E).iteratedFDerivWithin_comp_right (n := ∞)
    (f := fun s => g s • v) (hg.smul contDiff_const).contDiffOn hs
    (by simpa [Set.prod_univ] using hs.prod (uniqueDiffOn_univ (𝕜 := ℝ) (E := E)))
    (x := p) hp hk
  rw [Set.prod_univ]
  refine (congrArg (fun T => T u) h).trans ?_
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine iteratedFDerivWithin_apply_eq_iteratedDerivWithin_mul_prod.trans ?_
  have hg' : ContDiffAt ℝ k g p.1 := hg.contDiffAt.of_le hk
  refine congrArg ((∏ i, (u i).1) • ·) ((iteratedDerivWithin_smul_const hp hs
    hg'.contDiffWithinAt v).trans ?_)
  rw [iteratedDerivWithin_eq_iteratedDeriv hs hg' hp]

/-- Their norms are at most those of the derivatives of the function. -/
theorem norm_iteratedFDerivWithin_fst_smul_le :
    ‖iteratedFDerivWithin ℝ k (fun q : ℝ × E => g q.1 • v) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) p‖ ≤
      |iteratedDeriv k g p.1| * ‖v‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun u => ?_
  rw [iteratedFDerivWithin_fst_smul_apply hg v hp, norm_smul, norm_smul, norm_prod, mul_comm]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    fun i _ => norm_fst_le (u i)) (by positivity)

end Cylinder

/-- The function `exp(-(n + 1)s) / (n + 1)^m`. -/
noncomputable def decay (m n : ℕ) (s : ℝ) : ℝ :=
  (((n : ℝ) + 1) ^ m)⁻¹ * Real.exp (-(n + 1) * s)

theorem contDiff_decay (m n : ℕ) : ContDiff ℝ ∞ (decay m n) :=
  contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

/-- Each derivative is a multiple of the function. -/
theorem iteratedDeriv_decay (m n k : ℕ) (s : ℝ) :
    iteratedDeriv k (decay m n) s = (-(n + 1)) ^ k * decay m n s := by
  unfold decay
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul]
  ring

/-- The derivatives of order less than `m` tend uniformly to zero on the half-line. -/
theorem abs_iteratedDeriv_decay_le {m k : ℕ} (hk : k < m) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    |iteratedDeriv k (decay m n) s| ≤ 1 / (n + 1) := by
  have hn : (1 : ℝ) ≤ n + 1 := by simp
  have h : Real.exp (-(n + 1) * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rw [iteratedDeriv_decay, decay, abs_mul, abs_pow, abs_neg, abs_of_pos (by positivity), abs_mul,
    abs_of_pos (by positivity), Real.abs_exp, ← mul_assoc]
  refine (mul_le_of_le_one_right (by positivity) h).trans ?_
  rw [pow_add, pow_add, pow_one, mul_inv, mul_inv, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul, one_div]
  exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hn))

/-- The derivative of order `m` has absolute value one at `0`. -/
theorem iteratedDeriv_decay_zero (m n : ℕ) : iteratedDeriv m (decay m n) 0 = (-1) ^ m := by
  have hn : ((n : ℝ) + 1) ^ m ≠ 0 := by positivity
  rw [iteratedDeriv_decay, decay, mul_zero, Real.exp_zero, mul_one, neg_pow, mul_assoc,
    mul_inv_cancel₀ hn, mul_one]

end ComplementaryLemmas.GenericPath
