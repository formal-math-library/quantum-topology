/-
Uniform boundedness for the sums of absolutely summable series of coefficients.
-/
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# A uniform bound from bounded sums

If the rows `v i` of a matrix are bounded and, for each absolutely summable sequence `c`, the sums
`∑ j, c j * v i j` are bounded in `i`, then all entries are bounded by one constant.  This is the
Banach–Steinhaus theorem on `ℓ¹`.

## Main results

* `exists_abs_bound_of_tsum_mul`: the bound.
-/

open scoped ENNReal lp

/-- **Uniform boundedness for sums**: bounded rows whose sums against each absolutely summable
sequence are bounded have a common bound. -/
theorem exists_abs_bound_of_tsum_mul {ι : Type*} {v : ι → ℕ → ℝ}
    (hrow : ∀ i, ∃ C, ∀ j, |v i j| ≤ C)
    (hsum : ∀ c : ℕ → ℝ, Summable (fun j => |c j|) → ∃ C, ∀ i, |∑' j, c j * v i j| ≤ C) :
    ∃ C, ∀ i j, |v i j| ≤ C := by
  choose D hD using hrow
  have hD0 : ∀ i, 0 ≤ D i := fun i => (abs_nonneg _).trans (hD i 0)
  have hf : ∀ f : lp (fun _ : ℕ => ℝ) 1, Summable fun j => |f j| := fun f => by
    simpa using (lp.memℓp f).summable (p := 1) (by norm_num)
  have hnorm : ∀ f : lp (fun _ : ℕ => ℝ) 1, ∑' j, |f j| = ‖f‖ := fun f => by
    simpa using (lp.hasSum_norm (p := 1) (by norm_num) f).tsum_eq
  have hs : ∀ (i : ι) (f : lp (fun _ : ℕ => ℝ) 1), Summable fun j => f j * v i j := fun i f =>
    Summable.of_norm_bounded ((hf f).mul_right (D i)) fun j => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hD i j) (abs_nonneg _)
  have hsn : ∀ (i : ι) (f : lp (fun _ : ℕ => ℝ) 1), Summable fun j => ‖f j * v i j‖ := fun i f =>
    ((hf f).mul_right (D i)).of_nonneg_of_le (fun j => norm_nonneg _) fun j => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hD i j) (abs_nonneg _)
  let g : ι → lp (fun _ : ℕ => ℝ) 1 →L[ℝ] ℝ := fun i => LinearMap.mkContinuous
    { toFun := fun f => ∑' j, f j * v i j
      map_add' := fun f f' => by
        simp only [lp.coeFn_add, Pi.add_apply, add_mul]
        exact (hs i f).tsum_add (hs i f')
      map_smul' := fun c f => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
        exact tsum_mul_left }
    (D i) fun f => by
      rw [← hnorm f, mul_comm]
      refine le_trans (norm_tsum_le_tsum_norm (hsn i f)) ?_
      rw [← tsum_mul_right]
      refine (hsn i f).tsum_le_tsum (fun j => ?_) ((hf f).mul_right _)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hD i j) (abs_nonneg _)
  obtain ⟨C, hC⟩ := banach_steinhaus (g := g) fun f => by
    obtain ⟨C, hC⟩ := hsum (fun j => f j) (hf f)
    exact ⟨C, fun i => hC i⟩
  refine ⟨C, fun i j => ?_⟩
  have h := (g i).le_of_opNorm_le (hC i) (lp.single (E := fun _ : ℕ => ℝ) 1 j (1 : ℝ))
  rw [lp.norm_single (by norm_num), norm_one, mul_one] at h
  refine le_trans (le_of_eq ?_) h
  show |v i j| = |∑' l, (lp.single (E := fun _ : ℕ => ℝ) 1 j (1 : ℝ)) l * v i l|
  rw [tsum_eq_single j fun l hl => by simp [hl]]
  simp
