import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Data.Real.Pointwise
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# The least sup-norm of the coefficient vectors that represent a vector

For a finite family `v : ι → M` in a real vector space, these lemmas treat the number
`sInf ((fun c : ι → ℝ => ⨆ i, |c i|) '' {c | ∑ i, c i • v i = y})`,
the infimum of `max_i |c i|` over all ways to write `y = ∑ i, c i • v i`.
They are stated for the expression itself, so that they apply to any definition
that unfolds to it.
-/

namespace CyclicExpansion

open Finset Pointwise

variable {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]

/-- For a finite family of reals, each absolute value is at most the supremum of all of them. -/
theorem abs_le_iSup_abs (c : ι → ℝ) (i : ι) : |c i| ≤ ⨆ j, |c j| :=
  le_ciSup (f := fun j => |c j|) (Set.finite_range _).bddAbove i

omit [Fintype ι] in
/-- The supremum of the absolute values of a family of reals is non-negative. -/
theorem iSup_abs_nonneg (c : ι → ℝ) : 0 ≤ ⨆ j, |c j| :=
  Real.iSup_nonneg fun _ => abs_nonneg _

omit [Fintype ι] in
/-- The supremum of the absolute values of a family of reals is at most `b ≥ 0`
as soon as each absolute value is. -/
theorem iSup_abs_le {c : ι → ℝ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, |c i| ≤ b) : ⨆ j, |c j| ≤ b :=
  Real.iSup_le h hb

/-- The set of sup-norms of the coefficient vectors representing `y` is bounded below by `0`. -/
theorem bddBelow_iSup_abs_image (v : ι → M) (y : M) :
    BddBelow ((fun c : ι → ℝ => ⨆ i, |c i|) '' {c | ∑ i, c i • v i = y}) :=
  ⟨0, by rintro _ ⟨c, -, rfl⟩; exact iSup_abs_nonneg c⟩

/-- The least sup-norm of a representation is non-negative (also when there is none). -/
theorem sInf_iSup_abs_nonneg (v : ι → M) (y : M) :
    0 ≤ sInf ((fun c : ι → ℝ => ⨆ i, |c i|) '' {c | ∑ i, c i • v i = y}) :=
  Real.sInf_nonneg (by rintro _ ⟨c, -, rfl⟩; exact iSup_abs_nonneg c)

/-- The least sup-norm of a representation of `y` is at most the sup-norm of any given one. -/
theorem sInf_iSup_abs_le (v : ι → M) {y : M} (c : ι → ℝ) (h : ∑ i, c i • v i = y) :
    sInf ((fun c : ι → ℝ => ⨆ i, |c i|) '' {c | ∑ i, c i • v i = y}) ≤ ⨆ i, |c i| :=
  csInf_le (bddBelow_iSup_abs_image v y) ⟨c, h, rfl⟩

/-- If all coefficients of some representation of `y` are at most `b` in absolute value,
then the least sup-norm of a representation is at most `b`. -/
theorem sInf_iSup_abs_le_of_forall (v : ι → M) {y : M} (c : ι → ℝ) (h : ∑ i, c i • v i = y)
    {b : ℝ} (hb : 0 ≤ b) (hc : ∀ i, |c i| ≤ b) :
    sInf ((fun c : ι → ℝ => ⨆ i, |c i|) '' {c | ∑ i, c i • v i = y}) ≤ b :=
  (sInf_iSup_abs_le v c h).trans (iSup_abs_le hb hc)

/-- A lower bound for the sup-norm of every representation of `y` is a lower bound for the
least sup-norm, provided `y` has a representation. -/
theorem le_sInf_iSup_abs (v : ι → M) {y : M} (hy : ∃ c : ι → ℝ, ∑ i, c i • v i = y) {b : ℝ}
    (h : ∀ c : ι → ℝ, ∑ i, c i • v i = y → b ≤ ⨆ i, |c i|) :
    b ≤ sInf ((fun c : ι → ℝ => ⨆ i, |c i|) '' {c | ∑ i, c i • v i = y}) := by
  obtain ⟨c, hc⟩ := hy
  exact le_csInf ⟨_, c, hc, rfl⟩ (by rintro _ ⟨d, hd, rfl⟩; exact h d hd)

/-- If `y` has a representation, it has one whose sup-norm exceeds the least one by less
than any given `ε > 0`. -/
theorem exists_repr_iSup_abs_lt (v : ι → M) {y : M} (hy : ∃ c : ι → ℝ, ∑ i, c i • v i = y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ι → ℝ, ∑ i, c i • v i = y ∧
      ⨆ i, |c i| < sInf ((fun c : ι → ℝ => ⨆ i, |c i|) '' {c | ∑ i, c i • v i = y}) + ε := by
  obtain ⟨c, hc⟩ := hy
  obtain ⟨_, ⟨d, hd, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt (s := (fun c : ι → ℝ => ⨆ i, |c i|) '' {c | ∑ i, c i • v i = y})
      ⟨_, c, hc, rfl⟩ (lt_add_of_pos_right _ hε)
  exact ⟨d, hd, hlt⟩

/-- Triangle inequality for the least sup-norm of a representation, for two vectors that
have representations. -/
theorem sInf_iSup_abs_add_le (v : ι → M) {y z : M} (hy : ∃ c : ι → ℝ, ∑ i, c i • v i = y)
    (hz : ∃ c : ι → ℝ, ∑ i, c i • v i = z) :
    sInf ((fun c : ι → ℝ => ⨆ i, |c i|) '' {c | ∑ i, c i • v i = y + z}) ≤
      sInf ((fun c : ι → ℝ => ⨆ i, |c i|) '' {c | ∑ i, c i • v i = y}) +
        sInf ((fun c : ι → ℝ => ⨆ i, |c i|) '' {c | ∑ i, c i • v i = z}) := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨c, hc, hcl⟩ := exists_repr_iSup_abs_lt v hy (half_pos hε)
  obtain ⟨d, hd, hdl⟩ := exists_repr_iSup_abs_lt v hz (half_pos hε)
  have hsum : ∑ i, (c + d) i • v i = y + z := by
    simp only [Pi.add_apply, add_smul, sum_add_distrib, hc, hd]
  have hle : ⨆ i, |(c + d) i| ≤ (⨆ i, |c i|) + ⨆ i, |d i| :=
    iSup_abs_le (add_nonneg (iSup_abs_nonneg c) (iSup_abs_nonneg d)) fun i =>
      (abs_add_le _ _).trans (add_le_add (abs_le_iSup_abs c i) (abs_le_iSup_abs d i))
  calc sInf ((fun c : ι → ℝ => ⨆ i, |c i|) '' {c | ∑ i, c i • v i = y + z})
      ≤ ⨆ i, |(c + d) i| := sInf_iSup_abs_le v (c + d) hsum
    _ ≤ (⨆ i, |c i|) + ⨆ i, |d i| := hle
    _ < _ := by linarith

omit [Fintype ι] in
/-- The sup-norm of a rescaled coefficient vector. -/
theorem iSup_abs_smul (t : ℝ) (c : ι → ℝ) : ⨆ i, |(t • c) i| = |t| * ⨆ i, |c i| := by
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
  exact (Real.mul_iSup_of_nonneg (abs_nonneg t) _).symm

/-- The least sup-norm of a representation is absolutely homogeneous. -/
theorem sInf_iSup_abs_smul (v : ι → M) (t : ℝ) (y : M) :
    sInf ((fun c : ι → ℝ => ⨆ i, |c i|) '' {c | ∑ i, c i • v i = t • y}) =
      |t| * sInf ((fun c : ι → ℝ => ⨆ i, |c i|) '' {c | ∑ i, c i • v i = y}) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [zero_smul, abs_zero, zero_mul]
    refine le_antisymm ?_ (sInf_iSup_abs_nonneg v 0)
    refine sInf_iSup_abs_le_of_forall v 0 (by simp) le_rfl (by simp)
  · have hset : (fun c : ι → ℝ => ⨆ i, |c i|) '' {c | ∑ i, c i • v i = t • y} =
        |t| • ((fun c : ι → ℝ => ⨆ i, |c i|) '' {c | ∑ i, c i • v i = y}) := by
      ext r
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul]
      constructor
      · rintro ⟨c, hc, rfl⟩
        refine ⟨⨆ i, |(t⁻¹ • c) i|, ⟨t⁻¹ • c, ?_, rfl⟩, ?_⟩
        · simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← smul_sum, hc]
          rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
        · rw [iSup_abs_smul, abs_inv, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr ht), one_mul]
      · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
        refine ⟨t • c, ?_, iSup_abs_smul t c⟩
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← smul_sum, hc]
    rw [hset, Real.sInf_smul_of_nonneg (abs_nonneg t), smul_eq_mul]

/-- A linear map into a normed space is bounded on `y` by the least sup-norm of a
representation of `y` times the sum of the norms of the images of the family. -/
theorem norm_map_le_sum_mul_sInf_iSup_abs {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ι → M) (l : M →ₗ[ℝ] E) {y : M} (hy : ∃ c : ι → ℝ, ∑ i, c i • v i = y) :
    ‖l y‖ ≤ (∑ i, ‖l (v i)‖) *
      sInf ((fun c : ι → ℝ => ⨆ i, |c i|) '' {c | ∑ i, c i • v i = y}) := by
  have key : ∀ c : ι → ℝ, ∑ i, c i • v i = y → ‖l y‖ ≤ (∑ i, ‖l (v i)‖) * ⨆ i, |c i| := by
    intro c hc
    rw [← hc, map_sum]
    calc ‖∑ i, l (c i • v i)‖ ≤ ∑ i, ‖l (c i • v i)‖ := norm_sum_le _ _
      _ = ∑ i, |c i| * ‖l (v i)‖ := by simp [norm_smul]
      _ ≤ ∑ i, (⨆ j, |c j|) * ‖l (v i)‖ :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (abs_le_iSup_abs c i) (norm_nonneg _)
      _ = (∑ i, ‖l (v i)‖) * ⨆ i, |c i| := by rw [← mul_sum, mul_comm]
  rcases (sum_nonneg fun i _ => norm_nonneg (l (v i))).eq_or_lt' with h0 | hpos
  · obtain ⟨c, hc⟩ := hy
    have := key c hc
    rw [h0, zero_mul] at this ⊢
    exact this
  · rw [← div_le_iff₀' hpos]
    refine le_sInf_iSup_abs v hy fun c hc => ?_
    rw [div_le_iff₀' hpos]
    exact key c hc

/-- A sum of multiples of members of the family, in which each member occurs at most `K` times
and each multiplier is at most `B` in absolute value, has a representation with all
coefficients at most `K * B`; so its least sup-norm is at most `K * B`. -/
theorem sInf_iSup_abs_sum_le {κ : Type*} [DecidableEq ι] (v : ι → M) (I : Finset κ) (g : κ → ℝ)
    (r : κ → ι) {K : ℕ} {B : ℝ} (hB : 0 ≤ B) (hg : ∀ n ∈ I, |g n| ≤ B)
    (hK : ∀ i, (I.filter fun n => r n = i).card ≤ K) :
    sInf ((fun c : ι → ℝ => ⨆ i, |c i|) '' {c | ∑ i, c i • v i = ∑ n ∈ I, g n • v (r n)}) ≤
      K * B := by
  refine sInf_iSup_abs_le_of_forall v (fun i => ∑ n ∈ I.filter fun n => r n = i, g n) ?_
    (mul_nonneg (Nat.cast_nonneg K) hB) fun i => ?_
  · simp only [sum_smul]
    rw [← sum_fiberwise_of_maps_to (s := I) (t := univ) (g := r) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun i _ => sum_congr rfl fun n hn => ?_
    rw [(mem_filter.mp hn).2]
  · calc |∑ n ∈ I.filter fun n => r n = i, g n|
        ≤ ∑ n ∈ I.filter fun n => r n = i, |g n| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ I.filter fun n => r n = i, B :=
        sum_le_sum fun n hn => hg n (mem_filter.mp hn).1
      _ = (I.filter fun n => r n = i).card * B := by rw [sum_const, nsmul_eq_mul]
      _ ≤ K * B := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hK i)) hB

end CyclicExpansion
