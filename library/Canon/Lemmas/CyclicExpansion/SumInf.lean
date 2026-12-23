import Canon.Lemmas.CyclicExpansion.CoeffInf

/-!
# The least `ℓ¹`-norm of the coefficient vectors that represent a vector

For a finite family `v : ι → M` in a real vector space, these lemmas treat the number
`sInf ((fun c : ι → ℝ => ∑ i, |c i|) '' {c | ∑ i, c i • v i = y})`,
the infimum of `∑ i, |c i|` over all ways to write `y = ∑ i, c i • v i`.
They are stated for the expression itself, so that they apply to any definition
that unfolds to it.  The last lemma compares it with the least sup-norm of
`Canon.Lemmas.CyclicExpansion.CoeffInf`.
-/

namespace CyclicExpansion

open Finset Pointwise

variable {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]

/-- The set of `ℓ¹`-norms of the coefficient vectors representing `y` is bounded below by `0`. -/
theorem bddBelow_sum_abs_image (v : ι → M) (y : M) :
    BddBelow ((fun c : ι → ℝ => ∑ i, |c i|) '' {c | ∑ i, c i • v i = y}) :=
  ⟨0, by rintro _ ⟨c, -, rfl⟩; exact sum_nonneg fun i _ => abs_nonneg (c i)⟩

/-- The least `ℓ¹`-norm of a representation is non-negative (also when there is none). -/
theorem sInf_sum_abs_nonneg (v : ι → M) (y : M) :
    0 ≤ sInf ((fun c : ι → ℝ => ∑ i, |c i|) '' {c | ∑ i, c i • v i = y}) :=
  Real.sInf_nonneg (by rintro _ ⟨c, -, rfl⟩; exact sum_nonneg fun i _ => abs_nonneg (c i))

/-- The least `ℓ¹`-norm of a representation of `y` is at most the `ℓ¹`-norm of any given one. -/
theorem sInf_sum_abs_le (v : ι → M) {y : M} (c : ι → ℝ) (h : ∑ i, c i • v i = y) :
    sInf ((fun c : ι → ℝ => ∑ i, |c i|) '' {c | ∑ i, c i • v i = y}) ≤ ∑ i, |c i| :=
  csInf_le (bddBelow_sum_abs_image v y) ⟨c, h, rfl⟩

/-- A lower bound for the `ℓ¹`-norm of every representation of `y` is a lower bound for the
least `ℓ¹`-norm, provided `y` has a representation. -/
theorem le_sInf_sum_abs (v : ι → M) {y : M} (hy : ∃ c : ι → ℝ, ∑ i, c i • v i = y) {b : ℝ}
    (h : ∀ c : ι → ℝ, ∑ i, c i • v i = y → b ≤ ∑ i, |c i|) :
    b ≤ sInf ((fun c : ι → ℝ => ∑ i, |c i|) '' {c | ∑ i, c i • v i = y}) := by
  obtain ⟨c, hc⟩ := hy
  exact le_csInf ⟨_, c, hc, rfl⟩ (by rintro _ ⟨d, hd, rfl⟩; exact h d hd)

/-- If `y` has a representation, it has one whose `ℓ¹`-norm exceeds the least one by less
than any given `ε > 0`. -/
theorem exists_repr_sum_abs_lt (v : ι → M) {y : M} (hy : ∃ c : ι → ℝ, ∑ i, c i • v i = y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ι → ℝ, ∑ i, c i • v i = y ∧
      ∑ i, |c i| < sInf ((fun c : ι → ℝ => ∑ i, |c i|) '' {c | ∑ i, c i • v i = y}) + ε := by
  obtain ⟨c, hc⟩ := hy
  obtain ⟨_, ⟨d, hd, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt (s := (fun c : ι → ℝ => ∑ i, |c i|) '' {c | ∑ i, c i • v i = y})
      ⟨_, c, hc, rfl⟩ (lt_add_of_pos_right _ hε)
  exact ⟨d, hd, hlt⟩

/-- Triangle inequality for the least `ℓ¹`-norm of a representation, for two vectors that
have representations. -/
theorem sInf_sum_abs_add_le (v : ι → M) {y z : M} (hy : ∃ c : ι → ℝ, ∑ i, c i • v i = y)
    (hz : ∃ c : ι → ℝ, ∑ i, c i • v i = z) :
    sInf ((fun c : ι → ℝ => ∑ i, |c i|) '' {c | ∑ i, c i • v i = y + z}) ≤
      sInf ((fun c : ι → ℝ => ∑ i, |c i|) '' {c | ∑ i, c i • v i = y}) +
        sInf ((fun c : ι → ℝ => ∑ i, |c i|) '' {c | ∑ i, c i • v i = z}) := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨c, hc, hcl⟩ := exists_repr_sum_abs_lt v hy (half_pos hε)
  obtain ⟨d, hd, hdl⟩ := exists_repr_sum_abs_lt v hz (half_pos hε)
  have hsum : ∑ i, (c + d) i • v i = y + z := by
    simp only [Pi.add_apply, add_smul, sum_add_distrib, hc, hd]
  have hle : ∑ i, |(c + d) i| ≤ ∑ i, |c i| + ∑ i, |d i| := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => abs_add_le _ _
  calc sInf ((fun c : ι → ℝ => ∑ i, |c i|) '' {c | ∑ i, c i • v i = y + z})
      ≤ ∑ i, |(c + d) i| := sInf_sum_abs_le v (c + d) hsum
    _ ≤ ∑ i, |c i| + ∑ i, |d i| := hle
    _ < _ := by linarith

/-- The least `ℓ¹`-norm of a representation is absolutely homogeneous. -/
theorem sInf_sum_abs_smul (v : ι → M) (t : ℝ) (y : M) :
    sInf ((fun c : ι → ℝ => ∑ i, |c i|) '' {c | ∑ i, c i • v i = t • y}) =
      |t| * sInf ((fun c : ι → ℝ => ∑ i, |c i|) '' {c | ∑ i, c i • v i = y}) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [zero_smul, abs_zero, zero_mul]
    refine le_antisymm ?_ (sInf_sum_abs_nonneg v 0)
    have h := sInf_sum_abs_le v (y := (0 : M)) (fun _ => 0) (by simp)
    simpa using h
  · have hset : (fun c : ι → ℝ => ∑ i, |c i|) '' {c | ∑ i, c i • v i = t • y} =
        |t| • ((fun c : ι → ℝ => ∑ i, |c i|) '' {c | ∑ i, c i • v i = y}) := by
      ext r
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul]
      constructor
      · rintro ⟨c, hc, rfl⟩
        refine ⟨∑ i, |(t⁻¹ • c) i|, ⟨t⁻¹ • c, ?_, rfl⟩, ?_⟩
        · simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← smul_sum, hc]
          rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
        · simp only [Pi.smul_apply, smul_eq_mul, abs_mul, ← mul_sum, abs_inv]
          rw [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr ht), one_mul]
      · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
        refine ⟨t • c, ?_, ?_⟩
        · simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← smul_sum, hc]
        · simp only [Pi.smul_apply, smul_eq_mul, abs_mul, ← mul_sum]
    rw [hset, Real.sInf_smul_of_nonneg (abs_nonneg t), smul_eq_mul]

/-- A linear map into a normed space which is bounded by `B` on the family is bounded on `y` by
`B` times the least `ℓ¹`-norm of a representation of `y`. -/
theorem norm_map_le_mul_sInf_sum_abs {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ι → M) (l : M →ₗ[ℝ] E) {B : ℝ} (hB : ∀ i, ‖l (v i)‖ ≤ B) {y : M}
    (hy : ∃ c : ι → ℝ, ∑ i, c i • v i = y) :
    ‖l y‖ ≤ B * sInf ((fun c : ι → ℝ => ∑ i, |c i|) '' {c | ∑ i, c i • v i = y}) := by
  have key : ∀ c : ι → ℝ, ∑ i, c i • v i = y → ‖l y‖ ≤ B * ∑ i, |c i| := by
    intro c hc
    rw [← hc, map_sum]
    calc ‖∑ i, l (c i • v i)‖ ≤ ∑ i, ‖l (c i • v i)‖ := norm_sum_le _ _
      _ = ∑ i, |c i| * ‖l (v i)‖ := by simp [norm_smul]
      _ ≤ ∑ i, |c i| * B :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hB i) (abs_nonneg _)
      _ = B * ∑ i, |c i| := by rw [← sum_mul, mul_comm]
  rcases le_or_gt B 0 with h0 | hpos
  · obtain ⟨c, hc⟩ := hy
    have h1 := key c hc
    have h2 : ‖l y‖ ≤ 0 :=
      h1.trans (mul_nonpos_of_nonpos_of_nonneg h0 (sum_nonneg fun i _ => abs_nonneg (c i)))
    have h3 : ‖l y‖ = 0 := le_antisymm h2 (norm_nonneg _)
    have hc0 : ∀ c : ι → ℝ, ∑ i, c i • v i = y → 0 ≤ B * ∑ i, |c i| := fun c hc =>
      h3 ▸ key c hc
    rw [h3]
    by_cases hB0 : B = 0
    · rw [hB0, zero_mul]
    · have hBneg : B < 0 := lt_of_le_of_ne h0 hB0
      have hz : ∀ c : ι → ℝ, ∑ i, c i • v i = y → ∑ i, |c i| = 0 := fun c hc =>
        le_antisymm (nonpos_of_mul_nonneg_right (hc0 c hc) hBneg)
          (sum_nonneg fun i _ => abs_nonneg (c i))
      have : sInf ((fun c : ι → ℝ => ∑ i, |c i|) '' {c | ∑ i, c i • v i = y}) = 0 :=
        le_antisymm ((sInf_sum_abs_le v c hc).trans (hz c hc).le) (sInf_sum_abs_nonneg v y)
      rw [this, mul_zero]
  · rw [← div_le_iff₀' hpos]
    refine le_sInf_sum_abs v hy fun c hc => ?_
    rw [div_le_iff₀' hpos]
    exact key c hc

/-- A sum of multiples of members of the family has a representation whose `ℓ¹`-norm is at most
the sum of the absolute values of the multipliers. -/
theorem sInf_sum_abs_sum_le {κ : Type*} [DecidableEq ι] (v : ι → M) (I : Finset κ) (g : κ → ℝ)
    (r : κ → ι) :
    sInf ((fun c : ι → ℝ => ∑ i, |c i|) '' {c | ∑ i, c i • v i = ∑ n ∈ I, g n • v (r n)}) ≤
      ∑ n ∈ I, |g n| := by
  refine (sInf_sum_abs_le v (fun i => ∑ n ∈ I.filter fun n => r n = i, g n) ?_).trans ?_
  · simp only [sum_smul]
    rw [← sum_fiberwise_of_maps_to (s := I) (t := univ) (g := r) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun i _ => sum_congr rfl fun n hn => ?_
    rw [(mem_filter.mp hn).2]
  · calc ∑ i, |∑ n ∈ I.filter fun n => r n = i, g n|
        ≤ ∑ i, ∑ n ∈ I.filter fun n => r n = i, |g n| :=
          sum_le_sum fun i _ => abs_sum_le_sum_abs _ _
      _ = ∑ n ∈ I, |g n| :=
          sum_fiberwise_of_maps_to (s := I) (t := univ) (g := r) (fun _ _ => mem_univ _) _

/-- The least sup-norm of a representation is at most the least `ℓ¹`-norm, for a vector that has
a representation. -/
theorem sInf_iSup_abs_le_sInf_sum_abs (v : ι → M) {y : M}
    (hy : ∃ c : ι → ℝ, ∑ i, c i • v i = y) :
    sInf ((fun c : ι → ℝ => ⨆ i, |c i|) '' {c | ∑ i, c i • v i = y}) ≤
      sInf ((fun c : ι → ℝ => ∑ i, |c i|) '' {c | ∑ i, c i • v i = y}) := by
  refine le_sInf_sum_abs v hy fun c hc => ?_
  refine sInf_iSup_abs_le_of_forall v c hc (sum_nonneg fun i _ => abs_nonneg (c i)) fun i => ?_
  exact single_le_sum (f := fun i => |c i|) (fun j _ => abs_nonneg (c j)) (mem_univ i)

end CyclicExpansion
