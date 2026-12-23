/-
Schauder's fixed point theorem.
-/
import Canon.Lemmas.Brouwer.FixedPoint

/-!
# Schauder's fixed point theorem

## Main result

* `exists_isFixedPt_of_isCompact_convex`: a continuous map of a compact convex set to itself has a
  fixed point.
-/

open Metric Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {f : E → E}

/-- A continuous map of a compact convex set to itself moves some point by at most `d`. -/
private theorem exists_norm_sub_le (hK : IsCompact K) (hc : Convex ℝ K) (hn : K.Nonempty)
    (hf : ContinuousOn f K) (hm : MapsTo f K K) {d : ℝ} (hd : 0 < d) :
    ∃ x ∈ K, ‖f x - x‖ ≤ d := by
  obtain ⟨x₀, hx₀⟩ := hn
  obtain ⟨t, htK, ht, hcov⟩ := hK.finite_cover_balls hd
  have := ht.fintype
  -- the weights of a point of `K` for the finitely many points of `t`
  let m (y : E) (i : t) : ℝ := max 0 (d - ‖y - i‖)
  have hm0 (y) (i) : 0 ≤ m y i := le_max_left _ _
  have hs (y) (hy : y ∈ K) : 0 < ∑ i, m y i := by
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (hcov hy)
    rw [mem_ball_iff_norm] at hyi
    exact Finset.sum_pos' (fun i _ => hm0 y i) ⟨⟨i, hi⟩, Finset.mem_univ _,
      lt_max_of_lt_right (sub_pos.2 hyi)⟩
  -- the point of `K` with given weights
  let s (l : EuclideanSpace ℝ t) : ℝ := ∑ i, max 0 (l i)
  let p (l : EuclideanSpace ℝ t) : E :=
    (max 1 (s l))⁻¹ • (∑ i, max 0 (l i) • (i : E) + max 0 (1 - s l) • x₀)
  have hs0 (l) : 0 < max 1 (s l) := lt_max_of_lt_left one_pos
  have hp (l) : p l ∈ K := by
    have h1 := hc.sum_mem (t := Finset.univ) (z := fun o : Option t => o.elim x₀ (↑))
      (w := fun o => (max 1 (s l))⁻¹ * o.elim (max 0 (1 - s l)) fun i => max 0 (l i))
      (fun o _ => mul_nonneg (inv_nonneg.2 (hs0 l).le) (by cases o <;> exact le_max_left _ _)) ?_
      (fun o _ => by cases o with
        | none => exact hx₀
        | some i => exact htK i.2)
    · simpa [p, Fintype.sum_option, mul_smul, ← Finset.smul_sum, ← smul_add, add_comm] using h1
    · rw [← Finset.mul_sum, Fintype.sum_option]
      refine (inv_mul_eq_one₀ (hs0 l).ne').2 ?_
      show _ = max 0 (1 - s l) + s l
      rw [← max_add_add_right, zero_add, sub_add_cancel, max_comm]
  have hpc : Continuous p := by
    have h1 (i : t) : Continuous fun l : EuclideanSpace ℝ t => max 0 (l i) := by fun_prop
    have h2 : Continuous s := continuous_finsetSum _ fun i _ => h1 i
    exact ((continuous_const.max h2).inv₀ fun l => (hs0 l).ne').smul
      ((continuous_finsetSum _ fun i _ => (h1 i).smul continuous_const).add
        ((continuous_const.max (continuous_const.sub h2)).smul continuous_const))
  have hw (y) (hy : y ∈ K) : ∑ i, m y i / ∑ k, m y k = 1 := by
    rw [← Finset.sum_div, div_self (hs y hy).ne']
  have hw0 (y) (hy : y ∈ K) (i) : 0 ≤ m y i / ∑ k, m y k := div_nonneg (hm0 y i) (hs y hy).le
  have hfp (l) : f (p l) ∈ K := hm (hp l)
  obtain ⟨l, -, hfix⟩ := Brouwer.exists_fixedPoint_closedBall
    (f := fun l : EuclideanSpace ℝ t => WithLp.toLp 2 fun i => m (f (p l)) i / ∑ k, m (f (p l)) k)
    (by
      have h1 (i : t) : Continuous fun l => m (f (p l)) i := continuous_const.max
        (continuous_const.sub ((hf.comp_continuous hpc hp).sub continuous_const).norm)
      exact ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (h1 i).div
        (continuous_finsetSum _ fun k _ => h1 k) fun l => (hs _ (hfp l)).ne')).continuousOn)
    (fun l _ => by
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_one.2 ((Finset.sum_le_sum fun i _ => ?_).trans_eq (hw _ (hfp l)))
      rw [Real.norm_eq_abs, sq_abs]
      exact pow_le_of_le_one (hw0 _ (hfp l) i) (hw _ (hfp l) ▸ Finset.single_le_sum
        (fun k _ => hw0 _ (hfp l) k) (Finset.mem_univ i)) two_ne_zero)
  have hl (i) : l i = m (f (p l)) i / ∑ k, m (f (p l)) k := by
    conv_lhs => rw [← hfix]
  have hl0 (i) : 0 ≤ l i := hl i ▸ hw0 _ (hfp l) i
  have hl1 : ∑ i, l i = 1 := by
    simp only [hl, hw _ (hfp l)]
  have hpl : p l = ∑ i, l i • (i : E) := by
    simp [p, s, hl0, hl1]
  refine ⟨p l, hp l, ?_⟩
  calc ‖f (p l) - p l‖ = ‖∑ i, l i • (f (p l) - i)‖ := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hl1, one_smul, ← hpl]
    _ ≤ ∑ i, l i * d := norm_sum_le_of_le _ fun i _ => by
        rw [norm_smul, Real.norm_of_nonneg (hl0 i), hl, div_mul_eq_mul_div, div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ (hs _ (hfp l)).le
        rcases le_total ‖f (p l) - i‖ d with h | h
        · exact mul_le_mul_of_nonneg_left h (hm0 _ i)
        · simp [m, h]
    _ = d := by rw [← Finset.sum_mul, hl1, one_mul]

/-- **Schauder's fixed point theorem.** A continuous map of a compact convex set to itself has a
fixed point. -/
theorem exists_isFixedPt_of_isCompact_convex (hK : IsCompact K) (hc : Convex ℝ K)
    (hn : K.Nonempty) (hf : ContinuousOn f K) (hm : MapsTo f K K) :
    ∃ x ∈ K, Function.IsFixedPt f x := by
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hn (hf.sub continuousOn_id).norm
  refine ⟨x, hx, by_contra fun h => ?_⟩
  have h0 : 0 < ‖f x - x‖ := norm_sub_pos_iff.2 h
  obtain ⟨y, hy, h1⟩ := exists_norm_sub_le hK hc hn hf hm (half_pos h0)
  have h2 : ‖f x - x‖ ≤ ‖f y - y‖ := hmin hy
  linarith
