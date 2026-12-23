import Canon.AlgebraicGeometry.Adic.TateDisc.Huber

/-!
# The valuation at a Gauss point

Over a complete nonarchimedean field `K` the value `|f(x_r)| = max |aₙ| rⁿ` of `f ∈ K⟨T⟩` at the
Gauss point of the disc `D(x, r)` is a continuous valuation of `K⟨T⟩`.
-/

noncomputable section

open Filter Topology
open scoped NNReal

namespace TateDisc

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- The valuation `f ↦ |f(x_r)|` of `K⟨T⟩` at the Gauss point of the disc `D(x, r)`. -/
def gaussValuation (x : K) (r : ℝ≥0) (hx : ‖x‖ ≤ 1) (hr1 : r ≤ 1) : Valuation (Disc K) ℝ≥0 where
  toFun := gp K x r
  map_zero' := gp_zero x r
  map_one' := gp_one x r
  map_mul' f g := by
    rw [gp, map_mul]
    exact ComplementaryLemmas.GaussNorm.value_mul one_pos
      (ComplementaryLemmas.GaussPoint.isRestricted_toPowerSeries f)
      (ComplementaryLemmas.GaussPoint.isRestricted_toPowerSeries g) hx hr1
  map_add_le_max' f g := by
    rw [gp, map_add]
    exact ComplementaryLemmas.GaussNorm.value_add_le one_pos
      (ComplementaryLemmas.GaussPoint.isRestricted_toPowerSeries f)
      (ComplementaryLemmas.GaussPoint.isRestricted_toPowerSeries g) hx hr1

/-- The Gauss valuation is `gp`, by definition. -/
theorem gaussValuation_apply (x : K) (r : ℝ≥0) (hx : ‖x‖ ≤ 1) (hr1 : r ≤ 1) (f : Disc K) :
    gaussValuation x r hx hr1 f = gp K x r f :=
  rfl

/-- The valuation at a Gauss point is continuous. -/
theorem isContinuous_gaussValuation (x : K) (r : ℝ≥0) (hx : ‖x‖ ≤ 1) (hr1 : r ≤ 1) :
    (gaussValuation x r hx hr1).IsContinuous := by
  intro b
  refine isOpen_iff_mem_nhds.2 fun a ha => ?_
  have hb : 0 < gp K x r b := zero_le.trans_lt ha
  have hU : {h : Disc K | ∀ n, ‖PowerSeries.coeff n (toPowerSeries K h)‖ ≤ (gp K x r b / 2 : ℝ≥0)} ∈
      𝓝 (0 : Disc K) := (nhds_zero_basis (K := K)).mem_of_mem (NNReal.coe_pos.2 (half_pos hb))
  have ht : Tendsto (fun c => c - a) (𝓝 a) (𝓝 0) :=
    (continuous_id.sub continuous_const).tendsto' a 0 (sub_self a)
  refine Filter.mem_of_superset (ht hU) fun c hc => ?_
  have h1 : gp K x r (c - a) ≤ gp K x r b / 2 := gp_le hx hr1 _ hc
  have h2 := (gaussValuation x r hx hr1).map_add a (c - a)
  rw [add_sub_cancel] at h2
  exact h2.trans_lt (max_lt ha (h1.trans_lt (NNReal.half_lt_self hb.ne')))

omit [CompleteSpace K] in
/-- `|(T - a)(x_r)| = max(r, |x - a|)`. -/
theorem gp_X_sub_C (x : K) (r : ℝ≥0) (a : K) : gp K x r (X - C a) = max r ‖x - a‖₊ := by
  have h (n : ℕ) : PowerSeries.coeff n (ComplementaryLemmas.GaussNorm.expansion x
      (toPowerSeries K (X - C a))) = if n = 0 then x - a else if n = 1 then 1 else 0 := by
    rw [ComplementaryLemmas.GaussNorm.coeff_expansion, map_sub, toPowerSeries_X, toPowerSeries_C,
      tsum_eq_sum (s := {0, 1}) fun m hm => ?_]
    · rw [Finset.sum_pair zero_ne_one]
      rcases n with - | - | n <;>
        simp [PowerSeries.coeff_X, PowerSeries.coeff_C, sub_eq_neg_add, Nat.choose_eq_zero_of_lt]
    · rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      rw [map_sub, PowerSeries.coeff_X, PowerSeries.coeff_C, if_neg hm.1, if_neg hm.2, sub_zero,
        mul_zero, zero_mul]
  have hle (n : ℕ) : ‖PowerSeries.coeff n (ComplementaryLemmas.GaussNorm.expansion x
      (toPowerSeries K (X - C a)))‖₊ * r ^ n ≤ max r ‖x - a‖₊ := by
    rw [h]
    rcases n with - | - | n <;> simp
  refine le_antisymm (ciSup_le hle) (max_le ?_ ?_)
  · have h1 := le_ciSup ⟨_, Set.forall_mem_range.2 hle⟩ 1
    rwa [h, if_neg one_ne_zero, if_pos rfl, nnnorm_one, one_mul, pow_one] at h1
  · have h1 := le_ciSup ⟨_, Set.forall_mem_range.2 hle⟩ 0
    rwa [h, if_pos rfl, pow_zero, mul_one] at h1

end TateDisc
