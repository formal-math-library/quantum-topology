import Canon.NumberTheory.PAdicHodge.TateSen.Formalism
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base

open Filter Topology

namespace ComplementaryLemmas.TateSen

variable (p : ℕ) {C : Type*} [NormedField C]

open Classical in
/-- The valuation `v(x) = -log_p ‖x‖` of a normed field, `v(0) = ∞`. -/
noncomputable def normV (x : C) : WithTop ℝ :=
  if x = 0 then ⊤ else ((-Real.logb p ‖x‖ : ℝ) : WithTop ℝ)

/-- `v(x) = -log_p ‖x‖` for `x ≠ 0`. -/
theorem normV_of_ne {x : C} (hx : x ≠ 0) : normV p x = ((-Real.logb p ‖x‖ : ℝ) : WithTop ℝ) :=
  if_neg hx

/-- `v(0) = ∞`. -/
theorem normV_zero : normV p (0 : C) = ⊤ := if_pos rfl

/-- `v(xy) = v(x) + v(y)`. -/
theorem normV_mul (x y : C) : normV p (x * y) = normV p x + normV p y := by
  by_cases hx : x = 0
  · simp [normV, hx]
  by_cases hy : y = 0
  · simp [normV, hy]
  rw [normV_of_ne p hx, normV_of_ne p hy, normV_of_ne p (mul_ne_zero hx hy), norm_mul,
    Real.logb_mul (norm_ne_zero_iff.2 hx) (norm_ne_zero_iff.2 hy), ← WithTop.coe_add, neg_add]

variable [hp : Fact p.Prime]

/-- `r ≤ v(x)` exactly when `‖x‖ ≤ p^{-r}`. -/
theorem coe_le_normV_iff (x : C) (r : ℝ) : (r : WithTop ℝ) ≤ normV p x ↔ ‖x‖ ≤ (p : ℝ) ^ (-r) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  by_cases hx : x = 0
  · simp [normV, hx, Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ p)]
  rw [normV_of_ne p hx, WithTop.coe_le_coe, le_neg,
    Real.logb_le_iff_le_rpow hp1 (norm_pos_iff.2 hx)]

/-- `v(x) ≤ v(y) + r` exactly when `‖y‖ ≤ p^r ‖x‖`. -/
theorem normV_le_add_iff (x y : C) (r : ℝ) :
    normV p x ≤ normV p y + (r : WithTop ℝ) ↔ ‖y‖ ≤ (p : ℝ) ^ r * ‖x‖ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  by_cases hy : y = 0
  · simp only [hy, normV_zero, top_add, le_top, norm_zero, true_iff]
    positivity
  by_cases hx : x = 0
  · rw [hx, normV_zero, norm_zero, mul_zero, top_le_iff, normV_of_ne p hy, ← WithTop.coe_add]
    simp [hy]
  rw [normV_of_ne p hy, normV_of_ne p hx, ← WithTop.coe_add, WithTop.coe_le_coe,
    ← Real.logb_le_logb hp1 (norm_pos_iff.2 hy) (by positivity),
    Real.logb_mul (by positivity) (norm_ne_zero_iff.2 hx), Real.logb_rpow hp0 hp1.ne']
  constructor <;> intro h <;> linarith

/-- A complete ultrametric field on which a group acts by isometries, with continuous orbit maps, is
an input of the Tate–Sen formalism for the valuation `-log_p ‖x‖`. -/
noncomputable def valuedAlgebraOfNorm (G₀ A : Type*) [Group G₀] [TopologicalSpace G₀] [CommRing A]
    [Algebra A C] [MulSemiringAction G₀ C] [SMulCommClass G₀ A C] [CompleteSpace C]
    [IsUltrametricDist C] (hpC : ‖(p : C)‖ < 1) (hG : ∀ (g : G₀) (x : C), ‖g • x‖ = ‖x‖)
    (hcont : ∀ (x : C) (ε : ℝ), 0 < ε → {g : G₀ | ‖g • x - x‖ ≤ ε} ∈ 𝓝 1) :
    _root_.TateSen.ValuedAlgebra p G₀ A C where
  v := normV p
  v_eq_top_iff x := by by_cases hx : x = 0 <;> simp [normV, hx]
  v_one := by
    rw [normV_of_ne p one_ne_zero, normV_of_ne p (neg_ne_zero.2 one_ne_zero)]
    simp
  v_add x y := by
    have h : ∀ z : C, normV p x ≤ normV p z + ((0 : ℝ) : WithTop ℝ) ↔ ‖z‖ ≤ ‖x‖ := fun z => by
      rw [normV_le_add_iff, Real.rpow_zero, one_mul]
    have h' : ∀ z : C, normV p y ≤ normV p z + ((0 : ℝ) : WithTop ℝ) ↔ ‖z‖ ≤ ‖y‖ := fun z => by
      rw [normV_le_add_iff, Real.rpow_zero, one_mul]
    simp only [WithTop.coe_zero, add_zero] at h h'
    rcases le_total ‖x‖ ‖y‖ with hxy | hxy
    · exact min_le_of_right_le ((h' _).2
        ((IsUltrametricDist.norm_add_le_max x y).trans (max_le hxy le_rfl)))
    · exact min_le_of_left_le ((h _).2
        ((IsUltrametricDist.norm_add_le_max x y).trans (max_le le_rfl hxy)))
  v_mul x y := (normV_mul p x y).ge
  v_p := by
    refine ⟨?_, fun x => normV_mul p _ x⟩
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    by_cases h0 : (p : C) = 0
    · rw [h0, normV_zero]
      exact WithTop.coe_lt_top 0
    · rw [normV_of_ne p h0]
      exact_mod_cast neg_pos.2 (Real.logb_neg hp1 (norm_pos_iff.2 h0) hpC)
  complete s hs := by
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    have hc : CauchySeq s := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
      obtain ⟨N, hN⟩ := hs n
      refine ⟨N, fun m hm k hk => ?_⟩
      rw [dist_eq_norm]
      refine lt_of_le_of_lt ((coe_le_normV_iff p (s m - s k) n).1 (hN m hm k hk)) ?_
      rwa [Real.rpow_neg (by linarith), Real.rpow_natCast, ← inv_pow]
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨x, fun r => ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hx ((p : ℝ) ^ (-r))
      (Real.rpow_pos_of_pos (by linarith) _)
    refine ⟨N, fun n hn => (coe_le_normV_iff p _ r).2 ?_⟩
    rw [← dist_eq_norm]
    exact (hN n hn).le
  v_smul g x := by
    by_cases hx : x = 0
    · simp [hx]
    have hgx : g • x ≠ 0 := by rwa [← norm_ne_zero_iff, hG, norm_ne_zero_iff]
    rw [normV_of_ne p hx, normV_of_ne p hgx, hG]
  continuous_orbit x r := by
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    refine Filter.mem_of_superset
      (hcont x _ (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < p) (-r)))
      fun g hg => (coe_le_normV_iff p _ r).2 hg

end ComplementaryLemmas.TateSen
