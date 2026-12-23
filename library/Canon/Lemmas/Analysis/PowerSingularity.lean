/-
Integrability on bounded intervals of power singularities and of their products with factors
`1 + |t - c| ^ (-θ)`.
-/
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Power singularities on bounded intervals

The function `t ↦ |t - c| ^ r` is integrable on bounded intervals for `r > -1`.  This file adds
the products that occur when an iterated integral is bounded by a product of functions of one
variable: a power singularity times a product of factors `1 + |t - c| ^ (-θ)` with small `θ`.

## Main definitions and results

* `PowerSingularity.integrableOn_abs_sub_rpow`: `|t - c| ^ r` is integrable on bounded intervals
  for `r > -1`.
* `PowerSingularity.guardProd θ lev act`: the product over the indices `p` with `act p` of the
  factors `1 + |t - lev p| ^ (-θ)`.
* `PowerSingularity.integrableOn_guardProd_pow_three`: its cube is integrable on bounded
  intervals when `θ` times three times the number of indices is less than one.
* `PowerSingularity.integrableOn_rpow_mul_guardProd`: so is its product with an inverse square
  root singularity at any point.
* `PowerSingularity.integrableOn_tip_mul_guardProd`: so is its product with a singularity
  `|t - c| ^ (θ - 1)`, `0 < θ ≤ 1`, at a point `c` different from the points of the factors.
-/

open MeasureTheory Set

noncomputable section

namespace PowerSingularity

/-- The function `t ↦ |t - c| ^ r` is integrable on bounded intervals when `r > -1`. -/
theorem integrableOn_abs_sub_rpow {r : ℝ} (hr : -1 < r) (c A B : ℝ) :
    IntegrableOn (fun t : ℝ => |t - c| ^ r) (Ioo A B) := by
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ Ioo A B ⊆ Ioc (c - R) c ∪ Ioc c (c + R) := by
    refine ⟨|A - c| + |B - c| + 1, by positivity, fun t ht => ?_⟩
    have h1 := neg_abs_le (A - c)
    have h2 := le_abs_self (B - c)
    rcases le_or_gt t c with h | h
    · exact Or.inl ⟨by linarith [ht.1, abs_nonneg (B - c)], h⟩
    · exact Or.inr ⟨h, by linarith [ht.2, abs_nonneg (A - c)]⟩
  have hbase : IntervalIntegrable (fun x : ℝ => x ^ r) volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' hr
  have h1 : IntegrableOn (fun t : ℝ => |t - c| ^ r) (Ioc c (c + R)) := by
    have h := hbase.comp_sub_right c
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith), zero_add, add_comm] at h
    refine h.congr_fun (fun t ht => ?_) measurableSet_Ioc
    simp only
    rw [abs_of_pos (sub_pos.2 ht.1)]
  have h2 : IntegrableOn (fun t : ℝ => |t - c| ^ r) (Ioc (c - R) c) := by
    have h := (hbase.comp_sub_left c).symm
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith), sub_zero] at h
    refine h.congr_fun (fun t ht => ?_) measurableSet_Ioc
    simp only
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)]
  exact (h2.union h1).mono_set hR

/-- The function `t ↦ |t - c| ^ r` is measurable. -/
theorem measurable_abs_sub_rpow (c r : ℝ) : Measurable fun t : ℝ => |t - c| ^ r :=
  (continuous_abs.measurable.comp (measurable_id.sub measurable_const)).pow_const r

/-- Each factor of `guardProd` is at least one. -/
theorem one_le_guardFactor {P : Type*} (θ : ℝ) (lev : P → ℝ) (act : P → Prop)
    [DecidablePred act] (p : P) (t : ℝ) : 1 ≤ if act p then 1 + |t - lev p| ^ (-θ) else 1 := by
  split_ifs
  · exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
  · exact le_refl 1

variable {P : Type*} [Fintype P]

/-- The product, over the indices `p` with `act p`, of the factors `1 + |t - lev p| ^ (-θ)`. -/
def guardProd (θ : ℝ) (lev : P → ℝ) (act : P → Prop) [DecidablePred act] (t : ℝ) : ℝ :=
  ∏ p, if act p then 1 + |t - lev p| ^ (-θ) else 1

variable {θ : ℝ} {lev : P → ℝ} {act : P → Prop} [DecidablePred act]

/-- The product `guardProd` is at least one. -/
theorem one_le_guardProd (θ : ℝ) (lev : P → ℝ) (act : P → Prop) [DecidablePred act] (t : ℝ) :
    1 ≤ guardProd θ lev act t := by
  have h := Finset.prod_le_prod (s := Finset.univ) (f := fun _ : P => (1 : ℝ))
    (g := fun p => if act p then 1 + |t - lev p| ^ (-θ) else 1) (fun _ _ => zero_le_one)
    fun p _ => one_le_guardFactor θ lev act p t
  rw [Finset.prod_const_one] at h
  exact h

/-- The product `guardProd` is a measurable function. -/
theorem measurable_guardProd (θ : ℝ) (lev : P → ℝ) (act : P → Prop) [DecidablePred act] :
    Measurable (guardProd θ lev act) := by
  unfold guardProd
  refine Finset.measurable_prod _ fun p _ => ?_
  by_cases hp : act p
  · simp only [hp, if_true]
    exact measurable_const.add (measurable_abs_sub_rpow _ _)
  · simp only [hp, if_false]
    exact measurable_const

/-- The cube of `guardProd` is integrable on bounded intervals, when `θ` times three times the
number of indices is less than one. -/
theorem integrableOn_guardProd_pow_three (hθP : θ * (3 * Fintype.card P) < 1)
    (lev : P → ℝ) (act : P → Prop) [DecidablePred act] (A B : ℝ) :
    IntegrableOn (fun t => guardProd θ lev act t ^ 3) (Ioo A B) := by
  set N := Fintype.card P with hN
  have hmeas : AEStronglyMeasurable (fun t => guardProd θ lev act t ^ 3)
      (volume.restrict (Ioo A B)) :=
    ((measurable_guardProd θ lev act).pow_const 3).aestronglyMeasurable
  have hdom : IntegrableOn (fun t : ℝ => (1 : ℝ) + ∑ p : P,
      (2 ^ (3 * N) + 2 ^ (3 * N) * |t - lev p| ^ (-(θ * (3 * N))))) (Ioo A B) := by
    refine (continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self).add ?_
    refine integrable_finsetSum _ fun p _ => ?_
    refine (continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self).add ?_
    exact (integrableOn_abs_sub_rpow (by linarith) (lev p) A B).const_mul _
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun t => ?_)
  have hnn : 0 ≤ guardProd θ lev act t ^ 3 :=
    pow_nonneg (zero_le_one.trans (one_le_guardProd θ lev act t)) 3
  rw [Real.norm_of_nonneg hnn]
  have hterm : ∀ p : P, 0 ≤ (2 : ℝ) ^ (3 * N) + 2 ^ (3 * N) * |t - lev p| ^ (-(θ * (3 * N))) :=
    fun p => add_nonneg (by positivity)
      (mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _))
  rcases isEmpty_or_nonempty P with hP | hP
  · have h1 : guardProd θ lev act t = 1 := by
      unfold guardProd
      simp
    rw [h1, one_pow]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => hterm p)
  · obtain ⟨q, -, hq⟩ := Finset.exists_max_image Finset.univ
      (fun p => if act p then 1 + |t - lev p| ^ (-θ) else 1) Finset.univ_nonempty
    set y := |t - lev q| ^ (-θ) with hy
    have hy0 : 0 ≤ y := Real.rpow_nonneg (abs_nonneg _) _
    have hxq : (if act q then 1 + |t - lev q| ^ (-θ) else 1) ≤ 1 + y := by
      split_ifs
      · exact le_refl _
      · exact le_add_of_nonneg_right hy0
    have h1 : guardProd θ lev act t ≤ (1 + y) ^ N := by
      unfold guardProd
      calc ∏ p, (if act p then 1 + |t - lev p| ^ (-θ) else 1)
          ≤ ∏ _p : P, (1 + y) := Finset.prod_le_prod
            (fun p _ => zero_le_one.trans (one_le_guardFactor θ lev act p t))
            fun p _ => (hq p (Finset.mem_univ p)).trans hxq
        _ = (1 + y) ^ N := by rw [Finset.prod_const, Finset.card_univ]
    have h2 : guardProd θ lev act t ^ 3 ≤ (1 + y) ^ (3 * N) := by
      calc guardProd θ lev act t ^ 3 ≤ ((1 + y) ^ N) ^ 3 :=
            pow_le_pow_left₀ (zero_le_one.trans (one_le_guardProd θ lev act t)) h1 3
        _ = (1 + y) ^ (3 * N) := by rw [← pow_mul, mul_comm]
    have h3 : (1 + y) ^ (3 * N) ≤ 2 ^ (3 * N) + 2 ^ (3 * N) * y ^ (3 * N) := by
      rcases le_or_gt y 1 with h | h
      · calc (1 + y) ^ (3 * N) ≤ 2 ^ (3 * N) :=
              pow_le_pow_left₀ (by linarith) (by linarith) _
          _ ≤ 2 ^ (3 * N) + 2 ^ (3 * N) * y ^ (3 * N) :=
              le_add_of_nonneg_right (mul_nonneg (by positivity) (pow_nonneg hy0 _))
      · calc (1 + y) ^ (3 * N) ≤ (2 * y) ^ (3 * N) :=
              pow_le_pow_left₀ (by linarith) (by linarith) _
          _ = 2 ^ (3 * N) * y ^ (3 * N) := mul_pow _ _ _
          _ ≤ 2 ^ (3 * N) + 2 ^ (3 * N) * y ^ (3 * N) := le_add_of_nonneg_left (by positivity)
    have h4 : y ^ (3 * N) = |t - lev q| ^ (-(θ * (3 * N))) := by
      rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      congr 1
      push_cast
      ring
    calc guardProd θ lev act t ^ 3 ≤ 2 ^ (3 * N) + 2 ^ (3 * N) * y ^ (3 * N) := h2.trans h3
      _ = 2 ^ (3 * N) + 2 ^ (3 * N) * |t - lev q| ^ (-(θ * (3 * N))) := by rw [h4]
      _ ≤ ∑ p : P, (2 ^ (3 * N) + 2 ^ (3 * N) * |t - lev p| ^ (-(θ * (3 * N)))) :=
          Finset.single_le_sum (f := fun p : P =>
            (2 : ℝ) ^ (3 * N) + 2 ^ (3 * N) * |t - lev p| ^ (-(θ * (3 * N))))
            (fun p _ => hterm p) (Finset.mem_univ q)
      _ ≤ 1 + ∑ p : P, (2 ^ (3 * N) + 2 ^ (3 * N) * |t - lev p| ^ (-(θ * (3 * N)))) :=
          le_add_of_nonneg_left zero_le_one

/-- The product `guardProd` is integrable on bounded intervals, when `θ` times three times the
number of indices is less than one. -/
theorem integrableOn_guardProd (hθP : θ * (3 * Fintype.card P) < 1)
    (lev : P → ℝ) (act : P → Prop) [DecidablePred act] (A B : ℝ) :
    IntegrableOn (guardProd θ lev act) (Ioo A B) := by
  refine (integrableOn_guardProd_pow_three hθP lev act A B).mono'
    (measurable_guardProd θ lev act).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  have h1 := one_le_guardProd θ lev act t
  rw [Real.norm_of_nonneg (zero_le_one.trans h1)]
  calc guardProd θ lev act t = guardProd θ lev act t ^ 1 := (pow_one _).symm
    _ ≤ guardProd θ lev act t ^ 3 := pow_le_pow_right₀ h1 (by norm_num)

/-- An inverse square root singularity times `guardProd` is integrable on bounded intervals,
when `θ` times three times the number of indices is less than one. -/
theorem integrableOn_rpow_mul_guardProd (hθP : θ * (3 * Fintype.card P) < 1)
    (lev : P → ℝ) (act : P → Prop) [DecidablePred act] (a A B : ℝ) :
    IntegrableOn (fun t => |t - a| ^ (-(1 / 2) : ℝ) * guardProd θ lev act t) (Ioo A B) := by
  have hmeas : AEStronglyMeasurable
      (fun t => |t - a| ^ (-(1 / 2) : ℝ) * guardProd θ lev act t) (volume.restrict (Ioo A B)) :=
    ((measurable_abs_sub_rpow _ _).mul (measurable_guardProd θ lev act)).aestronglyMeasurable
  have hdom : IntegrableOn (fun t : ℝ => |t - a| ^ (-(3 / 4) : ℝ) + guardProd θ lev act t ^ 3)
      (Ioo A B) :=
    (integrableOn_abs_sub_rpow (by norm_num) a A B).add
      (integrableOn_guardProd_pow_three hθP lev act A B)
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun t => ?_)
  set s := |t - a| ^ (-(1 / 4) : ℝ) with hs
  set G := guardProd θ lev act t with hG
  have hs0 : 0 ≤ s := Real.rpow_nonneg (abs_nonneg _) _
  have hG0 : 0 ≤ G := zero_le_one.trans (one_le_guardProd θ lev act t)
  have h2 : |t - a| ^ (-(1 / 2) : ℝ) = s ^ 2 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  have h3 : |t - a| ^ (-(3 / 4) : ℝ) = s ^ 3 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hG0), h2, h3]
  rcases le_total s G with h | h
  · calc s ^ 2 * G ≤ G ^ 2 * G := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs0 h 2) hG0
      _ = G ^ 3 := by ring
      _ ≤ s ^ 3 + G ^ 3 := le_add_of_nonneg_left (pow_nonneg hs0 3)
  · calc s ^ 2 * G ≤ s ^ 2 * s := mul_le_mul_of_nonneg_left h (pow_nonneg hs0 2)
      _ = s ^ 3 := by ring
      _ ≤ s ^ 3 + G ^ 3 := le_add_of_nonneg_right (pow_nonneg hG0 3)

/-- A singularity `|t - c| ^ (θ - 1)` times `guardProd` is integrable on bounded intervals, when
the point `c` is different from the points of the factors of the product. -/
theorem integrableOn_tip_mul_guardProd (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hθP : θ * (3 * Fintype.card P) < 1) (lev : P → ℝ) (act : P → Prop) [DecidablePred act]
    {c : ℝ} (hc : ∀ p, act p → lev p ≠ c) (A B : ℝ) :
    IntegrableOn (fun t => |t - c| ^ (θ - 1) * guardProd θ lev act t) (Ioo A B) := by
  have hmeas : AEStronglyMeasurable
      (fun t => |t - c| ^ (θ - 1) * guardProd θ lev act t) (volume.restrict (Ioo A B)) :=
    ((measurable_abs_sub_rpow _ _).mul (measurable_guardProd θ lev act)).aestronglyMeasurable
  -- the product is continuous at `c`, hence bounded near `c`
  have hcont : ContinuousAt (guardProd θ lev act) c := by
    unfold guardProd
    refine tendsto_finsetProd _ fun p _ => ?_
    by_cases hp : act p
    · simp only [hp, if_true]
      have h1 : ContinuousAt (fun t : ℝ => |t - lev p|) c :=
        (continuous_id.sub continuous_const).abs.continuousAt
      have h2 : |c - lev p| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 (hc p hp).symm)
      exact continuousAt_const.add (h1.rpow_const (Or.inl h2))
    · simp only [hp, if_false]
      exact continuousAt_const
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1 hcont 1 zero_lt_one
  set G₀ := guardProd θ lev act c + 1 with hG₀
  have hG₀0 : 0 ≤ G₀ := by
    have := one_le_guardProd θ lev act c
    linarith
  have hdom : IntegrableOn (fun t : ℝ => G₀ * |t - c| ^ (θ - 1) +
      δ ^ (θ - 1) * guardProd θ lev act t) (Ioo A B) :=
    ((integrableOn_abs_sub_rpow (by linarith) c A B).const_mul _).add
      ((integrableOn_guardProd hθP lev act A B).const_mul _)
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun t => ?_)
  have hG1 := one_le_guardProd θ lev act t
  have hρ0 : 0 ≤ |t - c| ^ (θ - 1) := Real.rpow_nonneg (abs_nonneg _) _
  rw [Real.norm_of_nonneg (mul_nonneg hρ0 (zero_le_one.trans hG1))]
  rcases lt_or_ge |t - c| δ with h | h
  · have h1 : guardProd θ lev act t ≤ G₀ := by
      have h2 := hδc (by rwa [Real.dist_eq])
      rw [Real.dist_eq] at h2
      have h3 := (abs_lt.1 h2).2
      linarith
    calc |t - c| ^ (θ - 1) * guardProd θ lev act t ≤ |t - c| ^ (θ - 1) * G₀ :=
          mul_le_mul_of_nonneg_left h1 hρ0
      _ = G₀ * |t - c| ^ (θ - 1) := mul_comm _ _
      _ ≤ G₀ * |t - c| ^ (θ - 1) + δ ^ (θ - 1) * guardProd θ lev act t :=
          le_add_of_nonneg_right
            (mul_nonneg (Real.rpow_nonneg hδ.le _) (zero_le_one.trans hG1))
  · have h1 : |t - c| ^ (θ - 1) ≤ δ ^ (θ - 1) :=
      Real.rpow_le_rpow_of_nonpos hδ h (by linarith)
    calc |t - c| ^ (θ - 1) * guardProd θ lev act t ≤ δ ^ (θ - 1) * guardProd θ lev act t :=
          mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hG1)
      _ ≤ G₀ * |t - c| ^ (θ - 1) + δ ^ (θ - 1) * guardProd θ lev act t :=
          le_add_of_nonneg_left (mul_nonneg hG₀0 hρ0)

end PowerSingularity
