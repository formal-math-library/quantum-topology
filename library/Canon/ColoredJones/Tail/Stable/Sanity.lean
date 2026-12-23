/-
Tests of the convergence and the stability of sequences of Laurent series.
-/
import Canon.ColoredJones.Tail.Stable
import Canon.Lemmas.ColoredJones.Tail.Stability
import Mathlib.RingTheory.LaurentSeries

/-!
# Tests of stable sequences

* Convergence: `q ^ n` tends to `0`, `q ^ (-n ^ 2)` does not, and the definition is the one of
  the source, a bound below together with eventually constant coefficients; limits are unique.
* Stability: the numerators `1 - q ^ (n + 1)` of the values of the unknot are stable with the
  limits `1, -1, 0, 0, …`; `(-1) ^ n * q ^ (n + 1)` is `0`-stable and not `1`-stable;
  `(-1) ^ n` is not `0`-stable; `q ^ (j * (n + 1))` has the limit `1` at the place `j`.
* Finite sums and products: sums of stable sequences are stable, and so are products, degrees
  bounded below.
* The limits of a sequence of power series may have poles: `q ^ n` has the `1`-limit `q ^ (-1)`.
* Series `∑ a m * q ^ (m * (n + 1))` are stable with the limits `a m`: the source's example, with
  `1 / (1 - q ^ (n + 1))` as an instance.
* A `k`-stable sequence is `j`-stable for `j ≤ k`, and its limits up to `k` are unique.
-/

namespace QSeries

namespace StableSanity

open Filter

open scoped LaurentSeries

/-- The powers `q ^ n` tend to `0`. -/
theorem qTendsto_single_atTop : QTendsto (fun n : ℕ => (HahnSeries.single (n : ℤ) 1 : ℤ⸨X⸩)) 0 := by
  intro d
  filter_upwards [eventually_ge_atTop d.toNat] with n hn i hi
  rw [HahnSeries.coeff_single_of_ne (by omega), HahnSeries.coeff_zero]

/-- The powers `q ^ (-n ^ 2)` do not tend to `0`, although each coefficient does. -/
theorem not_qTendsto_single_neg_sq :
    ¬ QTendsto (fun n : ℕ => (HahnSeries.single (-(n : ℤ) ^ 2) 1 : ℤ⸨X⸩)) 0 := by
  intro h
  obtain ⟨n, hn, h1⟩ := ((h 1).and (eventually_ge_atTop 0)).exists
  have h2 := hn (-(n : ℤ) ^ 2) (by nlinarith)
  simp at h2

open WithZero Topology in
/-- Over a field the convergence is that of the `q`-adic topology of Mathlib's Laurent series. -/
theorem qTendsto_iff_tendsto {K : Type*} [Field K] (f : ℕ → K⸨X⸩) (g : K⸨X⸩) :
    QTendsto f g ↔ Tendsto f atTop (𝓝 g) := by
  constructor
  · intro h
    rw [tendsto_def]
    intro U hU
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds.1 hU
    set D : ℤ := -(log (MonoidWithZeroHom.ValueGroup₀.embedding γ.1) - 1) with hD
    refine (h D).mono fun n hn => hγ ?_
    show Valued.v.restrict (f n - g) < γ.1
    rw [Valued.v.restrict_lt_iff_lt_embedding]
    refine lt_of_le_of_lt ((LaurentSeries.valuation_le_iff_coeff_lt_eq_zero K (D := D)).2 fun i hi => ?_) ?_
    · rw [HahnSeries.coeff_sub, hn i hi, sub_self]
    · rw [← lt_log_iff_exp_lt (by simp), hD]
      simp
  · intro h d
    have hv : Valued.v.restrict (HahnSeries.single d (1 : K) : K⸨X⸩) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact HahnSeries.single_ne_zero one_ne_zero
    have hU := ((Valued.isOpen_closedBall K⸨X⸩ hv).preimage
      (continuous_id.sub (continuous_const (y := g)))).mem_nhds (x := g) (by simp)
    refine (h.eventually hU).mono fun n hn i hi => ?_
    refine LaurentSeries.eq_coeff_of_valuation_sub_lt K (d := d) ?_ hi
    rw [← LaurentSeries.valuation_single_zpow K d]
    exact (Valuation.restrict_le_iff Valued.v).1 hn

/-- Convergence is the one of the source: the degrees of the series are bounded below together
and every coefficient is eventually that of the limit. -/
theorem qTendsto_iff (f : ℕ → ℤ⸨X⸩) (g : ℤ⸨X⸩) :
    QTendsto f g ↔ (∃ C : ℤ, ∀ n, ∀ i < C, (f n).coeff i = 0) ∧
      ∀ j : ℤ, ∀ᶠ n in atTop, (f n).coeff j = g.coeff j := by
  constructor
  · intro h
    refine ⟨?_, fun j => (h (j + 1)).mono fun n hn => hn j (lt_add_one j)⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h g.order)
    refine ⟨(insert g.order ((Finset.range N).image fun n => (f n).order)).min'
      (Finset.insert_nonempty _ _), fun n i hi => ?_⟩
    rw [Finset.lt_min'_iff] at hi
    rcases lt_or_ge n N with hn | hn
    · exact HahnSeries.coeff_eq_zero_of_lt_order
        (hi _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.2 hn))))
    · rw [hN n hn i (hi _ (Finset.mem_insert_self _ _))]
      exact HahnSeries.coeff_eq_zero_of_lt_order (hi _ (Finset.mem_insert_self _ _))
  · rintro ⟨⟨C, hC⟩, h⟩ d
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h d)
    have h1 : ∀ᶠ n in atTop, ∀ i ∈ Finset.Ico C d, (f n).coeff i = g.coeff i :=
      (Finset.eventually_all _).2 fun i _ => h i
    filter_upwards [h1] with n hn i hi
    rcases lt_or_ge i C with hiC | hiC
    · obtain ⟨m, hm⟩ := (h i).exists
      rw [hC n i hiC, ← hm, hC m i hiC]
    · exact hn i (Finset.mem_Ico.2 ⟨hiC, hi⟩)

/-- A sequence has at most one limit. -/
theorem qTendsto_unique {f : ℕ → ℤ⸨X⸩} {g g' : ℤ⸨X⸩} (h : QTendsto f g) (h' : QTendsto f g') :
    g = g' := by
  ext i
  obtain ⟨n, hn, hn'⟩ := ((h (i + 1)).and (h' (i + 1))).exists
  rw [← hn i (lt_add_one i), hn' i (lt_add_one i)]

/-- A constant sequence tends to its value. -/
theorem qTendsto_const (g : ℤ⸨X⸩) : QTendsto (fun _ => g) g :=
  fun _ => Eventually.of_forall fun _ _ _ => rfl

/-- The error of order `1` written out. -/
theorem stabilityRemainder_one (f Φ : ℕ → ℤ⸨X⸩) (n : ℕ) :
    stabilityRemainder f Φ 1 n =
      HahnSeries.single (-(n + 1 : ℤ)) 1 *
        (f n - (Φ 0 + Φ 1 * HahnSeries.single (n + 1 : ℤ) 1)) := by
  simp [stabilityRemainder, Finset.sum_range_succ]

/-- The error of order `0` is the difference with the limit. -/
theorem stabilityRemainder_zero (f Φ : ℕ → ℤ⸨X⸩) (n : ℕ) :
    stabilityRemainder f Φ 0 n = f n - Φ 0 := by
  simp [stabilityRemainder]

/-- The numerators `1 - q ^ (n + 1)` of the values of the unknot, divided by their lowest
monomials, are stable with the limits `1, -1, 0, 0, …`. -/
theorem isStableWith_unknot :
    IsStableWith (fun n => (1 - HahnSeries.single ((n + 1 : ℕ) : ℤ) 1 : ℤ⸨X⸩))
      (fun j => if j = 0 then 1 else if j = 1 then -1 else 0) := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro d
    filter_upwards [eventually_ge_atTop d.toNat] with n hn i hi
    rw [stabilityRemainder_zero]
    simp only [if_true, HahnSeries.coeff_sub', Pi.sub_apply, HahnSeries.coeff_zero]
    rw [HahnSeries.coeff_single_of_ne (by push_cast; omega)]
    simp
  · intro d
    refine Eventually.of_forall fun n i _ => ?_
    have e : ∀ n : ℕ, ∑ j ∈ Finset.range (k + 1),
        (if j = 0 then (1 : ℤ⸨X⸩) else if j = 1 then -1 else 0) *
          HahnSeries.single ((j * (n + 1) : ℕ) : ℤ) (1 : ℤ) =
        1 - HahnSeries.single ((n + 1 : ℕ) : ℤ) 1 := by
      intro n
      rw [← Finset.sum_subset (Finset.range_subset_range.2 (show 2 ≤ k + 1 by omega))
        fun j _ hj => by
          rw [Finset.mem_range] at hj
          rw [if_neg (by omega), if_neg (by omega), zero_mul]]
      rw [Finset.sum_range_succ, Finset.sum_range_one, zero_mul, Nat.cast_zero, if_pos rfl,
        if_neg one_ne_zero, if_pos rfl, one_mul, one_mul, neg_one_mul, sub_eq_add_neg]
      rfl
    simp only [stabilityRemainder, e, sub_self, mul_zero]

/-- The numerators for the unknot are stable. -/
theorem isStable_unknot :
    IsStable (fun n => (1 - HahnSeries.single ((n + 1 : ℕ) : ℤ) 1 : ℤ⸨X⸩)) :=
  fun k => ⟨_, isStableWith_unknot k⟩

/-- Stability with given limits implies stability. -/
theorem isStable_of_isStableWith {f Φ : ℕ → ℤ⸨X⸩} (h : IsStableWith f Φ) : IsStable f :=
  fun k => ⟨Φ, h k⟩

/-- The limit at the place `0` is the limit of the sequence. -/
theorem qTendsto_of_isStableWith {f Φ : ℕ → ℤ⸨X⸩} (h : IsStableWith f Φ) : QTendsto f (Φ 0) := by
  intro d
  filter_upwards [h 0 d] with n hn i hi
  have := hn i hi
  rwa [stabilityRemainder_zero, HahnSeries.coeff_sub', Pi.sub_apply, HahnSeries.coeff_zero,
    sub_eq_zero] at this

/-- The sequence `(-1) ^ n * q ^ (n + 1)` is `0`-stable. -/
theorem isKStable_zero_alternating :
    IsKStable (fun n => (HahnSeries.single ((n + 1 : ℕ) : ℤ) ((-1) ^ n) : ℤ⸨X⸩)) 0 := by
  refine ⟨0, fun d => ?_⟩
  filter_upwards [eventually_ge_atTop d.toNat] with n hn i hi
  rw [stabilityRemainder_zero, Pi.zero_apply, sub_zero, HahnSeries.coeff_zero,
    HahnSeries.coeff_single_of_ne (by push_cast; omega)]

/-- The sequence `(-1) ^ n * q ^ (n + 1)` is not `1`-stable, hence not stable. -/
theorem not_isKStable_one_alternating :
    ¬ IsKStable (fun n => (HahnSeries.single ((n + 1 : ℕ) : ℤ) ((-1) ^ n) : ℤ⸨X⸩)) 1 := by
  rintro ⟨Φ, h⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h 1)
  set M : ℕ := max N (-(Φ 0).order).toNat with hM
  have key : ∀ n, M ≤ n → ((-1) ^ n : ℤ) = (Φ 0).coeff (n + 1 : ℤ) + (Φ 1).coeff 0 := by
    intro n hn
    have h1 := hN n (le_trans (le_max_left _ _) hn) 0 one_pos
    rw [stabilityRemainder_one, HahnSeries.coeff_zero, mul_sub, mul_add, HahnSeries.single_mul_single,
      mul_left_comm, HahnSeries.single_mul_single, HahnSeries.coeff_sub', Pi.sub_apply,
      HahnSeries.coeff_add', Pi.add_apply] at h1
    simp only [neg_add_cancel, one_mul, mul_one, Nat.cast_add, Nat.cast_one,
      HahnSeries.single_zero_one, HahnSeries.coeff_single_same] at h1
    have h2 : (HahnSeries.single (-(n + 1 : ℤ)) (1 : ℤ) * Φ 0).coeff 0 = (Φ 0).coeff (n + 1 : ℤ) := by
      have := HahnSeries.coeff_single_mul_add (r := (1 : ℤ)) (x := Φ 0) (a := (n + 1 : ℤ))
        (b := -(n + 1 : ℤ))
      rw [add_neg_cancel, one_mul] at this
      exact this
    linarith
  have h0 : ∀ n, (N : ℕ) ≤ n → ∀ i : ℤ, i < 0 → (Φ 0).coeff (i + (n + 1)) +
      (Φ 1).coeff i = 0 := by
    intro n hn i hi
    have h1 := hN n hn i (lt_trans hi one_pos)
    rw [stabilityRemainder_one, HahnSeries.coeff_zero, mul_sub, mul_add, HahnSeries.single_mul_single,
      mul_left_comm, HahnSeries.single_mul_single, HahnSeries.coeff_sub', Pi.sub_apply,
      HahnSeries.coeff_add', Pi.add_apply] at h1
    simp only [neg_add_cancel, one_mul, mul_one, Nat.cast_add, Nat.cast_one,
      HahnSeries.single_zero_one] at h1
    rw [HahnSeries.coeff_single_of_ne hi.ne] at h1
    have h2 : (HahnSeries.single (-(n + 1 : ℤ)) (1 : ℤ) * Φ 0).coeff i =
        (Φ 0).coeff (i + (n + 1)) := by
      have := HahnSeries.coeff_single_mul_add (r := (1 : ℤ)) (x := Φ 0) (a := i + (n + 1 : ℤ))
        (b := -(n + 1 : ℤ))
      rw [add_neg_cancel_right, one_mul] at this
      exact this
    linarith
  set i₀ : ℤ := min ((Φ 1).order - 1) (-1) with hi₀
  have hz : ∀ m : ℤ, (N : ℤ) + 1 + i₀ ≤ m → (Φ 0).coeff m = 0 := by
    intro m hm
    have h1 := h0 (m - i₀ - 1).toNat (by omega) i₀ (by omega)
    rw [HahnSeries.coeff_eq_zero_of_lt_order (x := Φ 1) (i := i₀) (by omega), add_zero] at h1
    convert h1 using 2
    omega
  have k1 := key M le_rfl
  have k2 := key (M + 1) (Nat.le_succ M)
  rw [hz _ (by omega), zero_add] at k1
  rw [hz _ (by push_cast; omega), zero_add, pow_succ] at k2
  have hsq : ((-1) ^ M : ℤ) * (-1) ^ M = 1 := by rw [← mul_pow]; simp
  nlinarith

/-- The constant sequence `(-1) ^ n` is not `0`-stable. -/
theorem not_isKStable_zero_sign :
    ¬ IsKStable (fun n => (HahnSeries.single (0 : ℤ) ((-1) ^ n) : ℤ⸨X⸩)) 0 := by
  rintro ⟨Φ, h⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h 1)
  have h1 := hN N le_rfl 0 one_pos
  have h2 := hN (N + 1) (Nat.le_succ N) 0 one_pos
  simp only [stabilityRemainder_zero, HahnSeries.coeff_sub', Pi.sub_apply, HahnSeries.coeff_zero,
    HahnSeries.coeff_single_same, pow_succ] at h1 h2
  have hsq : ((-1) ^ N : ℤ) * (-1) ^ N = 1 := by rw [← mul_pow]; simp
  nlinarith

/-- The sum of two stable sequences is stable, with the sums of the limits. -/
theorem isStableWith_add {f g Φ Ψ : ℕ → ℤ⸨X⸩} (hf : IsStableWith f Φ) (hg : IsStableWith g Ψ) :
    IsStableWith (f + g) (Φ + Ψ) := by
  intro k d
  filter_upwards [hf k d, hg k d] with n hn hn' i hi
  have e : stabilityRemainder (f + g) (Φ + Ψ) k n =
      stabilityRemainder f Φ k n + stabilityRemainder g Ψ k n := by
    simp only [stabilityRemainder, Pi.add_apply, add_mul, Finset.sum_add_distrib, ← mul_add]
    congr 1
    abel
  rw [e, HahnSeries.coeff_add', Pi.add_apply, hn i hi, hn' i hi]
  simp

/-- The sum of two `k`-stable sequences is `k`-stable. -/
theorem isKStable_add {f g : ℕ → ℤ⸨X⸩} {k : ℕ} (hf : IsKStable f k) (hg : IsKStable g k) :
    IsKStable (f + g) k :=
  (ColoredJones.Tail.isKStable_iff k).2 (((ColoredJones.Tail.isKStable_iff k).1 hf).add
    ((ColoredJones.Tail.isKStable_iff k).1 hg))

/-- The product of two `k`-stable sequences is `k`-stable when the degrees of one of them are
bounded below, as they are for power series. -/
theorem isKStable_mul {f g : ℕ → ℤ⸨X⸩} {k : ℕ} {B : ℤ} (hf : IsKStable f k) (hg : IsKStable g k)
    (hB : ∀ n, ∀ i < B, (g n).coeff i = 0) : IsKStable (f * g) k :=
  (ColoredJones.Tail.isKStable_iff k).2 (((ColoredJones.Tail.isKStable_iff k).1 hf).mul
    ((ColoredJones.Tail.isKStable_iff k).1 hg) hB)

/-- The error of order `0` at the first place for the constant `1` and no limit is `1`. -/
theorem stabilityRemainder_first :
    stabilityRemainder (fun _ => (1 : ℤ⸨X⸩)) (fun _ => 0) 0 0 = 1 := by
  simp [stabilityRemainder]

/-- The error of order `1` at the second place for the constant `1` and no limit is `q ^ (-2)`. -/
theorem stabilityRemainder_second :
    stabilityRemainder (fun _ => (1 : ℤ⸨X⸩)) (fun _ => 0) 1 1 = HahnSeries.single (-2) 1 := by
  simp [stabilityRemainder]

/-- The sequence `(-1) ^ n * q ^ (n + 1)` is not stable, although it is `0`-stable. -/
theorem not_isStable_alternating :
    ¬ IsStable (fun n => (HahnSeries.single ((n + 1 : ℕ) : ℤ) ((-1) ^ n) : ℤ⸨X⸩)) :=
  fun h => not_isKStable_one_alternating (h 1)

/-- The limit `0` of `(-1) ^ n * q ^ (n + 1)` does not make it stable. -/
theorem not_isStableWith_alternating :
    ¬ IsStableWith (fun n => (HahnSeries.single ((n + 1 : ℕ) : ℤ) ((-1) ^ n) : ℤ⸨X⸩))
      (fun _ => 0) :=
  fun h => not_isKStable_one_alternating ⟨_, h 1⟩

/-- A `k`-stable sequence is `j`-stable for every `j ≤ k`. -/
theorem isKStable_of_le {f : ℕ → ℤ⸨X⸩} {j k : ℕ} (hjk : j ≤ k) (h : IsKStable f k) :
    IsKStable f j :=
  let ⟨Φ, hΦ⟩ := h
  ⟨Φ, ColoredJones.Tail.qTendsto_stabilityRemainder_mono hjk hΦ⟩

/-- The limits of a `k`-stable sequence up to `k` are unique. -/
theorem limits_unique {f Φ Ψ : ℕ → ℤ⸨X⸩} {k : ℕ}
    (hΦ : QTendsto (stabilityRemainder f Φ k) 0) (hΨ : QTendsto (stabilityRemainder f Ψ k) 0) :
    ∀ j ≤ k, Φ j = Ψ j :=
  ColoredJones.Tail.eq_of_qTendsto hΦ hΨ

/-- A stable sequence has one sequence of limits. -/
theorem isStableWith_unique {f Φ Ψ : ℕ → ℤ⸨X⸩} (h : IsStableWith f Φ) (h' : IsStableWith f Ψ) :
    Φ = Ψ :=
  funext fun j => limits_unique (h j) (h' j) j le_rfl

/-- A stable sequence has one sequence of limits for all orders, and only one. -/
theorem existsUnique_isStableWith {f : ℕ → ℤ⸨X⸩} (h : IsStable f) :
    ∃! Φ, IsStableWith f Φ :=
  (ColoredJones.Tail.isStable_limits fun k => (ColoredJones.Tail.isKStable_iff k).1 (h k)).2.1

/-- The numerators for the unknot are not stable with the limits `1, 0, 0, …`, although these
exhibit `0`-stability: the limit at the place `1` is `-1`. -/
theorem not_isStableWith_unknot_truncated :
    ¬ IsStableWith (fun n => (1 - HahnSeries.single ((n + 1 : ℕ) : ℤ) 1 : ℤ⸨X⸩))
      (fun j => if j = 0 then 1 else 0) := by
  intro h
  have h1 := limits_unique (h 1) (isStableWith_unknot 1) 1 le_rfl
  have h2 := congrArg (fun x : ℤ⸨X⸩ => x.coeff (0 : ℤ)) h1
  simp [HahnSeries.coeff_one] at h2

/-- The powers `q ^ (j * (n + 1))` are stable with the limit `1` at the place `j` and `0` at
every other place. -/
theorem isStableWith_single (j : ℕ) :
    IsStableWith (fun n => (HahnSeries.single ((j * (n + 1) : ℕ) : ℤ) 1 : ℤ⸨X⸩))
      (fun i => if i = j then 1 else 0) := by
  intro k d
  rcases lt_or_ge k j with hk | hk
  · filter_upwards [eventually_ge_atTop d.toNat] with n hn i hi
    have e : ∑ x ∈ Finset.range (k + 1), (if x = j then (1 : ℤ⸨X⸩) else 0) *
        HahnSeries.single ((x * (n + 1) : ℕ) : ℤ) (1 : ℤ) = 0 :=
      Finset.sum_eq_zero fun x hx => by
        rw [Finset.mem_range] at hx; rw [if_neg (by omega), zero_mul]
    rw [stabilityRemainder, e, sub_zero, HahnSeries.single_mul_single, mul_one,
      HahnSeries.coeff_zero, HahnSeries.coeff_single_of_ne]
    have : k * (n + 1) + (n + 1) ≤ j * (n + 1) := by nlinarith
    omega
  · refine Eventually.of_forall fun n i _ => ?_
    have e : ∑ x ∈ Finset.range (k + 1), (if x = j then (1 : ℤ⸨X⸩) else 0) *
        HahnSeries.single ((x * (n + 1) : ℕ) : ℤ) (1 : ℤ) =
        HahnSeries.single ((j * (n + 1) : ℕ) : ℤ) (1 : ℤ) := by
      rw [Finset.sum_eq_single j (fun x _ hx => by rw [if_neg hx, zero_mul])
        (fun hx => absurd (Finset.mem_range.2 (by omega)) hx), if_pos rfl, one_mul]
    rw [stabilityRemainder, e, sub_self, mul_zero]

/-- The limit at the place `2` of `q ^ (2 * (n + 1))` is `1`: it is no stable sequence with all
limits `0`. -/
theorem not_isStableWith_single_two_zero :
    ¬ IsStableWith (fun n => (HahnSeries.single ((2 * (n + 1) : ℕ) : ℤ) 1 : ℤ⸨X⸩)) (fun _ => 0) :=
  fun h => by
    have h1 := congrArg (fun x : ℤ⸨X⸩ => x.coeff (0 : ℤ))
      (congrFun (isStableWith_unique h (isStableWith_single 2)) 2)
    simp [HahnSeries.coeff_one] at h1

/-- The powers `q ^ n` are `k`-stable for every `k` with the Laurent limits `0, q ^ (-1), 0, …`:
the limits of a sequence of power series need not be power series. -/
theorem isStableWith_powers :
    IsStableWith (fun n => (HahnSeries.single (n : ℤ) 1 : ℤ⸨X⸩))
      (fun j => if j = 1 then HahnSeries.single (-1) 1 else 0) := by
  intro k d
  have e : ∀ n : ℕ, ∀ j : ℕ, (if j = 1 then (HahnSeries.single (-1) 1 : ℤ⸨X⸩) else 0) *
      HahnSeries.single ((j * (n + 1) : ℕ) : ℤ) 1 =
      if j = 1 then HahnSeries.single (n : ℤ) 1 else 0 := by
    intro n j
    split_ifs with h
    · subst h; simp [HahnSeries.single_mul_single]
    · simp
  filter_upwards [eventually_ge_atTop d.toNat] with n hn i hi
  simp only [stabilityRemainder, Finset.sum_congr rfl fun j _ => e n j, Finset.sum_ite_eq',
    Finset.mem_range]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [HahnSeries.coeff_single_of_ne (show i ≠ (n : ℤ) by omega)]
  · simp [show 1 < k + 1 by omega]

/-- The limit at the place `1` of a stable sequence of power series may have a pole. -/
theorem isKStable_one_powers :
    IsKStable (fun n => (HahnSeries.single (n : ℤ) 1 : ℤ⸨X⸩)) 1 :=
  ⟨_, isStableWith_powers 1⟩

/-- **The source's example**: if `f n` is the sum of the `a m * q ^ (m * (n + 1))`, the degrees of
`a m` being at least `-m * t`, so that `f n` agrees with each partial sum below the degree of the
first term left out, then `f` is stable and its limits are the `a m`. -/
theorem isStableWith_adequate {a f : ℕ → ℤ⸨X⸩} {t : ℕ}
    (hf : ∀ n, t ≤ n → ∀ M : ℕ, ∀ i : ℤ, i < (M + 1) * ((n : ℤ) + 1 - t) →
      (f n).coeff i =
        (∑ m ∈ Finset.range (M + 1), a m * HahnSeries.single ((m * (n + 1) : ℕ) : ℤ) 1).coeff i) :
    IsStableWith f a := by
  intro k
  refine (ColoredJones.Tail.qTendsto_stabilityRemainder_iff a k).2 fun d => ?_
  filter_upwards [eventually_ge_atTop (max t (d + (k + 1) * t).toNat)] with n hn i hi
  have hle : d + (k + 1) * (t : ℤ) ≤ n := by
    have h := (le_max_right _ _).trans hn
    omega
  rw [HahnSeries.coeff_sub, sub_eq_zero, hf n ((le_max_left _ _).trans hn) k i (by nlinarith)]
  simp [ColoredJones.Tail.qPow]

/-- The series `1 / (1 - q ^ (n + 1))`, the sum of the `q ^ (m * (n + 1))`, form a stable sequence
all of whose limits are `1`: the associated series is `1 / (1 - x)`. -/
theorem isStableWith_geometric :
    IsStableWith (fun n => (HahnSeries.ofPowerSeries ℤ ℤ)
      (PowerSeries.mk fun i => if n + 1 ∣ i then 1 else 0)) fun _ => 1 := by
  refine isStableWith_adequate (t := 0) fun n _ M i hi => ?_
  simp only [one_mul, HahnSeries.coeff_sum, HahnSeries.coeff_single]
  obtain ⟨j, rfl⟩ | hneg := em (∃ j : ℕ, (j : ℤ) = i)
  · rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mk]
    split_ifs with hd
    · obtain ⟨c, rfl⟩ := hd
      have hc : c < M + 1 := by
        push_cast at hi
        nlinarith
      refine ((Finset.sum_eq_single c (fun m _ hm => if_neg fun h => hm ?_)
        (fun h => absurd (Finset.mem_range.2 hc) h)).trans (if_pos (by push_cast; ring))).symm
      refine (Nat.eq_of_mul_eq_mul_left n.succ_pos ?_).symm
      rw [mul_comm _ m]
      exact_mod_cast h
    · refine (Finset.sum_eq_zero fun m _ => if_neg fun h => hd ⟨m, ?_⟩).symm
      rw [mul_comm (n + 1)]
      exact_mod_cast h
  · have : i < 0 := by
      by_contra h
      exact hneg ⟨i.toNat, Int.toNat_of_nonneg (by omega)⟩
    refine Eq.trans ?_ (Finset.sum_eq_zero fun m _ => if_neg (by omega)).symm
    rw [HahnSeries.ofPowerSeries_apply]
    exact HahnSeries.embDomain_of_notMem_range fun ⟨j, hj⟩ => by
      have hj' : (j : ℤ) = i := hj
      omega

end StableSanity

end QSeries
