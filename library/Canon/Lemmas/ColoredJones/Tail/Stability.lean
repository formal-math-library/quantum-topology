/-
Stable sequences: uniqueness and formulas for their limits, and the change of normalisation.
-/
import Canon.ColoredJones.Tail.Stable
import Canon.Lemmas.ColoredJones.Tail.PochhammerExpansion

/-!
# Limits of stable sequences

The truncated expansions of `Canon.Lemmas.ColoredJones.Tail.KExpansion` are compared with the
notion of a stable sequence.  The limits of a stable sequence are unique, serve all orders at
once, and are given by the iterated limit formula (`isStable_limits`).  Stability passes through
the change between the normalisations at the unknot (`IsKStable.changeNormalisation`),
and multiplies the series of the limits by `(1 - q) / (1 - x)`
(`one_sub_X_mul_mk_of_changeNormalisation`).
-/

open Finset HahnSeries Filter

open scoped LaurentSeries

namespace ColoredJones.Tail

variable {f : ℕ → LaurentSeries ℤ}

/-- The error of order `k` tends to zero exactly when the unshifted error vanishes below
`k * (n + 1) + d` for every `d`, eventually. -/
theorem qTendsto_stabilityRemainder_iff (Φ : ℕ → LaurentSeries ℤ) (k : ℕ) :
    QSeries.QTendsto (QSeries.stabilityRemainder f Φ k) 0 ↔
      ∀ d : ℤ, ∀ᶠ n : ℕ in atTop, VanishBelow (k * (n + 1) + d)
        (f n - ∑ j ∈ range (k + 1), Φ j * qPow (j * (n + 1))) := by
  have hc : ∀ (n : ℕ) (i : ℤ), (QSeries.stabilityRemainder f Φ k n).coeff i =
      (f n - ∑ j ∈ range (k + 1), Φ j * qPow (j * (n + 1))).coeff (i + k * (n + 1)) := by
    intro n i
    have h := HahnSeries.coeff_single_mul_add (r := (1 : ℤ))
      (x := f n - ∑ j ∈ range (k + 1), Φ j * qPow (j * (n + 1))) (a := i + k * ((n : ℤ) + 1))
      (b := -(k * ((n : ℤ) + 1)))
    rw [show i + (k : ℤ) * (n + 1) + -(k * (n + 1)) = i by ring, one_mul] at h
    rw [← h]
    simp only [QSeries.stabilityRemainder, qPow]
    push_cast
    rfl
  simp only [QSeries.QTendsto, hc, HahnSeries.coeff_zero, VanishBelow]
  refine forall_congr' fun d => ⟨fun h => h.mono fun n hn i hi => ?_, fun h => h.mono fun n hn i hi =>
    hn _ (by omega)⟩
  simpa using hn (i - k * (n + 1)) (by omega)

/-- The two forms of `k`-stability agree. -/
theorem isKStable_iff (k : ℕ) : QSeries.IsKStable f k ↔ IsKStable k f :=
  exists_congr fun Φ => qTendsto_stabilityRemainder_iff Φ k

/-- Every series has exponents bounded below. -/
theorem exists_vanishBelow (x : LaurentSeries ℤ) : ∃ D : ℤ, VanishBelow D x :=
  ⟨x.order, fun _ hi => coeff_eq_zero_of_lt_order hi⟩

/-- The coefficient of a series times a monomial. -/
theorem coeff_mul_qPow (x : LaurentSeries ℤ) (m i : ℤ) :
    (x * qPow m).coeff i = x.coeff (i - m) := by
  simpa [qPow] using HahnSeries.coeff_mul_single_add (r := (1 : ℤ)) (x := x) (a := i - m) (b := m)

/-- The series that exhibit `k`-stability are unique. -/
theorem eq_of_qTendsto {Φ Ψ : ℕ → LaurentSeries ℤ} {k : ℕ}
    (hΦ : QSeries.QTendsto (QSeries.stabilityRemainder f Φ k) 0)
    (hΨ : QSeries.QTendsto (QSeries.stabilityRemainder f Ψ k) 0) : ∀ j ≤ k, Φ j = Ψ j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    ext i
    choose D hD using fun l => exists_vanishBelow (Φ l - Ψ l)
    set E : ℤ := ∑ l ∈ range (k + 1), |D l|
    obtain ⟨n, hn1, hn2, hn3⟩ := (((qTendsto_stabilityRemainder_iff Φ k).1 hΦ (|i| + 1)).and
      (((qTendsto_stabilityRemainder_iff Ψ k).1 hΨ (|i| + 1)).and
        (eventually_ge_atTop (|i| + E).toNat))).exists
    have hjk : (j : ℤ) * ((n : ℤ) + 1) ≤ k * ((n : ℤ) + 1) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by omega)
    have h := (hn2.sub hn1) (i + j * ((n : ℤ) + 1)) (by have := le_abs_self i; omega)
    have e : (f n - ∑ l ∈ range (k + 1), Ψ l * qPow (l * (n + 1))) -
        (f n - ∑ l ∈ range (k + 1), Φ l * qPow (l * (n + 1))) =
        ∑ l ∈ range (k + 1), (Φ l - Ψ l) * qPow (l * (n + 1)) := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [e, coeff_sum, Finset.sum_eq_single j] at h
    · rw [coeff_mul_qPow, add_sub_cancel_right, coeff_sub, sub_eq_zero] at h
      exact h
    · intro l hl hlj
      rw [coeff_mul_qPow]
      rcases lt_or_gt_of_ne hlj with hlt | hgt
      · rw [ih l hlt (le_trans hlt.le hj), sub_self, HahnSeries.coeff_zero]
      · refine hD l _ ?_
        have h1 : |D l| ≤ E := Finset.single_le_sum (f := fun l => |D l|)
          (fun _ _ => abs_nonneg _) hl
        have h2 : (j : ℤ) + 1 ≤ l := by exact_mod_cast hgt
        have := neg_abs_le (D l)
        have := le_abs_self i
        nlinarith [mul_le_mul_of_nonneg_right h2 (show (0 : ℤ) ≤ n + 1 by omega),
          show |i| + E ≤ (n : ℤ) by omega]
    · intro h'
      exact absurd (Finset.mem_range.2 (by omega)) h'

/-- The series that exhibit `k`-stability exhibit every lower order too. -/
theorem qTendsto_stabilityRemainder_mono {Φ : ℕ → LaurentSeries ℤ} {k j : ℕ} (hjk : j ≤ k)
    (h : QSeries.QTendsto (QSeries.stabilityRemainder f Φ k) 0) :
    QSeries.QTendsto (QSeries.stabilityRemainder f Φ j) 0 := by
  rw [qTendsto_stabilityRemainder_iff] at h ⊢
  intro d
  choose D hD using fun l => exists_vanishBelow (Φ l)
  set E : ℤ := ∑ l ∈ range (k + 1), |D l|
  refine ((h |d|).and (eventually_ge_atTop (|d| + E).toNat)).mono fun n hn => ?_
  obtain ⟨hn1, hn2⟩ := hn
  have hn2' : |d| + E ≤ (n : ℤ) := by omega
  have e : f n - ∑ l ∈ range (j + 1), Φ l * qPow (l * (n + 1)) =
      (f n - ∑ l ∈ range (k + 1), Φ l * qPow (l * (n + 1))) +
        ∑ l ∈ Finset.Ico (j + 1) (k + 1), Φ l * qPow (l * (n + 1)) := by
    rw [Finset.sum_Ico_eq_sub _ (by omega)]
    ring
  have hdle := le_abs_self d
  rw [e]
  refine (hn1.mono ?_).add (vanishBelow_sum fun l hl => ?_)
  · nlinarith [mul_le_mul_of_nonneg_right (show (j : ℤ) ≤ k by exact_mod_cast hjk)
      (show (0 : ℤ) ≤ n + 1 by omega)]
  · obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hl
    refine ((hD l).mul (vanishBelow_qPow le_rfl)).mono ?_
    have h3 : |D l| ≤ E := Finset.single_le_sum (f := fun l => |D l|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.2 h2)
    have := neg_abs_le (D l)
    nlinarith [mul_le_mul_of_nonneg_right (show (j : ℤ) + 1 ≤ l by exact_mod_cast h1)
      (show (0 : ℤ) ≤ n + 1 by omega)]

/-- **The limits of a stable sequence.** A sequence that is `k`-stable for every `k` is stable;
exactly one sequence of limits serves all orders, its initial terms are the only ones that serve
a given order, and each is the limit of the preceding errors. -/
theorem isStable_limits (hf : ∀ k, IsKStable k f) :
    QSeries.IsStable f ∧ (∃! Φ, QSeries.IsStableWith f Φ) ∧
      ∀ Φ, QSeries.IsStableWith f Φ → ∀ i : ℕ,
        (∀ Ψ, QSeries.QTendsto (QSeries.stabilityRemainder f Ψ i) 0 → ∀ j ≤ i, Ψ j = Φ j) ∧
        QSeries.QTendsto (fun n => HahnSeries.single (-((i * (n + 1) : ℕ) : ℤ)) 1 *
          (f n - ∑ j ∈ Finset.range i, Φ j * HahnSeries.single ((j * (n + 1) : ℕ) : ℤ) 1))
          (Φ i) := by
  have hs : QSeries.IsStable f := fun k => (isKStable_iff k).2 (hf k)
  choose Φ hΦ using hs
  have hall : QSeries.IsStableWith f fun j => Φ j j := by
    intro k
    have hk : ∀ j ≤ k, Φ j j = Φ k j := fun j hj =>
      eq_of_qTendsto (hΦ j) (qTendsto_stabilityRemainder_mono hj (hΦ k)) j le_rfl
    have e : QSeries.stabilityRemainder f (fun j => Φ j j) k =
        QSeries.stabilityRemainder f (Φ k) k := by
      funext n
      simp only [QSeries.stabilityRemainder]
      congr 2
      exact Finset.sum_congr rfl fun j hj => by rw [hk j (by have := Finset.mem_range.1 hj; omega)]
    rw [e]
    exact hΦ k
  refine ⟨fun k => ⟨Φ k, hΦ k⟩, ⟨_, hall, fun Ψ hΨ => funext fun j =>
    eq_of_qTendsto (hΨ j) (hall j) j le_rfl⟩, fun Ξ hΞ i =>
      ⟨fun Ψ hΨ => eq_of_qTendsto hΨ (hΞ i), fun d => (hΞ i d).mono fun n hn l hl => ?_⟩⟩
  have h := hn l hl
  rw [QSeries.stabilityRemainder, Finset.sum_range_succ, ← sub_sub, mul_sub, coeff_sub,
    HahnSeries.coeff_zero, sub_eq_zero] at h
  rw [h, mul_left_comm, HahnSeries.single_mul_single, neg_add_cancel, mul_one,
    HahnSeries.single_zero_one, mul_one]

/-- Passage from the value `[n + 1]` at the unknot to the value `1`: if
`(1 - q ^ (n + 1)) * g n = (1 - q) * f n` then `g` is stable as soon as `f` is. -/
theorem IsKStable.changeNormalisation {k : ℕ} {g : ℕ → LaurentSeries ℤ} {B : ℤ}
    (hf : IsKStable k f) (hB : ∀ n, VanishBelow B (f n))
    (hg : ∀ n : ℕ, (1 - qPow ((n : ℤ) + 1)) * g n = (1 - qPow 1) * f n) : IsKStable k g := by
  choose u hu0 hu using fun n : ℕ => exists_inverse_one_sub_qPow (i := n + 1) (by omega)
  have h1 : HasExpansion k 0 0 u := by
    have hsum : HasExpansion k 0 0 fun n : ℕ =>
        ∑ i ∈ range (k + 1), (1 : LaurentSeries ℤ) * qPow (i * (n + 1)) :=
      hasExpansion_sum _ fun i _ => hasExpansion_monomial i (vanishBelow_one (by simp))
    refine (hsum.add (hasExpansion_remainder (f := fun n : ℕ =>
      u n * qPow (((k : ℤ) + 1) * (n + 1))) fun n _ => ?_)).congr fun n _ => ?_
    · simpa using (hu0 n).mul (vanishBelow_qPow (le_refl (((k : ℤ) + 1) * ((n : ℤ) + 1))))
    · have e : ∀ i : ℕ, qPow ((i : ℤ) * ((n : ℤ) + 1)) = qPow ((n : ℤ) + 1) ^ i := fun i =>
        (qPow_pow _ i).symm
      have e' : qPow (((k : ℤ) + 1) * ((n : ℤ) + 1)) = qPow ((n : ℤ) + 1) ^ (k + 1) := by
        rw [qPow_pow]; push_cast; ring_nf
      have hun : (1 - qPow ((n : ℤ) + 1)) * u n = 1 := by simpa using hu n
      simp only [one_mul, e, e']
      linear_combination u n * mul_geom_sum (qPow ((n : ℤ) + 1)) (k + 1) +
        (∑ i ∈ range (k + 1), qPow ((n : ℤ) + 1) ^ i) * hun
  have hc : HasExpansion k 0 0 fun n => (1 - qPow 1) * u n := by
    simpa using (hasExpansion_const (k := k) (t := 0) (C := 0) (b := 1 - qPow 1)
      (by simpa using (vanishBelow_one le_rfl).sub (vanishBelow_qPow (m := 1) zero_le_one))).mul h1
  refine (hc.isKStable.mul hf hB).congr (Eventually.of_forall fun n => ?_)
  have hun : (1 - qPow ((n : ℤ) + 1)) * u n = 1 := by simpa using hu n
  linear_combination (-g n) * hun + u n * hg n

/-- The limits of the sequences on the two sides of the change of normalisation: if
`(1 - q ^ (n + 1)) * g n = (1 - q) * f n`, then the series `∑ Φ i * x ^ i` of the limits of `g` is
that of `f` times `(1 - q) / (1 - x)`. -/
theorem one_sub_X_mul_mk_of_changeNormalisation {g Ψ Φ : ℕ → LaurentSeries ℤ}
    (hf : QSeries.IsStableWith f Ψ) (hg : QSeries.IsStableWith g Φ)
    (hfg : ∀ n : ℕ, (1 - qPow ((n : ℤ) + 1)) * g n = (1 - qPow 1) * f n) :
    (1 - PowerSeries.X) * PowerSeries.mk Φ = PowerSeries.C (1 - qPow 1) * PowerSeries.mk Ψ := by
  set D : ℕ → LaurentSeries ℤ := fun j => if j = 0 then Φ 0 else Φ j - Φ (j - 1) with hD
  set h : ℕ → LaurentSeries ℤ := fun n => (1 - qPow 1) * f n with hh
  have hsum : ∀ (Q : LaurentSeries ℤ) (k : ℕ), ∑ j ∈ range (k + 1), D j * Q ^ j =
      (1 - Q) * (∑ j ∈ range (k + 1), Φ j * Q ^ j) + Φ k * Q ^ (k + 1) := by
    intro Q k
    induction k with
    | zero => simp [hD]; ring
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun j => Φ j * Q ^ j) (k + 1)]
      simp only [hD, if_neg k.succ_ne_zero, Nat.add_sub_cancel]
      ring
  have hpow : ∀ (n j : ℕ), qPow ((j : ℤ) * ((n : ℤ) + 1)) = qPow ((n : ℤ) + 1) ^ j := fun n j =>
    (qPow_pow _ j).symm
  have h1 : ∀ k, QSeries.QTendsto
      (QSeries.stabilityRemainder h (fun j => (1 - qPow 1) * Ψ j) k) 0 := fun k => by
    rw [qTendsto_stabilityRemainder_iff]
    intro d
    refine ((qTendsto_stabilityRemainder_iff Ψ k).1 (hf k) d).mono fun n hn => ?_
    have := ((vanishBelow_one le_rfl).sub (vanishBelow_qPow (m := 1) zero_le_one)).mul hn
    simp only [zero_add] at this
    convert this using 1
    simp only [hh, mul_sub, Finset.mul_sum, mul_assoc]
  have h2 : ∀ k, QSeries.QTendsto (QSeries.stabilityRemainder h D k) 0 := fun k => by
    rw [qTendsto_stabilityRemainder_iff]
    intro d
    obtain ⟨B, hB⟩ := exists_vanishBelow (Φ k)
    refine (((qTendsto_stabilityRemainder_iff Φ k).1 (hg k) d).and
      (eventually_ge_atTop (d - B).toNat)).mono fun n hn => ?_
    obtain ⟨hn, hdn⟩ := hn
    have hlow : VanishBelow (k * (n + 1) + d) (Φ k * qPow ((n : ℤ) + 1) ^ (k + 1)) := by
      rw [qPow_pow]
      refine (hB.mul (vanishBelow_qPow le_rfl)).mono ?_
      push_cast
      have : d - B ≤ (n : ℤ) := by omega
      linarith
    have hmain := (((vanishBelow_one le_rfl).sub
      (vanishBelow_qPow (m := (n : ℤ) + 1) (d := 0) (by omega))).mul hn)
    simp only [zero_add] at hmain
    convert hmain.sub hlow using 1
    simp only [hpow, hsum, hh, ← hfg n]
    ring
  have heq : ∀ j, D j = (1 - qPow 1) * Ψ j := fun j => eq_of_qTendsto (h2 j) (h1 j) j le_rfl
  ext1 i
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, sub_mul, one_mul, map_sub,
    PowerSeries.coeff_mk, ← heq]
  cases i with
  | zero => simp [hD]
  | succ i => simp [hD, PowerSeries.coeff_succ_X_mul]

end ColoredJones.Tail
