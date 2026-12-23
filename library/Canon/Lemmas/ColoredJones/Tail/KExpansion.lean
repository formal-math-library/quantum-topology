/-
Expansions of sequences of Laurent series in powers of `x = q ^ (n + 1)`.
-/
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Expansions of `q`-series sequences and `k`-stability

A sequence `f n` of Laurent series in `q` with integer coefficients has an expansion of order `k`,
of type `(t, C)`, when `f n = ∑_{j ≤ k} a j * q ^ (j * (n + 1))` up to exponents below
`(k + 1) * (n + 1 - t) - C` for all `n + 1 ≥ t`, where `a j` has no exponent below `-C - t * j`.
This is a truncated form of the evaluation at `x = q ^ (n + 1)` of an `x`-adequate series.  Such
sequences are closed under sums, products and shifts of `n`, and a sequence whose differences
have an expansion has one itself.  A family of them with weights tending to infinity adds up to a
`k`-stable sequence.
-/

open Finset HahnSeries

namespace ColoredJones.Tail

/-- The series `f` has no exponent below `d`. -/
def VanishBelow (d : ℤ) (f : LaurentSeries ℤ) : Prop := ∀ i < d, f.coeff i = 0

/-- The monomial `q ^ m`. -/
noncomputable def qPow (m : ℤ) : LaurentSeries ℤ := single m 1

/-- The monomial `q ^ 0` is `1`. -/
theorem qPow_zero : qPow 0 = 1 := rfl

/-- The monomials multiply by adding exponents. -/
theorem qPow_add (a b : ℤ) : qPow (a + b) = qPow a * qPow b := by
  simp [qPow, single_mul_single]

/-- A monomial of a sum of exponents is the product of the monomials. -/
theorem qPow_sum {α : Type*} (s : Finset α) (a : α → ℤ) :
    qPow (∑ i ∈ s, a i) = ∏ i ∈ s, qPow (a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [qPow_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, qPow_add, ih]

/-- A power of a monomial is a monomial. -/
theorem qPow_pow (a : ℤ) (n : ℕ) : qPow a ^ n = qPow (n * a) := by
  induction n with
  | zero => simp [qPow_zero]
  | succ n ih => rw [pow_succ, ih, ← qPow_add]; push_cast; ring_nf

/-- A monomial has no exponent below its degree. -/
theorem vanishBelow_qPow {d m : ℤ} (h : d ≤ m) : VanishBelow d (qPow m) := fun i hi =>
  coeff_single_of_ne (by omega)

/-- The zero series has no exponents below any bound. -/
theorem vanishBelow_zero (d : ℤ) : VanishBelow d 0 := fun _ _ => rfl

/-- The series `1` has no exponent below a non-positive bound. -/
theorem vanishBelow_one {d : ℤ} (h : d ≤ 0) : VanishBelow d 1 :=
  qPow_zero ▸ vanishBelow_qPow h

/-- A lower bound on the exponents may be lowered. -/
theorem VanishBelow.mono {d e : ℤ} {f : LaurentSeries ℤ} (h : VanishBelow d f) (he : e ≤ d) :
    VanishBelow e f := fun i hi => h i (lt_of_lt_of_le hi he)

/-- A sum keeps a common lower bound on the exponents. -/
theorem VanishBelow.add {d : ℤ} {f g : LaurentSeries ℤ} (hf : VanishBelow d f)
    (hg : VanishBelow d g) : VanishBelow d (f + g) := fun i hi => by
  simp [hf i hi, hg i hi]

/-- Negation keeps a lower bound on the exponents. -/
theorem VanishBelow.neg {d : ℤ} {f : LaurentSeries ℤ} (hf : VanishBelow d f) :
    VanishBelow d (-f) := fun i hi => by simp [hf i hi]

/-- A difference keeps a common lower bound on the exponents. -/
theorem VanishBelow.sub {d : ℤ} {f g : LaurentSeries ℤ} (hf : VanishBelow d f)
    (hg : VanishBelow d g) : VanishBelow d (f - g) := fun i hi => by simp [hf i hi, hg i hi]

/-- A product has no exponent below the sum of the bounds of its factors. -/
theorem VanishBelow.mul {d e : ℤ} {f g : LaurentSeries ℤ} (hf : VanishBelow d f)
    (hg : VanishBelow e g) : VanishBelow (d + e) (f * g) := fun i hi => by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  obtain ⟨-, -, hp⟩ := Finset.mem_antidiagonal.1 hp
  rcases lt_or_ge p.1 d with h | h
  · simp [hf _ h]
  · simp [hg p.2 (by omega)]

/-- A finite sum keeps a common lower bound on the exponents. -/
theorem vanishBelow_sum {α : Type*} {d : ℤ} {s : Finset α} {f : α → LaurentSeries ℤ}
    (h : ∀ a ∈ s, VanishBelow d (f a)) : VanishBelow d (∑ a ∈ s, f a) := fun i hi => by
  rw [coeff_sum]; exact Finset.sum_eq_zero fun a ha => h a ha i hi

/-- A finite product of series without negative exponents has none. -/
theorem vanishBelow_prod {α : Type*} {s : Finset α} {f : α → LaurentSeries ℤ}
    (h : ∀ a ∈ s, VanishBelow 0 (f a)) : VanishBelow 0 (∏ a ∈ s, f a) :=
  Finset.prod_induction f (VanishBelow 0) (fun _ _ ha hb => by simpa using ha.mul hb)
    (vanishBelow_one le_rfl) h

/-- A series can be multiplied by a monomial to move its bound. -/
theorem VanishBelow.qPow_mul {d : ℤ} {f : LaurentSeries ℤ} (hf : VanishBelow d f) (m : ℤ) :
    VanishBelow (m + d) (qPow m * f) :=
  (vanishBelow_qPow le_rfl).mul hf

/-- A sequence whose differences tend to `0` fast has a limit, approached at the same speed. -/
theorem exists_limit {H : ℕ → LaurentSeries ℤ} {φ : ℕ → ℤ} {C : ℤ} (hφ : Monotone φ)
    (htop : ∀ d, ∃ m, d ≤ φ m) (hd : ∀ m, VanishBelow (φ m) (H (m + 1) - H m))
    (hC : ∀ m, VanishBelow C (H m)) :
    ∃ L, VanishBelow C L ∧ ∀ m, VanishBelow (φ m) (H m - L) := by
  have step : ∀ m l, VanishBelow (φ m) (H (m + l) - H m) := by
    intro m l
    induction l with
    | zero => simpa using vanishBelow_zero (φ m)
    | succ l ih =>
      have := ((hd (m + l)).mono (hφ (Nat.le_add_right m l))).add ih
      simpa [Nat.add_assoc] using this
  choose N hN using fun i : ℤ => htop (i + 1)
  have key : ∀ i m, i < φ m → (H m).coeff i = (H (N i)).coeff i := by
    intro i m hm
    have e : ∀ a b, i < φ a → a ≤ b → (H b).coeff i = (H a).coeff i := by
      intro a b ha hab
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hab
      have := step a l i ha
      rw [coeff_sub, sub_eq_zero] at this
      exact this
    rcases le_total m (N i) with h | h
    · exact (e m (N i) hm h).symm
    · exact e (N i) m (by have := hN i; omega) h
  refine ⟨HahnSeries.ofSuppBddBelow (fun i => (H (N i)).coeff i) ?_, fun i hi => hC _ i hi,
    fun m i hi => ?_⟩
  · exact ⟨C, fun i hi => le_of_not_gt fun h => hi (hC _ i h)⟩
  · rw [coeff_sub, sub_eq_zero]
    exact key i m hi

/-- Expansion of order `k` and type `(t, C)` of a sequence in the powers of `q ^ (n + 1)`. -/
def HasExpansion (k : ℕ) (t C : ℤ) (f : ℕ → LaurentSeries ℤ) : Prop :=
  ∃ a : ℕ → LaurentSeries ℤ, (∀ j ≤ k, VanishBelow (-C - t * j) (a j)) ∧
    ∀ n : ℕ, t ≤ n + 1 →
      VanishBelow ((k + 1) * (n + 1 - t) - C)
        (f n - ∑ j ∈ range (k + 1), a j * qPow (j * (n + 1)))

variable {k : ℕ} {t C : ℤ} {f g : ℕ → LaurentSeries ℤ}

/-- A sequence that is zero up to the order of the expansion has an expansion. -/
theorem hasExpansion_remainder
    (h : ∀ n : ℕ, t ≤ n + 1 → VanishBelow ((k + 1) * (n + 1 - t) - C) (f n)) :
    HasExpansion k t C f :=
  ⟨fun _ => 0, fun _ _ => vanishBelow_zero _, fun n hn => by simpa using h n hn⟩

/-- The zero sequence has an expansion of every order and type. -/
theorem hasExpansion_zero : HasExpansion k t C fun _ => 0 :=
  hasExpansion_remainder fun _ _ => vanishBelow_zero _

/-- A monomial sequence `b * q ^ (i * (n + 1))` has an expansion of every order. -/
theorem hasExpansion_monomial (i : ℕ) {b : LaurentSeries ℤ} (hb : VanishBelow (-C - t * i) b) :
    HasExpansion k t C fun n => b * qPow (i * (n + 1)) := by
  rcases Nat.lt_or_ge k i with h | h
  · refine hasExpansion_remainder fun n hn => (hb.mul (vanishBelow_qPow le_rfl)).mono ?_
    have hi : ((k : ℤ) + 1) ≤ i := by exact_mod_cast h
    have hs : (0 : ℤ) ≤ n + 1 - t := by omega
    nlinarith [mul_le_mul_of_nonneg_right hi hs]
  · refine ⟨fun j => if j = i then b else 0, fun j _ => ?_, fun n _ => ?_⟩
    · by_cases hj : j = i
      · subst hj; simpa using hb
      · simpa [hj] using vanishBelow_zero _
    · rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj])
        (fun hi => absurd (Finset.mem_range.2 (by omega)) hi)]
      simpa using vanishBelow_zero _

/-- A constant sequence has an expansion. -/
theorem hasExpansion_const {b : LaurentSeries ℤ} (hb : VanishBelow (-C) b) :
    HasExpansion k t C fun _ => b := by
  simpa [qPow_zero] using hasExpansion_monomial (k := k) (t := t) (C := C) 0 (b := b) (by simpa)

/-- A sum of two sequences with expansions of one type has an expansion of that type. -/
theorem HasExpansion.add (hf : HasExpansion k t C f) (hg : HasExpansion k t C g) :
    HasExpansion k t C fun n => f n + g n := by
  obtain ⟨a, ha, hfa⟩ := hf
  obtain ⟨b, hb, hgb⟩ := hg
  refine ⟨fun j => a j + b j, fun j hj => (ha j hj).add (hb j hj), fun n hn => ?_⟩
  have := (hfa n hn).add (hgb n hn)
  simpa [add_mul, Finset.sum_add_distrib, add_sub_add_comm] using this

/-- A finite sum of sequences with expansions of one type has an expansion of that type. -/
theorem hasExpansion_sum {α : Type*} (s : Finset α) {F : α → ℕ → LaurentSeries ℤ}
    (h : ∀ a ∈ s, HasExpansion k t C (F a)) : HasExpansion k t C fun n => ∑ a ∈ s, F a n := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hasExpansion_zero
  | insert a s has ih =>
    simp only [Finset.sum_insert has]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- An expansion passes to a sequence agreeing from `n + 1 = t` on. -/
theorem HasExpansion.congr (hf : HasExpansion k t C f)
    (h : ∀ n : ℕ, t ≤ n + 1 → g n = f n) : HasExpansion k t C g := by
  obtain ⟨a, ha, hfa⟩ := hf
  exact ⟨a, ha, fun n hn => h n hn ▸ hfa n hn⟩

/-- The order of an expansion can be lowered and its type enlarged. -/
theorem HasExpansion.mono {k' : ℕ} {t' C' : ℤ} (hf : HasExpansion k t C f) (hk : k' ≤ k)
    (ht : t ≤ t') (hC : C ≤ C') : HasExpansion k' t' C' f := by
  obtain ⟨a, ha, hfa⟩ := hf
  have hmain : HasExpansion k' t' C' fun n => ∑ j ∈ range (k + 1), a j * qPow (j * (n + 1)) :=
    hasExpansion_sum _ fun j hj => hasExpansion_monomial j
      ((ha j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).mono
        (by nlinarith [Int.natCast_nonneg j]))
  have hrest : HasExpansion k' t' C'
      fun n => f n - ∑ j ∈ range (k + 1), a j * qPow (j * (n + 1)) := by
    refine hasExpansion_remainder fun n hn => (hfa n (by omega)).mono ?_
    have : (k' : ℤ) ≤ k := by exact_mod_cast hk
    nlinarith [Int.natCast_nonneg k']
  exact (hmain.add hrest).congr fun n _ => by simp

/-- The values of a sequence with an expansion have no exponent below `-C`. -/
theorem HasExpansion.vanishBelow (hf : HasExpansion k t C f) {n : ℕ} (hn : t ≤ n + 1) :
    VanishBelow (-C) (f n) := by
  obtain ⟨a, ha, hfa⟩ := hf
  have h1 : VanishBelow (-C) (∑ j ∈ range (k + 1), a j * qPow (j * (n + 1))) :=
    vanishBelow_sum fun j hj => ((ha j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).mul
      (vanishBelow_qPow le_rfl)).mono (by nlinarith [Int.natCast_nonneg j])
  have h2 := ((hfa n hn).mono (e := -C) (by nlinarith [Int.natCast_nonneg k])).add h1
  simpa using h2

/-- A product of sequences with expansions of types `(t, C)`, `(t, C')` has one of type
`(t, C + C')`. -/
theorem HasExpansion.mul {C' : ℤ} (hf : HasExpansion k t C f) (hg : HasExpansion k t C' g) :
    HasExpansion k t (C + C') fun n => f n * g n := by
  obtain ⟨a, ha, hfa⟩ := hf
  obtain ⟨b, hb, hgb⟩ := id hg
  set P := fun n : ℕ => ∑ j ∈ range (k + 1), a j * qPow (j * (n + 1))
  set R := fun n : ℕ => ∑ j ∈ range (k + 1), b j * qPow (j * (n + 1))
  have hlt : ∀ {j : ℕ}, j ∈ range (k + 1) → j ≤ k :=
    fun h => Nat.lt_succ_iff.1 (Finset.mem_range.1 h)
  have h1 : HasExpansion k t (C + C') fun n => P n * R n := by
    refine (hasExpansion_sum (range (k + 1) ×ˢ range (k + 1))
      (F := fun p n => a p.1 * b p.2 * qPow ((p.1 + p.2 : ℕ) * (n + 1))) fun p hp => ?_).congr ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      exact hasExpansion_monomial _ (((ha _ (hlt h1)).mul (hb _ (hlt h2))).mono
        (by push_cast; nlinarith))
    · intro n _
      simp only [P, R, Finset.sum_mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show (((i + j : ℕ) : ℤ)) * (n + 1) = i * (n + 1) + j * (n + 1) by push_cast; ring,
        qPow_add]
      ring
  have hP : ∀ n : ℕ, t ≤ n + 1 → VanishBelow (-C) (P n) := fun n hn =>
    vanishBelow_sum fun j hj => ((ha j (hlt hj)).mul (vanishBelow_qPow le_rfl)).mono
      (by nlinarith [Int.natCast_nonneg j])
  have h2 : HasExpansion k t (C + C') fun n => (f n - P n) * g n + P n * (g n - R n) := by
    refine hasExpansion_remainder fun n hn => ?_
    exact ((((hfa n hn).mul (hg.vanishBelow hn)).mono (by ring_nf; rfl)).add
      (((hP n hn).mul (hgb n hn)).mono (by ring_nf; rfl)))
  exact (h1.add h2).congr fun n _ => by ring

/-- A finite product of sequences with expansions has one whose second type parameter is the sum
of theirs. -/
theorem hasExpansion_prod {α : Type*} (s : Finset α) {F : α → ℕ → LaurentSeries ℤ} {c : α → ℤ}
    (h : ∀ a ∈ s, HasExpansion k t (c a) (F a)) :
    HasExpansion k t (∑ a ∈ s, c a) fun n => ∏ a ∈ s, F a n := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hasExpansion_const (vanishBelow_one (by simp))
  | insert a s has ih =>
    simp only [Finset.prod_insert has, Finset.sum_insert has]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- Forward shift of the index of an expansion of type `(0, C)`. -/
theorem HasExpansion.shift_add (hf : HasExpansion k 0 C f) (r : ℕ) :
    HasExpansion k 0 C fun n => f (n + r) := by
  obtain ⟨a, ha, hfa⟩ := hf
  refine ⟨fun j => a j * qPow (j * r), fun j hj => ((ha j hj).mul
    (vanishBelow_qPow le_rfl)).mono (by simp; positivity), fun n _ => ?_⟩
  have h := (hfa (n + r) (by omega)).mono (e := (k + 1) * ((n : ℤ) + 1 - 0) - C)
    (by push_cast; nlinarith [Int.natCast_nonneg k, Int.natCast_nonneg r])
  have e : ∀ j : ℕ, a j * qPow (j * ((n + r : ℕ) + 1)) = a j * qPow (j * r) * qPow (j * (n + 1)) :=
    fun j => by rw [mul_assoc, ← qPow_add]; congr 2; push_cast; ring
  simpa only [e] using h

/-- Backward shift of the index: the type grows by the amount of the shift, plus one. -/
theorem HasExpansion.shift_sub (hf : HasExpansion k t C f) (ht : 0 ≤ t) (r : ℕ) :
    HasExpansion k (t + r + 1) C fun n => f (n - r) := by
  obtain ⟨a, ha, hfa⟩ := hf
  refine ⟨fun j => a j * qPow (-(j * r)), fun j hj => ((ha j hj).mul
    (vanishBelow_qPow le_rfl)).mono (by nlinarith [Int.natCast_nonneg j]), fun n hn => ?_⟩
  have hr : r ≤ n := by omega
  have h := (hfa (n - r) (by push_cast [hr]; omega)).mono
    (e := (k + 1) * ((n : ℤ) + 1 - (t + r + 1)) - C)
    (by push_cast [hr]; nlinarith [Int.natCast_nonneg k])
  have e : ∀ j : ℕ,
      a j * qPow (j * ((n - r : ℕ) + 1)) = a j * qPow (-(j * r)) * qPow (j * (n + 1)) :=
    fun j => by rw [mul_assoc, ← qPow_add]; congr 2; push_cast [hr]; ring
  simpa only [e] using h

/-- The monomial `1 - q ^ i` is invertible among the series without negative exponents. -/
theorem exists_inverse_one_sub_qPow {i : ℕ} (hi : 0 < i) :
    ∃ u : LaurentSeries ℤ, VanishBelow 0 u ∧ (1 - qPow i) * u = 1 := by
  obtain ⟨u, hu, h⟩ : ∃ u : LaurentSeries ℤ, VanishBelow 0 u ∧
      HahnSeries.ofPowerSeries ℤ ℤ (1 - PowerSeries.X ^ i) * u = 1 := by
    refine ⟨HahnSeries.ofPowerSeries ℤ ℤ (PowerSeries.invOfUnit (1 - PowerSeries.X ^ i) 1),
      ?_, ?_⟩
    · intro j hj
      exact (PowerSeries.coeff_coe _ _).trans (if_pos hj)
    · rw [← map_mul, PowerSeries.mul_invOfUnit _ _ (by simp [hi.ne']), map_one]
  refine ⟨u, hu, ?_⟩
  rwa [map_sub, map_one, map_pow, HahnSeries.ofPowerSeries_X, single_pow, one_pow, nsmul_eq_mul,
    mul_one] at h

/-- **Telescoping.** A bounded sequence whose differences are `q ^ (e * (m + 1))` times a
sequence with an expansion of type `(0, C)` and order `k` has an expansion of order `k + 1`. -/
theorem hasExpansion_of_differences {h : ℕ → LaurentSeries ℤ} {e : ℕ} (he : 1 ≤ e)
    (hg : HasExpansion k 0 C g) (hb : ∀ m, VanishBelow (-C) (h m))
    (hd : ∀ m, h (m + 1) - h m = qPow (e * (m + 1)) * g m) :
    HasExpansion (k + 1) 0 C h := by
  obtain ⟨a, ha, hga⟩ := hg
  choose u hu0 hu using fun j : ℕ => exists_inverse_one_sub_qPow (i := j + e) (by omega)
  set b := fun j => a j * u j
  have hbj : ∀ j ≤ k, VanishBelow (-C) (b j) := fun j hj => by
    simpa using ((ha j hj).mono (e := -C) (by simp)).mul (hu0 j)
  have hlt : ∀ {j : ℕ}, j ∈ range (k + 1) → j ≤ k :=
    fun h => Nat.lt_succ_iff.1 (Finset.mem_range.1 h)
  set G := fun m : ℕ => ∑ j ∈ range (k + 1), b j * qPow ((j + e : ℕ) * ((m : ℤ) + 1))
  have hG : ∀ m, VanishBelow (-C) (G m) := fun m => vanishBelow_sum fun j hj =>
    ((hbj j (hlt hj)).mul (vanishBelow_qPow le_rfl)).mono (by simp; positivity)
  set φ := fun m : ℕ => ((k + e + 1 : ℕ) : ℤ) * ((m : ℤ) + 1) - C
  have hdiff : ∀ m, VanishBelow (φ m) ((h (m + 1) + G (m + 1)) - (h m + G m)) := by
    intro m
    have hGd : G (m + 1) - G m =
        -(qPow (e * (m + 1)) * ∑ j ∈ range (k + 1), a j * qPow (j * (m + 1))) := by
      simp only [G, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, b]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e1 : qPow ((j + e : ℕ) * (((m + 1 : ℕ) : ℤ) + 1)) =
          qPow (j + e : ℕ) * qPow ((j + e : ℕ) * ((m : ℤ) + 1)) := by
        rw [← qPow_add]; congr 1; push_cast; ring
      have e2 : qPow ((j + e : ℕ) * ((m : ℤ) + 1)) =
          qPow (e * (m + 1)) * qPow (j * (m + 1)) := by
        rw [← qPow_add]; congr 1; push_cast; ring
      rw [e1, e2]
      linear_combination (-(a j * (qPow (e * (m + 1)) * qPow (j * (m + 1))))) * hu j
    have e3 : (h (m + 1) + G (m + 1)) - (h m + G m) = qPow (e * (m + 1)) *
        (g m - ∑ j ∈ range (k + 1), a j * qPow (j * (m + 1))) := by
      rw [add_sub_add_comm, hd, hGd]; ring
    rw [e3]
    exact ((hga m (by omega)).qPow_mul _).mono (by simp [φ]; ring_nf; rfl)
  obtain ⟨L, hL, hlim⟩ := exists_limit (H := fun m => h m + G m) (φ := φ) (C := -C)
    (fun x y hxy => by simp only [φ]; gcongr)
    (fun d => ⟨(d + C).toNat, by
      simp only [φ]; push_cast
      nlinarith [Int.self_le_toNat (d + C), Int.natCast_nonneg (d + C).toNat,
        Int.natCast_nonneg k, Int.natCast_nonneg e]⟩)
    hdiff (fun m => (hb m).add (hG m))
  have hrem : HasExpansion (k + 1) 0 C fun m => h m + G m - L :=
    hasExpansion_remainder fun m _ => (hlim m).mono (by
      simp only [φ]; push_cast
      nlinarith [Int.natCast_nonneg m, (by exact_mod_cast he : (1 : ℤ) ≤ e)])
  have hmon : HasExpansion (k + 1) 0 C fun m => -G m := by
    refine (hasExpansion_sum (range (k + 1))
      (F := fun j m => -b j * qPow ((j + e : ℕ) * ((m : ℤ) + 1)))
      fun j hj => hasExpansion_monomial _ (by simpa using (hbj j (hlt hj)).neg)).congr ?_
    intro m _
    simp [G, Finset.sum_neg_distrib]
  exact ((hrem.add hmon).add (hasExpansion_const hL)).congr fun m _ => by ring

/-- A sequence is `k`-stable when for suitable `Φ_0, …, Φ_k` the difference
`f n - ∑_{j ≤ k} Φ_j * q ^ (j * (n + 1))`, divided by `q ^ (k * (n + 1))`, tends to `0`. -/
def IsKStable (k : ℕ) (f : ℕ → LaurentSeries ℤ) : Prop :=
  ∃ Φ : ℕ → LaurentSeries ℤ, ∀ d : ℤ, ∀ᶠ n : ℕ in Filter.atTop,
    VanishBelow (k * (n + 1) + d) (f n - ∑ j ∈ range (k + 1), Φ j * qPow (j * (n + 1)))

/-- An expansion of order `k` gives `k`-stability. -/
theorem HasExpansion.isKStable (hf : HasExpansion k t C f) : IsKStable k f := by
  obtain ⟨a, -, hfa⟩ := hf
  refine ⟨a, fun d => Filter.eventually_atTop.2 ⟨(d + (k + 1) * t + C).toNat + t.toNat,
    fun n hn => (hfa n (by omega)).mono ?_⟩⟩
  have : d + (k + 1) * t + C ≤ (n : ℤ) := by omega
  nlinarith

/-- A sum of `k`-stable sequences is `k`-stable. -/
theorem IsKStable.add (hf : IsKStable k f) (hg : IsKStable k g) :
    IsKStable k fun n => f n + g n := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨fun j => a j + b j, fun d => (ha d).mp ((hb d).mono fun n h2 h1 => ?_)⟩
  simpa [add_mul, Finset.sum_add_distrib, add_sub_add_comm] using h1.add h2

/-- A sequence eventually equal to a `k`-stable one is `k`-stable. -/
theorem IsKStable.congr (hf : IsKStable k f) (h : ∀ᶠ n in Filter.atTop, g n = f n) :
    IsKStable k g := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a, fun d => (ha d).mp (h.mono fun n e hn => e ▸ hn)⟩

/-- A finite sum of `k`-stable sequences is `k`-stable. -/
theorem isKStable_sum {α : Type*} (s : Finset α) {F : α → ℕ → LaurentSeries ℤ}
    (h : ∀ a ∈ s, IsKStable k (F a)) : IsKStable k fun n => ∑ a ∈ s, F a n := by
  classical
  induction s using Finset.induction with
  | empty => simpa using HasExpansion.isKStable (hasExpansion_zero (t := 0) (C := 0))
  | insert a s has ih =>
    simp only [Finset.sum_insert has]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- The product of two `k`-stable sequences with exponents bounded below is `k`-stable. -/
theorem IsKStable.mul {B : ℤ} (hf : IsKStable k f) (hg : IsKStable k g)
    (hB : ∀ n, VanishBelow B (g n)) :
    IsKStable k fun n => f n * g n := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  have bound : ∀ c : ℕ → LaurentSeries ℤ, ∃ D : ℤ, 0 ≤ D ∧
      ∀ j ∈ range (k + 1), VanishBelow (-D) (c j) := by
    intro c
    refine ⟨∑ j ∈ range (k + 1), |(c j).order|, Finset.sum_nonneg fun j _ => abs_nonneg _,
      fun j hj i hi => coeff_eq_zero_of_lt_order (x := c j) ?_⟩
    have := Finset.single_le_sum (fun j _ => abs_nonneg (c j).order) hj
    have := neg_abs_le (c j).order
    omega
  obtain ⟨D, hD0, hD⟩ := bound a
  obtain ⟨E, hE0, hE⟩ := bound b
  set P := fun n : ℕ => ∑ j ∈ range (k + 1), a j * qPow (j * (n + 1))
  set R := fun n : ℕ => ∑ j ∈ range (k + 1), b j * qPow (j * (n + 1))
  have h1 : IsKStable k fun n => P n * R n := by
    refine HasExpansion.isKStable (t := 0) (C := D + E) ((hasExpansion_sum
      (range (k + 1) ×ˢ range (k + 1))
      (F := fun p n => a p.1 * b p.2 * qPow ((p.1 + p.2 : ℕ) * (n + 1))) fun p hp => ?_).congr ?_)
    · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      exact hasExpansion_monomial _ (((hD _ h1).mul (hE _ h2)).mono (by simp))
    · intro n _
      simp only [P, R, Finset.sum_mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show (((i + j : ℕ) : ℤ)) * (n + 1) = i * (n + 1) + j * (n + 1) by push_cast; ring,
        qPow_add]
      ring
  have h2 : IsKStable k fun n => (f n - P n) * g n + P n * (g n - R n) := by
    refine ⟨fun _ => 0, fun d => (ha (d - B)).mp ((hb (d + D)).mono fun n h2 h1 => ?_)⟩
    have hP : VanishBelow (-D) (P n) := vanishBelow_sum fun j hj =>
      ((hD j hj).mul (vanishBelow_qPow le_rfl)).mono (by simp)
    simpa using ((h1.mul (hB n)).mono (by omega)).add ((hP.mul h2).mono (by omega))
  exact (h1.add h2).congr (Filter.Eventually.of_forall fun n => by ring)

/-- **Summation of a family.** Let each `F z` have an expansion of type `(t z, -W z)` with
`W z - (k + 1) * t z` bounded below and `W z - k * t z` tending to infinity.  If the finite index
sets `S n` contain all `z` with `t z + D ≤ n` and the terms with `t z > n + 1` are small, then
the partial sums over `S n` are `k`-stable. -/
theorem isKStable_family {Z : Type*} (t W : Z → ℤ) (F : Z → ℕ → LaurentSeries ℤ) (B D : ℤ)
    (hF : ∀ z, HasExpansion k (t z) (-W z) (F z)) (ht : ∀ z, 0 ≤ t z)
    (hW : ∀ z, -B ≤ W z - (k + 1) * t z) (hfin : ∀ M, {z | W z - k * t z < M}.Finite)
    (S : ℕ → Finset Z) (hS : ∀ (n : ℕ) (z : Z), t z + D ≤ n → z ∈ S n)
    (hbig : ∀ n, ∀ z ∈ S n, ((n : ℤ) + 1 < t z) → VanishBelow (W z) (F z n)) :
    IsKStable k fun n => ∑ z ∈ S n, F z n := by
  choose a ha hFa using hF
  simp only [neg_neg, sub_neg_eq_add] at ha hFa
  have hlow : ∀ j ≤ k, ∀ z i, (a z j).coeff i ≠ 0 → W z - k * t z ≤ i := by
    intro j hj z i hi
    have h1 : ¬ i < W z - t z * j := fun h => hi (ha z j hj i h)
    have : t z * (j : ℤ) ≤ t z * k := mul_le_mul_of_nonneg_left (by exact_mod_cast hj) (ht z)
    nlinarith
  have hsupp : ∀ j ≤ k, ∀ i, (Function.support fun z => (a z j).coeff i).Finite := fun j hj i =>
    (hfin (i + 1)).subset fun z hz => by
      have := hlow j hj z i hz
      show W z - k * t z < i + 1
      omega
  set Φ : ℕ → LaurentSeries ℤ := fun j => HahnSeries.ofSuppBddBelow
    (fun i => if j ≤ k then ∑ᶠ z, (a z j).coeff i else 0) (by
      refine ⟨-B, fun i hi => ?_⟩
      by_contra hlt
      apply hi
      split
      · rename_i hj
        refine finsum_eq_zero_of_forall_eq_zero fun z => ?_
        by_contra hz
        have := hlow j hj z i hz
        have := ht z
        have := hW z
        nlinarith
      · rfl)
  refine ⟨Φ, fun d => Filter.eventually_atTop.2
    ⟨(d + B + k + 1).toNat + (d + B + (k + 1) * |D| + k + 1).toNat, fun n hn i hi => ?_⟩⟩
  classical
  set T : Finset Z := S n ∪ (hfin (i + 1)).toFinset
  have hΦ : ∀ j ∈ range (k + 1), (Φ j * qPow (j * (n + 1))).coeff i =
      ∑ z ∈ T, (a z j * qPow (j * (n + 1))).coeff i := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have cm : ∀ x : LaurentSeries ℤ, (x * qPow (j * (n + 1))).coeff i =
        x.coeff (i - j * ((n : ℤ) + 1)) := fun x => by
      simpa [qPow] using HahnSeries.coeff_mul_single_add (r := (1 : ℤ)) (x := x)
        (a := i - j * ((n : ℤ) + 1)) (b := j * ((n : ℤ) + 1))
    simp only [cm]
    show (if j ≤ k then ∑ᶠ z, (a z j).coeff _ else 0) = _
    rw [if_pos hjk]
    refine finsum_eq_sum_of_support_subset _ fun z hz => ?_
    have := hlow j hjk z _ hz
    have : (0 : ℤ) ≤ j * ((n : ℤ) + 1) := by positivity
    refine Finset.mem_coe.2 (Finset.mem_union_right _ ?_)
    rw [Set.Finite.mem_toFinset]
    show W z - k * t z < i + 1
    omega
  have hout : ∀ z, (z ∉ S n ∨ (n : ℤ) + 1 < t z) → ∀ j ∈ range (k + 1),
      (a z j * qPow (j * (n + 1))).coeff i = 0 := by
    intro z hz j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    refine ((ha z j hjk).mul (vanishBelow_qPow le_rfl)) i ?_
    have hj0 : (0 : ℤ) ≤ j := Int.natCast_nonneg j
    have hkj : (j : ℤ) ≤ k := by exact_mod_cast hjk
    have h1 := hW z
    rcases hz with hz | hz
    · have h2 : (n : ℤ) < t z + D := lt_of_not_ge fun h => hz (hS n z h)
      have h3 : ((k : ℤ) + 1 - j) * D ≤ (k + 1) * |D| :=
        le_trans (mul_le_mul_of_nonneg_left (le_abs_self D) (by omega))
          (mul_le_mul_of_nonneg_right (by omega) (abs_nonneg D))
      nlinarith [mul_le_mul_of_nonneg_left (le_of_lt h2) (by omega : (0 : ℤ) ≤ k + 1 - j),
        show d + B + (k + 1) * |D| + k + 1 ≤ (n : ℤ) by omega]
    · nlinarith [mul_le_mul_of_nonneg_left (le_of_lt hz) (by omega : (0 : ℤ) ≤ k + 1 - j),
        show d + B + k + 1 ≤ (n : ℤ) by omega]
  have e1 : (∑ j ∈ range (k + 1), Φ j * qPow (j * (n + 1))).coeff i =
      ∑ z ∈ T, (∑ j ∈ range (k + 1), a z j * qPow (j * (n + 1))).coeff i := by
    simp only [coeff_sum]
    rw [Finset.sum_congr rfl hΦ, Finset.sum_comm]
  have e2 : ∑ z ∈ S n, (∑ j ∈ range (k + 1), a z j * qPow (j * (n + 1))).coeff i =
      ∑ z ∈ T, (∑ j ∈ range (k + 1), a z j * qPow (j * (n + 1))).coeff i :=
    Finset.sum_subset Finset.subset_union_left fun z _ hz => by
      rw [coeff_sum]; exact Finset.sum_eq_zero fun j hj => hout z (Or.inl hz) j hj
  rw [coeff_sub, e1, ← e2, coeff_sum, sub_eq_zero]
  refine Finset.sum_congr rfl fun z hz => ?_
  rcases lt_or_ge ((n : ℤ) + 1) (t z) with h | h
  · rw [coeff_sum, Finset.sum_eq_zero fun j hj => hout z (Or.inr h) j hj]
    refine hbig n z hz h i ?_
    nlinarith [hW z, mul_le_mul_of_nonneg_left (le_of_lt h) (by omega : (0 : ℤ) ≤ (k : ℤ) + 1),
      show d + B + k + 1 ≤ (n : ℤ) by omega]
  · rw [← sub_eq_zero, ← coeff_sub]
    refine hFa z n h i ?_
    nlinarith [hW z, show d + B + k + 1 ≤ (n : ℤ) by omega]

end ColoredJones.Tail
