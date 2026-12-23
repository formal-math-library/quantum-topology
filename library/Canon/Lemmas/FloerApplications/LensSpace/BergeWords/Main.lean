/-
Every parameter on the Berge list gives a presentation of the trivial group.
-/
import Canon.Lemmas.FloerApplications.LensSpace.BergeWords.Families
import Canon.Lemmas.FloerApplications.LensSpace.BergeWords.Sporadic
import Canon.Lemmas.Greene.BergeList

/-!
# Trivial groups from the Berge list

## Main results

* `FarFloer.BergeWords.exists_killsBoth`: for a pair `(p, k)` on the Berge list and `q k² ≡ -1`
  some simple knot of the class `± k` in `L(p, q)` has words that kill both letters of every
  group.
-/

namespace FarFloer.BergeWords

/-- What the list gives for `(p, q)` and the class `k`. -/
def HasTrivialSurgery (p q : ℕ) (k : ℤ) : Prop :=
  ∃ (h a : ℕ) (m : Bool), 0 < h ∧ h < p ∧ 0 < a ∧ a < p ∧ ((p : ℤ) ∣ h - k ∨ (p : ℤ) ∣ h + k) ∧
    (p : ℤ) ∣ a - q * h ∧ (p : ℤ) ∣ a * h + 1 ∧ KillsBoth p q h a m

/-- Only the class of `q` matters. -/
theorem KillsBoth.congr_mod {p q q' h a : ℕ} {m : Bool} (H : KillsBoth p q h a m)
    (hq : (p : ℤ) ∣ (q' : ℤ) - q) : KillsBoth p q' h a m := by
  have he : hit p q' a = hit p q a := funext fun i => by
    have h1 : q' ≡ q [MOD p] := (Nat.modEq_iff_dvd.2 hq).symm
    rw [hit, hit, show i * q' % p = i * q % p from h1.mul_left i]
  intro G _ X Y h1 h2
  rw [he] at h1 h2
  exact H G X Y h1 h2

variable {p q : ℕ}

/-- A class whose square times `q` is `-1` is prime to the order. -/
theorem isCoprime_of_dvd {k : ℤ} (hq : (p : ℤ) ∣ q * k ^ 2 + 1) : IsCoprime (p : ℤ) k := by
  obtain ⟨c, hc⟩ := hq
  exact ⟨c, -(q * k), by linear_combination -hc⟩

/-- The class `± 1`: one step. -/
theorem hasTrivialSurgery_one (hp : 2 ≤ p) {k : ℤ} (hk : (p : ℤ) ∣ k - 1 ∨ (p : ℤ) ∣ k + 1)
    (hq : (p : ℤ) ∣ q * k ^ 2 + 1) : HasTrivialSurgery p q k := by
  have hq1 : (p : ℤ) ∣ q + 1 := by
    have : (p : ℤ) ∣ k ^ 2 - 1 := by
      rw [show k ^ 2 - 1 = (k - 1) * (k + 1) by ring]
      exact hk.elim (·.mul_right _) (·.mul_left _)
    have := dvd_sub hq (this.mul_left (q : ℤ))
    rwa [show (q : ℤ) * k ^ 2 + 1 - q * (k ^ 2 - 1) = q + 1 by ring] at this
  refine ⟨1, p - 1, true, one_pos, by omega, by omega, by omega, ?_, ?_, ?_,
    fun G _ X Y hR hS => ?_⟩
  · rcases hk with h | h
    · exact Or.inl (by simpa [← dvd_neg (b := k - 1)] using h)
    · exact Or.inr (by simpa [add_comm] using h)
  · push_cast [Nat.cast_sub (show 1 ≤ p by omega)]
    have := dvd_sub (dvd_refl (p : ℤ)) hq1
    rwa [show (p : ℤ) - (q + 1) = p - 1 - q * 1 by ring] at this
  · push_cast [Nat.cast_sub (show 1 ≤ p by omega)]
    simp
  obtain rfl : X = 1 := by simpa [segment, letter] using hS
  have hqp : Nat.Coprime q p := by
    obtain ⟨c, hc⟩ := hq1
    exact Int.isCoprime_iff_nat_coprime.1 (show IsCoprime (q : ℤ) p from
      ⟨-1, c, by linear_combination -hc⟩)
  rw [segment_eq_zpow_mul_of_commute (Commute.one_left Y), count_hit hqp (Nat.sub_le p 1),
    show (p : ℤ) - ((p - 1 : ℕ) : ℤ) = 1 by omega] at hR
  exact ⟨rfl, by simpa using hR⟩

/-- A number `T` inverse to `± p` modulo `h²` with a primitive pattern settles the class `h`. -/
theorem hasTrivialSurgery_of_pattern {h : ℕ} {T : ℤ} (hh : 2 ≤ h) (hhp : h < p)
    (hT : IsPrimitivePattern h T) (hd : (h : ℤ) * h ∣ p * T + 1 ∨ (h : ℤ) * h ∣ p * T - 1)
    (hq : (p : ℤ) ∣ q * (h : ℤ) ^ 2 + 1) : HasTrivialSurgery p q h := by
  obtain ⟨t, ht⟩ := hq
  have hco : IsCoprime ((h : ℤ) * h) p := ⟨-(q : ℤ), t, by linear_combination -ht⟩
  have hpat : IsPrimitivePattern h t := by
    rcases hd with hd | hd
    · have hcoT : IsCoprime (h : ℤ) T := by
        obtain ⟨c, hc⟩ := hd
        exact ⟨(h : ℤ) * c, -(p : ℤ), by linear_combination -hc⟩
      refine (hT.neg hcoT hh).of_dvd (hco.dvd_of_dvd_mul_left ?_)
      have := dvd_add hd (dvd_mul_of_dvd_right (dvd_refl ((h : ℤ) * h)) (q : ℤ))
      rwa [show (p : ℤ) * T + 1 + q * (h * h) = p * (t - -T) by linear_combination ht] at this
    · refine hT.of_dvd (hco.dvd_of_dvd_mul_left ?_)
      have := dvd_sub (dvd_mul_of_dvd_right (dvd_refl ((h : ℤ) * h)) (q : ℤ)) hd
      rwa [show (q : ℤ) * (h * h) - (p * T - 1) = p * (t - T) by linear_combination ht] at this
  obtain ⟨a, m, ha0, hap, haq, hah, hkills⟩ :=
    hpat.killsBoth (p := p) (q := q) hh hhp (by linarith)
  exact ⟨h, a, m, by omega, hhp, ha0, hap, Or.inl (by simp), haq, hah, hkills⟩

/-- Moving the product by a multiple of `k²`. -/
theorem dvd_of_dvd_sub_mul {k x T : ℤ} (hT : k * k ∣ x * T + 1 ∨ k * k ∣ x * T - 1)
    (hx : k ^ 2 ∣ (p : ℤ) - x ∨ k ^ 2 ∣ (p : ℤ) + x) :
    k * k ∣ p * T + 1 ∨ k * k ∣ p * T - 1 := by
  rw [sq] at hx
  rcases hx with hx | hx <;> rcases hT with hT | hT <;>
    [left; right; right; left]
  · exact (show (p : ℤ) * T + 1 = ((p : ℤ) - x) * T + (x * T + 1) by ring) ▸
      dvd_add (hx.mul_right T) hT
  · exact (show (p : ℤ) * T - 1 = ((p : ℤ) - x) * T + (x * T - 1) by ring) ▸
      dvd_add (hx.mul_right T) hT
  · exact (show (p : ℤ) * T - 1 = ((p : ℤ) + x) * T - (x * T + 1) by ring) ▸
      dvd_sub (hx.mul_right T) hT
  · exact (show (p : ℤ) * T + 1 = ((p : ℤ) + x) * T - (x * T - 1) by ring) ▸
      dvd_sub (hx.mul_right T) hT

/-- For `p ≤ k` the congruences of types III to V leave only the classes `± 1`. -/
theorem eq_of_le_class {k x e r c : ℤ} (hpk : (p : ℤ) ≤ k)
    (hx : k ^ 2 ∣ (p : ℤ) - x ∨ k ^ 2 ∣ (p : ℤ) + x) (he : x * e = c * k ^ 2 + r)
    (he0 : 0 < e) (hr1 : e * k + r < k ^ 2) (hr2 : e * k - r < k ^ 2) :
    (p : ℤ) * e = r ∨ (p : ℤ) * e = -r := by
  have hpe : (p : ℤ) * e ≤ k * e := mul_le_mul_of_nonneg_right hpk he0.le
  have hpe0 : 0 ≤ (p : ℤ) * e := mul_nonneg (Nat.cast_nonneg p) he0.le
  have key : ∀ M s : ℤ, (p : ℤ) * e = M * k ^ 2 + s → e * k + s < k ^ 2 → e * k - s < k ^ 2 →
      M = 0 := by
    intro M s hM hs1 hs2
    rcases lt_trichotomy M 0 with hM0 | hM0 | hM0
    · nlinarith [mul_le_mul_of_nonneg_right (show M ≤ -1 by omega) (sq_nonneg k)]
    · exact hM0
    · nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ M by omega) (sq_nonneg k)]
  rcases hx with ⟨b, hb'⟩ | ⟨b, hb'⟩
  · have hM : (p : ℤ) * e = (b * e + c) * k ^ 2 + r := by linear_combination e * hb' + he
    rw [key _ _ hM hr1 hr2] at hM
    exact Or.inl (by linarith)
  · have hM : (p : ℤ) * e = (b * e - c) * k ^ 2 + -r := by linear_combination e * hb' - he
    rw [key _ _ hM (by linarith) (by linarith)] at hM
    exact Or.inr (by linarith)

/-- For a divisor one the congruence leaves only the classes `± 1`. -/
theorem eq_of_le_class_one {k x : ℤ} (hk : 6 ≤ k) (hpk : (p : ℤ) ≤ k) (hp : 0 < p)
    (hx : k ^ 2 ∣ (p : ℤ) - x ∨ k ^ 2 ∣ (p : ℤ) + x) (hx0 : 0 < x) (hx1 : x ≤ 2 * k + 1) :
    (p : ℤ) = x := by
  rcases hx with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
  · rcases lt_trichotomy b 0 with hb0 | hb0 | hb0
    · nlinarith [mul_le_mul_of_nonneg_left (show b ≤ -1 by omega) (sq_nonneg k)]
    · subst hb0; linarith
    · nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ b by omega) (sq_nonneg k)]

open Greene

/-- Types I to V when the class is below the order. -/
theorem hasTrivialSurgery_of_lt {h : ℕ} (hh : 2 ≤ h) (hhp : h < p)
    (hk : IsBergeI p h ∨ IsBergeII p h ∨ IsBergeIII p h ∨ IsBergeIV p h ∨ IsBergeV p h)
    (hq : (p : ℤ) ∣ q * (h : ℤ) ^ 2 + 1) : HasTrivialSurgery p q h := by
  have go := fun T hT hd => hasTrivialSurgery_of_pattern (T := T) hh hhp hT hd hq
  have via := fun T x hT (hd : (h : ℤ) * h ∣ x * T + 1 ∨ (h : ℤ) * h ∣ x * T - 1) hx =>
    go T hT (dvd_of_dvd_sub_mul hd hx)
  rcases hk with h1 | h1 | h1 | h1 | h1
  · obtain ⟨i, -, -, hco, hp' | hp'⟩ := h1
    · exact go _ (isPrimitivePattern_one hh hco.neg_left)
        (Or.inr ⟨-(i ^ 2), by rw [hp']; ring⟩)
    · exact go _ (isPrimitivePattern_one hh hco) (Or.inl ⟨i ^ 2, by rw [hp']; ring⟩)
  · obtain ⟨i, -, -, hgcd, hp' | hp'⟩ := h1
    · exact go _ (isPrimitivePattern_two hh (i := -i) (by rwa [Int.neg_gcd]))
        (Or.inr ⟨-(i ^ 2), by rw [hp']; ring⟩)
    · exact go _ (isPrimitivePattern_two hh hgcd) (Or.inl ⟨i ^ 2, by rw [hp']; ring⟩)
  · obtain ⟨d, e, -, hd0, hodd, ⟨hde, hx⟩ | ⟨hde, hx⟩⟩ := h1
    · rcases eq_or_lt_of_le (show 1 ≤ d by omega) with rfl | hd2
      · obtain rfl : e = (h : ℤ) + 1 := by linarith
        refine via (1 + 2 * h) _ (isPrimitivePattern_two hh ?_) ?_ hx
        · have hev : Even (h : ℤ) := by obtain ⟨c, hc⟩ := hodd; exact ⟨c, by linarith⟩
          obtain ⟨g, hg⟩ := hev
          rw [hg, ← two_mul, Int.gcd_mul_right_right]
          rfl
        · exact Or.inl ⟨4, by ring⟩
      lift d to ℕ using hd0.le
      lift e to ℕ using (pos_of_mul_pos_right (show (0 : ℤ) < d * e by omega) hd0.le).le
      refine via _ _ (isPrimitivePattern_three_add (by omega) (d := d) (e := e) (by exact_mod_cast hde.symm)
        (by exact_mod_cast hodd) hh) (Or.inl ⟨2 * h + 3, ?_⟩) hx
      linear_combination (-((2 * (h : ℤ) - 1) * (h + 1))) * hde
    · lift d to ℕ using hd0.le
      lift e to ℕ using (pos_of_mul_pos_right (show (0 : ℤ) < d * e by omega) hd0.le).le
      refine via _ _ (isPrimitivePattern_three_sub (d := d) (e := e) (by omega) (by omega)
        (by exact_mod_cast hodd)) (Or.inl ⟨3 - 2 * h, ?_⟩) hx
      linear_combination ((2 * (h : ℤ) + 1) * (h - 1)) * hde
  · obtain ⟨d, e, -, hd0, ⟨hde, hx⟩ | ⟨hde, hx⟩⟩ := h1
    · have hodd : Odd d := (Int.odd_mul.1 (hde ▸ odd_two_mul_add_one (h : ℤ))).1
      rcases eq_or_lt_of_le (show 1 ≤ d by omega) with rfl | hd2
      · exact via (1 + 1 * h) _ (isPrimitivePattern_one hh isCoprime_one_left)
          (Or.inl ⟨1, by ring⟩) hx
      have hd3 : 3 ≤ d := by obtain ⟨c, rfl⟩ := hodd; omega
      lift d to ℕ using hd0.le
      lift e to ℕ using (pos_of_mul_pos_right (show (0 : ℤ) < d * e by omega) hd0.le).le
      refine via _ _ (isPrimitivePattern_four_add (by omega) (d := d) (e := e) (by exact_mod_cast hde.symm) hh)
        (Or.inl ⟨3 - 2 * (h : ℤ) + 0, ?_⟩) hx
      linear_combination ((h : ℤ) - 1) * (h - 1) * hde
    · have hodd : Odd d :=
        (Int.odd_mul.1 (hde ▸ (show Odd (2 * (h : ℤ) - 1) from ⟨h - 1, by ring⟩))).1
      rcases eq_or_lt_of_le (show 1 ≤ d by omega) with rfl | hd2
      · exact via (1 + -1 * h) _ (isPrimitivePattern_one hh isCoprime_one_left.neg_left)
          (Or.inr ⟨-1, by ring⟩) hx
      have hd3 : 3 ≤ d := by obtain ⟨c, rfl⟩ := hodd; omega
      lift d to ℕ using hd0.le
      lift e to ℕ using (pos_of_mul_pos_right (show (0 : ℤ) < d * e by omega) hd0.le).le
      refine via _ _ (isPrimitivePattern_four_sub (d := d) (e := e) (by omega) (by omega) hh)
        (Or.inl ⟨2 * h + 3, ?_⟩) hx
      linear_combination (-((h : ℤ) + 1) * (h + 1)) * hde
  · obtain ⟨d, e, -, hd0, hodd, ⟨hde, hx⟩ | ⟨hde, hx⟩⟩ := h1
    · rcases eq_or_lt_of_le (show 1 ≤ d by omega) with rfl | hd2
      · exact via (1 + -1 * h) _ (isPrimitivePattern_one hh isCoprime_one_left.neg_left)
          (Or.inr ⟨-1, by ring⟩) hx
      have hd3 : 3 ≤ d := by obtain ⟨c, rfl⟩ := hodd; omega
      lift d to ℕ using hd0.le
      lift e to ℕ using (pos_of_mul_pos_right (show (0 : ℤ) < d * e by omega) hd0.le).le
      refine via _ _ (isPrimitivePattern_five_add (by omega) (d := d) (e := e) (by exact_mod_cast hde.symm)
        (by exact_mod_cast hodd) hh) (Or.inr ⟨-(2 * h + 3), ?_⟩) hx
      linear_combination (-((h : ℤ) + 1) * (1 - 2 * h)) * hde
    · lift d to ℕ using hd0.le
      lift e to ℕ using (pos_of_mul_pos_right (show (0 : ℤ) < d * e by omega) hd0.le).le
      refine via _ _ (isPrimitivePattern_five_sub (d := d) (e := e) (by omega)
        (by exact_mod_cast hodd) hh) (Or.inr ⟨2 * h - 3, ?_⟩) hx
      linear_combination (-((h : ℤ) - 1) * (1 + 2 * h)) * hde

/-- Types I to V with a class at least the order have class `± 1`. -/
theorem class_eq_one_of_le {k : ℤ} (hp : 2 ≤ p) (hpk : (p : ℤ) ≤ k) (hco : IsCoprime (p : ℤ) k)
    (hk : IsBergeI p k ∨ IsBergeII p k ∨ IsBergeIII p k ∨ IsBergeIV p k ∨ IsBergeV p k) :
    (p : ℤ) ∣ k - 1 ∨ (p : ℤ) ∣ k + 1 := by
  by_cases hsmall : k < 6
  · have : p ≤ 5 := by omega
    have : 2 ≤ k := by omega
    interval_cases k <;> interval_cases p <;> first
      | omega
      | exact absurd (Int.isCoprime_iff_gcd_eq_one.1 hco) (by decide)
  replace hsmall : 6 ≤ k := not_lt.1 hsmall
  have hp0 : 0 < p := by omega
  have conv : ∀ e : ℤ, ∀ r : ℤ, (p : ℤ) * e = r ∨ (p : ℤ) * e = -r → (p : ℤ) ∣ r :=
    fun e r h => h.elim (fun h => ⟨e, h.symm⟩) fun h => ⟨-e, by linarith⟩
  rcases hk with h1 | h1 | h1 | h1 | h1
  · obtain ⟨i, hi, -, -, hp' | hp'⟩ := h1
    · nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ i by omega) (show (0 : ℤ) ≤ k by omega)]
    · obtain rfl : i = 1 := by
        by_contra hne
        nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ i by omega) (show (0 : ℤ) ≤ k by omega)]
      exact Or.inl ⟨1, by linarith⟩
  · obtain ⟨i, hi, -, -, hp' | hp'⟩ := h1 <;>
      nlinarith [mul_le_mul_of_nonneg_right hi (show (0 : ℤ) ≤ k by omega)]
  · obtain ⟨d, e, -, hd0, -, ⟨hde, hx⟩ | ⟨hde, hx⟩⟩ := h1 <;>
      rcases eq_or_lt_of_le (show 1 ≤ d by omega) with rfl | hd2
    · have := eq_of_le_class_one hsmall hpk hp0 hx (by omega) (by omega)
      omega
    · have he0 : 0 < e := pos_of_mul_pos_right (show (0 : ℤ) < d * e by omega) hd0.le
      refine Or.inl (conv e _ (eq_of_le_class hpk hx (r := k - 1) (c := 2)
        ?_ he0 ?_ ?_))
      · linear_combination (-(2 * k - 1)) * hde
      all_goals nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ d by omega) he0.le]
    · have := eq_of_le_class_one hsmall hpk hp0 hx (by omega) (by omega)
      omega
    · have he0 : 0 < e := pos_of_mul_pos_right (show (0 : ℤ) < d * e by omega) hd0.le
      refine Or.inr (dvd_neg.1 (conv e _ (eq_of_le_class hpk hx (r := -(k + 1)) (c := 2)
        ?_ he0 ?_ ?_)))
      · linear_combination (-(2 * k + 1)) * hde
      all_goals nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ d by omega) he0.le]
  · obtain ⟨d, e, -, hd0, ⟨hde, hx⟩ | ⟨hde, hx⟩⟩ := h1 <;>
      rcases eq_or_lt_of_le (show 1 ≤ d by omega) with rfl | hd2
    · have := eq_of_le_class_one hsmall hpk hp0 hx (by omega) (by omega)
      exact Or.inl ⟨1, by linarith⟩
    · have he0 : 0 < e := pos_of_mul_pos_right (show (0 : ℤ) < d * e by omega) hd0.le
      have hd3 : 3 ≤ d := by
        obtain ⟨c, hc⟩ := (Int.odd_mul.1 (hde ▸ odd_two_mul_add_one k)).1
        omega
      refine Or.inr (dvd_neg.1 (conv e _ (eq_of_le_class hpk hx (r := -(k + 1)) (c := 2)
        ?_ he0 ?_ ?_)))
      · linear_combination (-(k - 1)) * hde
      all_goals nlinarith [mul_le_mul_of_nonneg_right hd3 he0.le]
    · have := eq_of_le_class_one hsmall hpk hp0 hx (by omega) (by omega)
      omega
    · have he0 : 0 < e := pos_of_mul_pos_right (show (0 : ℤ) < d * e by omega) hd0.le
      have hd3 : 3 ≤ d := by
        obtain ⟨c, hc⟩ :=
          (Int.odd_mul.1 (hde ▸ (show Odd (2 * k - 1) from ⟨k - 1, by ring⟩))).1
        omega
      refine Or.inl (conv e _ (eq_of_le_class hpk hx (r := k - 1) (c := 2)
        ?_ he0 ?_ ?_))
      · linear_combination (-(k + 1)) * hde
      all_goals nlinarith [mul_le_mul_of_nonneg_right hd3 he0.le]
  · obtain ⟨d, e, -, hd0, hodd, ⟨hde, hx⟩ | ⟨hde, hx⟩⟩ := h1 <;>
      rcases eq_or_lt_of_le (show 1 ≤ d by omega) with rfl | hd2
    · have := eq_of_le_class_one hsmall hpk hp0 hx (by omega) (by omega)
      omega
    · exfalso
      have he0 : 0 < e := pos_of_mul_pos_right (show (0 : ℤ) < d * e by omega) hd0.le
      obtain ⟨c, hc⟩ : e ∣ (1 : ℤ) := by
        rcases eq_of_le_class hpk hx (r := 2 * k + 1) (c := 1) (e := e)
          (by linear_combination (-(k + 1)) * hde) he0
          (by nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ d by omega) he0.le])
          (by nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ d by omega) he0.le]) with h | h
        · exact ⟨2 * d - p, by linear_combination h + 2 * hde⟩
        · exact absurd h (by nlinarith [mul_pos (show (0 : ℤ) < p by omega) he0])
      obtain rfl : e = 1 := Int.eq_one_of_mul_eq_one_right he0.le hc.symm
      rcases eq_of_le_class hpk hx (r := 2 * k + 1) (c := 1) (e := 1)
          (by linear_combination (-(k + 1)) * hde) one_pos (by nlinarith) (by nlinarith) with h | h <;> omega
    · have := eq_of_le_class_one hsmall hpk hp0 hx (by omega) (by omega)
      exact Or.inl ⟨1, by linarith⟩
    · exfalso
      have he0 : 0 < e := pos_of_mul_pos_right (show (0 : ℤ) < d * e by omega) hd0.le
      obtain ⟨c, hc⟩ : e ∣ (1 : ℤ) := by
        rcases eq_of_le_class hpk hx (r := -(2 * k - 1)) (c := 1) (e := e)
          (by linear_combination (-(k - 1)) * hde) he0
          (by nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ d by omega) he0.le])
          (by nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ d by omega) he0.le]) with h | h
        · exact absurd h (by nlinarith [mul_pos (show (0 : ℤ) < p by omega) he0])
        · exact ⟨p - 2 * d, by linear_combination -h - 2 * hde⟩
      obtain rfl : e = 1 := Int.eq_one_of_mul_eq_one_right he0.le hc.symm
      rcases eq_of_le_class hpk hx (r := -(2 * k - 1)) (c := 1) (e := 1)
          (by linear_combination (-(k - 1)) * hde) one_pos (by nlinarith) (by nlinarith) with h | h <;> omega

/-- A congruent or opposite class settles a class. -/
theorem HasTrivialSurgery.of_dvd {k k' : ℤ} (H : HasTrivialSurgery p q k')
    (hk : (p : ℤ) ∣ k' - k ∨ (p : ℤ) ∣ k' + k) : HasTrivialSurgery p q k := by
  obtain ⟨h, a, m, hh, hhp, ha, hap, hd, rest⟩ := H
  refine ⟨h, a, m, hh, hhp, ha, hap, ?_, rest⟩
  rcases hd with hd | hd <;> rcases hk with hk | hk <;> [left; right; right; left]
  · exact (show (h : ℤ) - k = (h - k') + (k' - k) by ring) ▸ dvd_add hd hk
  · exact (show (h : ℤ) + k = (h - k') + (k' + k) by ring) ▸ dvd_add hd hk
  · exact (show (h : ℤ) + k = (h + k') - (k' - k) by ring) ▸ dvd_sub hd hk
  · exact (show (h : ℤ) - k = (h + k') - (k' + k) by ring) ▸ dvd_sub hd hk

/-- Type VII. -/
theorem hasTrivialSurgery_seven (hp : 2 ≤ p) {k : ℤ} (hk : IsBergeVII p k)
    (hq : (p : ℤ) ∣ q * k ^ 2 + 1) : HasTrivialSurgery p q k := by
  have hp0 : (p : ℤ) ≠ 0 := by omega
  obtain ⟨c, hc⟩ : (p : ℤ) ∣ k % p - k := ⟨-(k / p), by linarith [Int.mul_ediv_add_emod k p]⟩
  obtain ⟨h, hh⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg k hp0)
  have hhp : h < p := by have := Int.emod_lt_of_pos k (show (0 : ℤ) < p by omega); omega
  rw [hh] at hc
  obtain ⟨t, ht⟩ := hk
  have hvii : (p : ℤ) ∣ (h : ℤ) ^ 2 + h + 1 :=
    ⟨t + c * (2 * k + 1 + p * c), by linear_combination ht + ((h : ℤ) + k + 1) * hc
      + (p : ℤ) * c * hc⟩
  obtain ⟨b, hb⟩ := hq
  have hq' : (p : ℤ) ∣ q * (h : ℤ) ^ 2 + 1 :=
    ⟨b + q * c * (2 * k + p * c), by linear_combination hb + (q : ℤ) * ((h : ℤ) + k) * hc
      + (q : ℤ) * p * c * hc⟩
  have h1 : 1 ≤ h := Nat.pos_of_ne_zero fun h0 => by
    subst h0
    have := Int.le_of_dvd one_pos (by simpa using hvii)
    omega
  obtain ⟨a, m, ha, hap, haq, hah, hkill⟩ :=
    killsBoth_seven hp h1 hhp (by exact_mod_cast hvii) hq'
  exact HasTrivialSurgery.of_dvd ⟨h, a, m, h1, hhp, ha, hap, Or.inl (by simp), haq, hah, hkill⟩
    (Or.inl ⟨c, hc⟩)

/-- Type VIII, through the class `1 - k`. -/
theorem hasTrivialSurgery_eight (hp : 2 ≤ p) {k : ℤ} (hk : IsBergeVIII p k)
    (hq : (p : ℤ) ∣ q * k ^ 2 + 1) : HasTrivialSurgery p q k := by
  have hp0 : (p : ℤ) ≠ 0 := by omega
  obtain ⟨c, hc⟩ : (p : ℤ) ∣ (1 - k) % p - (1 - k) :=
    ⟨-((1 - k) / p), by linarith [Int.mul_ediv_add_emod (1 - k) p]⟩
  obtain ⟨h, hh⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (1 - k) hp0)
  have hhp : h < p := by have := Int.emod_lt_of_pos (1 - k) (show (0 : ℤ) < p by omega); omega
  rw [hh] at hc
  obtain ⟨t, ht⟩ := hk
  have hviii : (p : ℤ) ∣ (h : ℤ) ^ 2 - h - 1 :=
    ⟨t + c * (1 - 2 * k + p * c), by linear_combination ht + ((h : ℤ) - k) * hc + (p : ℤ) * c * hc⟩
  have h2 : 2 ≤ h := by
    by_contra h0
    interval_cases h <;>
      exact absurd (Int.le_of_dvd one_pos ((dvd_neg (α := ℤ)).1 (by simpa using hviii)))
        (by omega)
  obtain ⟨b, hb⟩ := hq
  -- `q ≡ -k⁻² = -(k - 1)²`
  have hq' : (p : ℤ) ∣ q + h + 1 :=
    ⟨b * (k - 1) ^ 2 - q * t * (k ^ 2 - k + 1) - t + c, by
      linear_combination ((k : ℤ) - 1) ^ 2 * hb - ((q : ℤ) * (k ^ 2 - k + 1) + 1) * ht + hc⟩
  obtain ⟨a, m, ha, hap, haq, hah, hkill⟩ := killsBoth_eight hp h2 hhp hviii hq'
  refine HasTrivialSurgery.of_dvd (k' := ((h - 1 : ℕ) : ℤ))
    ⟨h - 1, a, m, by omega, by omega, ha, hap, Or.inl (by simp), haq, hah, hkill⟩ (Or.inr ⟨c, ?_⟩)
  push_cast [Nat.cast_sub (show 1 ≤ h by omega)]
  linear_combination hc

/-- The classes `± 3` modulo `11` and `± 5` modulo `14`, of type I. -/
theorem hasTrivialSurgery_small {k : ℤ} (hk : k = -8 ∧ p = 11 ∨ k = -9 ∧ p = 14)
    (hq : (p : ℤ) ∣ q * k ^ 2 + 1) : HasTrivialSurgery p q k := by
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine (hasTrivialSurgery_of_lt (h := 3) (by norm_num) (by norm_num)
      (Or.inl ⟨4, by norm_num, by norm_num, ⟨1, -1, by norm_num⟩, Or.inr (by norm_num)⟩) ?_).of_dvd
      (Or.inl (by norm_num))
    push_cast at hq ⊢
    omega
  · refine (hasTrivialSurgery_of_lt (h := 5) (by norm_num) (by norm_num)
      (Or.inl ⟨3, by norm_num, by norm_num, ⟨2, -1, by norm_num⟩, Or.inr (by norm_num)⟩) ?_).of_dvd
      (Or.inl (by norm_num))
    push_cast at hq ⊢
    omega

/-- The numerics shared by the sporadic classes `ε h` with `11 p = 2 h² + ε h + 1`. -/
theorem hasTrivialSurgery_of_sporadic {k ε : ℤ} {h a : ℕ} (hε : ε = 1 ∨ ε = -1)
    (hk : k = ε * h) (hp : 11 * (p : ℤ) = 2 * (h : ℤ) ^ 2 + ε * h + 1)
    (ha : (a : ℤ) = 2 * h + ε) (h0 : 0 < h) (ha0 : 0 < a) (hhp : h < p) (hap : a < p)
    (hq : (p : ℤ) ∣ q * k ^ 2 + 1)
    (H : (p : ℤ) ∣ q - (1 - 2 * ε * h) → KillsBoth p q h a true) : HasTrivialSurgery p q k := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  subst hk
  rw [mul_pow, hε2, one_mul] at hq
  obtain ⟨c, hc⟩ : (p : ℤ) ∣ q - (1 - 2 * ε * h) := by
    refine (isCoprime_of_dvd hq).dvd_of_dvd_mul_left
      ((isCoprime_of_dvd hq).dvd_of_dvd_mul_left ?_)
    have hself : (p : ℤ) ∣ (1 - 2 * ε * h) * (h : ℤ) ^ 2 + 1 :=
      ⟨11 * (1 - ε * h), by linear_combination (-(1 - ε * (h : ℤ))) * hp + (h : ℤ) ^ 2 * hε2⟩
    have := dvd_sub hq hself
    rwa [show (q : ℤ) * (h : ℤ) ^ 2 + 1 - ((1 - 2 * ε * h) * (h : ℤ) ^ 2 + 1) =
      h * (h * (q - (1 - 2 * ε * h))) by ring] at this
  refine ⟨h, a, true, h0, hhp, ha0, hap, ?_, ⟨11 * ε - c * h, ?_⟩, ⟨11, ?_⟩, H ⟨c, hc⟩⟩
  · rcases hε with rfl | rfl <;> simp
  · linear_combination ha - (h : ℤ) * hc - ε * hp - (h : ℤ) * hε2
  · linear_combination (h : ℤ) * ha - hp

/-- Types IX and X and their negatives. -/
theorem hasTrivialSurgery_sporadic (hp : 2 ≤ p) {k : ℤ} (hk : IsBergeIX p k ∨ IsBergeX p k)
    (hq : (p : ℤ) ∣ q * k ^ 2 + 1) : HasTrivialSurgery p q k := by
  rcases hk with ⟨hp', j, hj⟩ | ⟨hp', j, hj⟩ <;>
    obtain rfl : k = 11 * j + _ := (sub_eq_iff_eq_add.1 hj) <;>
    rcases lt_trichotomy j 0 with hj0 | rfl | hj0
  · rcases eq_or_lt_of_le (show j ≤ -1 by omega) with rfl | hj1
    · exact hasTrivialSurgery_small (Or.inr ⟨by norm_num, by omega⟩) hq
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = -(n : ℤ) - 2 := ⟨(-j - 2).toNat, by omega⟩
    have hpn : p = 22 * n ^ 2 + 79 * n + 71 := by zify; linarith
    refine hasTrivialSurgery_of_sporadic (h := 11 * n + 20) (a := 22 * n + 39) (Or.inr rfl)
      (by push_cast; ring) (by push_cast; linarith) (by push_cast; ring) (by omega) (by omega)
      (by nlinarith) (by nlinarith) hq fun hd =>
      (killsBoth_eleven (q := 22 * n + 41) n hpn rfl).congr_mod ?_
    push_cast at hd ⊢
    ring_nf at hd ⊢
    exact hd
  · omega
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = (n : ℤ) + 1 := ⟨(j - 1).toNat, by omega⟩
    have hpn : p = 22 * n ^ 2 + 53 * n + 32 := by zify; linarith
    refine hasTrivialSurgery_of_sporadic (h := 11 * n + 13) (a := 22 * n + 27) (Or.inl rfl)
      (by push_cast; ring) (by push_cast; linarith) (by push_cast; ring) (by omega) (by omega)
      (by nlinarith) (by nlinarith) hq fun hd =>
      killsBoth_nine n hpn (Int.natCast_dvd_natCast.1 ?_)
    push_cast at hd ⊢
    ring_nf at hd ⊢
    exact hd
  · rcases eq_or_lt_of_le (show j ≤ -1 by omega) with rfl | hj1
    · exact hasTrivialSurgery_small (Or.inl ⟨by norm_num, by omega⟩) hq
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = -(n : ℤ) - 2 := ⟨(-j - 2).toNat, by omega⟩
    have hpn : p = 22 * n ^ 2 + 75 * n + 64 := by zify; linarith
    refine hasTrivialSurgery_of_sporadic (h := 11 * n + 19) (a := 22 * n + 37) (Or.inr rfl)
      (by push_cast; ring) (by push_cast; linarith) (by push_cast; ring) (by omega) (by omega)
      (by nlinarith) (by nlinarith) hq fun hd =>
      (killsBoth_twelve (q := 22 * n + 39) n hpn rfl).congr_mod ?_
    push_cast at hd ⊢
    ring_nf at hd ⊢
    exact hd
  · obtain rfl : p = 2 := by omega
    exact hasTrivialSurgery_one le_rfl (Or.inl ⟨1, by norm_num⟩) hq
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = (n : ℤ) + 1 := ⟨(j - 1).toNat, by omega⟩
    have hpn : p = 22 * n ^ 2 + 57 * n + 37 := by zify; linarith
    refine hasTrivialSurgery_of_sporadic (h := 11 * n + 14) (a := 22 * n + 29) (Or.inl rfl)
      (by push_cast; ring) (by push_cast; linarith) (by push_cast; ring) (by omega) (by omega)
      (by nlinarith) (by nlinarith) hq fun hd =>
      killsBoth_ten n hpn (Int.natCast_dvd_natCast.1 ?_)
    push_cast at hd ⊢
    ring_nf at hd ⊢
    exact hd

/-- **Trivial surgery words for the Berge list.** -/
theorem exists_killsBoth (hp : 2 ≤ p) {k : ℤ} (hk : IsBergeParameter p k)
    (hq : (p : ℤ) ∣ q * k ^ 2 + 1) :
    ∃ (h a : ℕ) (m : Bool), 0 < h ∧ h < p ∧ 0 < a ∧ a < p ∧
      ((p : ℤ) ∣ h - k ∨ (p : ℤ) ∣ h + k) ∧ (p : ℤ) ∣ a - q * h ∧ (p : ℤ) ∣ a * h + 1 ∧
      KillsBoth p q h a m := by
  have h15 : ∀ (hk : IsBergeI p k ∨ IsBergeII p k ∨ IsBergeIII p k ∨ IsBergeIV p k ∨ IsBergeV p k),
      0 < k → HasTrivialSurgery p q k := fun hk hk0 => by
    rcases le_or_gt (p : ℤ) k with hle | hlt
    · exact hasTrivialSurgery_one hp (class_eq_one_of_le hp hle (isCoprime_of_dvd hq) hk) hq
    rcases eq_or_lt_of_le (show 1 ≤ k by omega) with rfl | hk1
    · exact hasTrivialSurgery_one hp (Or.inl (by simp)) hq
    lift k to ℕ using hk0.le
    exact hasTrivialSurgery_of_lt (by omega) (by exact_mod_cast hlt) hk hq
  rcases hk with h | h | h | h | h | h | h | h
  · exact h15 (Or.inl h) (by obtain ⟨i, -, h0, -⟩ := h; exact h0)
  · exact h15 (Or.inr (Or.inl h)) (by obtain ⟨i, -, h0, -⟩ := h; omega)
  · exact h15 (Or.inr (Or.inr (Or.inl h))) (by obtain ⟨d, e, h0, -⟩ := h; exact h0)
  · exact h15 (Or.inr (Or.inr (Or.inr (Or.inl h)))) (by obtain ⟨d, e, h0, -⟩ := h; exact h0)
  · exact h15 (Or.inr (Or.inr (Or.inr (Or.inr h)))) (by obtain ⟨d, e, h0, -⟩ := h; exact h0)
  · exact hasTrivialSurgery_seven hp h hq
  · exact hasTrivialSurgery_eight hp h hq
  · exact hasTrivialSurgery_sporadic hp h hq

end FarFloer.BergeWords
