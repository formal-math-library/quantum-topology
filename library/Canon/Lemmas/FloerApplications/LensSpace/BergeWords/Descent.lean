/-
The presentations of types VII and VIII.
-/
import Canon.Lemmas.FloerApplications.LensSpace.BergeWords.Substitution
import Mathlib.Tactic.Group

/-!
# Descent for types VII and VIII

For these types the two relations say that a pair of moves sends `(z, x)` to `(x, x⁻¹ z⁻¹ x)`, or
to `(z x⁻¹ z⁻¹, z)`.  These targets turn a move into the other move inverted, so a first and a
different last move cancel; the two exponent sums bound what is left.

## Main results

* `FarFloer.BergeWords.eq_one_of_subst_eq_seven`, `…_eight`: the descent.
* `FarFloer.BergeWords.killsBoth_seven`, `…_eight`: types VII and VIII.
-/

namespace FarFloer.BergeWords

variable {G : Type*} [Group G]

/-- A list of moves is empty, a single move, or has a first and a last one. -/
theorem eq_nil_or_singleton_or (o : List Bool) :
    o = [] ∨ (∃ b, o = [b]) ∨ ∃ b c mid, o = b :: (mid ++ [c]) := by
  rcases o with _ | ⟨b, r⟩
  · exact Or.inl rfl
  rcases List.eq_nil_or_concat r with rfl | ⟨mid, c, rfl⟩
  · exact Or.inr (Or.inl ⟨b, rfl⟩)
  · exact Or.inr (Or.inr ⟨b, c, mid, by simp⟩)

/-- The pair of moves with a first and a last one taken off. -/
theorem subst_cons_concat (b c : Bool) (mid : List Bool) (w : G × G) :
    subst (b :: (mid ++ [c])) w = move (subst mid (move w b)) c := by
  simp [subst, List.foldl_append]

/-- **Descent for type VII.** -/
theorem eq_one_of_subst_eq_seven : ∀ (n : ℕ) (o : List Bool), o.length = n →
    (substMatrix o).2.2.1 = (substMatrix o).2.1 + 1 → ∀ z x : G,
      subst o (z, x) = (x, x⁻¹ * z⁻¹ * x) → z = 1 ∧ x = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro o hn hM z x he
    rcases eq_nil_or_singleton_or o with rfl | ⟨b, rfl⟩ | ⟨b, c, mid, rfl⟩
    · simp [substMatrix] at hM
    · cases b
      · simp [substMatrix] at hM
      · simp only [subst, List.foldl, move, cond_true, Prod.mk.injEq] at he
        obtain rfl : z = 1 := by simpa using he.1
        simpa using he.2
    have hpos := substMatrix_pos mid
    cases b <;> cases c
    · simp only [substMatrix, substMatrix_append, cond_false] at hM; omega
    · have hlen : mid.length < n := by simp at hn; omega
      simp only [subst_cons_concat, move, cond_true, cond_false, Prod.mk.injEq] at he
      obtain ⟨h1, h2⟩ := he
      have := ih _ hlen mid rfl
        (by simp only [substMatrix, substMatrix_append, cond_true] at hM; omega) z (z * x) <|
        Prod.ext (by rw [show (subst mid (z, z * x)).1 = x * (subst mid (z, z * x)).2⁻¹ from
            eq_mul_inv_of_mul_eq h1, h2]; group)
          (by rw [h2]; group)
      simpa [this.1] using this
    · have hlen : mid.length < n := by simp at hn; omega
      simp only [subst_cons_concat, move, cond_true, cond_false, Prod.mk.injEq] at he
      obtain ⟨h1, h2⟩ := he
      rw [h1] at h2
      have := ih _ hlen mid rfl
        (by simp only [substMatrix, substMatrix_append, cond_false] at hM; omega) (z * x) x <|
        Prod.ext h1 (by rw [eq_inv_mul_of_mul_eq h2]; group)
      simpa [this.2] using this
    · simp only [substMatrix, substMatrix_append, cond_true] at hM; omega

/-- Moves whose matrix has lower left entry zero and upper right entry one. -/
theorem eq_false_singleton {o : List Bool} (h1 : (substMatrix o).2.1 = 1)
    (h2 : (substMatrix o).2.2.1 = 0) : o = [false] := by
  rcases o with _ | ⟨b, r⟩
  · simp [substMatrix] at h1
  have hpos := substMatrix_pos r
  cases b <;> simp only [substMatrix] at h1 h2
  · rcases r with _ | ⟨b', r'⟩
    · rfl
    · exfalso
      have hpos' := substMatrix_pos r'
      cases b' <;> simp only [substMatrix] at h1 h2 hpos <;> omega
  · omega

/-- **Descent for type VIII.** -/
theorem eq_one_of_subst_eq_eight : ∀ (n : ℕ) (o : List Bool), o.length = n →
    (substMatrix o).2.1 = (substMatrix o).2.2.1 + 3 → ∀ z x : G,
      subst o (z, x) = (z * x⁻¹ * z⁻¹, z) → z = 1 ∧ x = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro o hn hM z x he
    rcases eq_nil_or_singleton_or o with rfl | ⟨b, rfl⟩ | ⟨b, c, mid, rfl⟩
    · simp [substMatrix] at hM
    · cases b <;> simp [substMatrix] at hM
    have hpos := substMatrix_pos mid
    cases b <;> cases c
    · simp only [substMatrix, substMatrix_append, cond_false] at hM
      have hd := substMatrix_det mid
      have hbc : (substMatrix mid).2.1 = 1 ∧ (substMatrix mid).2.2.1 = 0 := by
        rcases Nat.eq_zero_or_pos (substMatrix mid).2.1 with hb | hb
        · rw [hb, zero_mul, zero_add] at hd
          have := Nat.eq_one_of_mul_eq_one_right hd
          have := Nat.eq_one_of_mul_eq_one_left hd
          omega
        · have e1 : (substMatrix mid).1 = 1 := by omega
          have e2 : (substMatrix mid).2.2.2 = 1 := by omega
          have e3 : (substMatrix mid).2.1 = 1 := by omega
          rw [e1, e2, e3] at hd
          omega
      obtain rfl : mid = [false] := eq_false_singleton hbc.1 hbc.2
      simp only [subst, List.cons_append, List.nil_append, List.foldl, move, cond_false,
        Prod.mk.injEq] at he
      obtain ⟨h1, h2⟩ := he
      have hx : x = z⁻¹ := by
        have := congrArg (fun g => g⁻¹) h1
        simp only [mul_inv_rev, inv_inv] at this
        calc x = z⁻¹ * (z * (x * z⁻¹)) * z := by group
          _ = z⁻¹ := by rw [← this]; group
      subst hx
      obtain rfl : z = 1 := by
        have : z * z = z := by
          calc z * z = z * (z * (z * z⁻¹)) := by group
            _ = z := h2
        simpa using this
      simp
    · have hlen : mid.length < n := by simp at hn; omega
      simp only [subst_cons_concat, move, cond_true, cond_false, Prod.mk.injEq] at he
      obtain ⟨h1, h2⟩ := he
      have := ih _ hlen mid rfl
        (by simp only [substMatrix, substMatrix_append, cond_true] at hM; omega) z (z * x) <|
        Prod.ext (by rw [eq_mul_inv_of_mul_eq h1, h2]; group) h2
      simpa [this.1] using this
    · have hlen : mid.length < n := by simp at hn; omega
      simp only [subst_cons_concat, move, cond_true, cond_false, Prod.mk.injEq] at he
      obtain ⟨h1, h2⟩ := he
      rw [h1] at h2
      have := ih _ hlen mid rfl
        (by simp only [substMatrix, substMatrix_append, cond_false] at hM; omega) (z * x) x <|
        Prod.ext (by rw [h1]; group) (by rw [eq_inv_mul_of_mul_eq h2]; group)
      simpa [this.2] using this
    · simp only [substMatrix, substMatrix_append, cond_true] at hM; omega

/-- The word of the last letters of a rotation word. -/
theorem christoffel_eq_letter_mul (z x : G) {n a : ℕ} (hn : 2 ≤ n) :
    christoffel z x n a = letter z x (descend n a a 0) *
      segment z x (descend n a a) 1 (n - 2) * letter z x (descend n a a (n - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [christoffel, segment_succ_right, segment_succ, Nat.zero_add, Nat.zero_add]
  rfl

/-- **Type VII**: `p ∣ k² + k + 1`. -/
theorem killsBoth_seven {p q k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) (hkp : k < p)
    (hvii : p ∣ k ^ 2 + k + 1) (hq : (p : ℤ) ∣ q * k ^ 2 + 1) :
    ∃ a m, 0 < a ∧ a < p ∧ (p : ℤ) ∣ a - q * k ∧ (p : ℤ) ∣ a * k + 1 ∧ KillsBoth p q k a m := by
  obtain ⟨t, ht⟩ := hvii
  have hqD : p ∣ q + k := by
    obtain ⟨c, hc⟩ := hq
    have hd : (p : ℤ) ∣ ((q + k : ℕ) : ℤ) := ⟨c * k - q * t * (k - 1), by
      push_cast
      have ht' : ((k : ℤ) ^ 2 + k + 1) = p * t := by exact_mod_cast ht
      linear_combination (k : ℤ) * hc - (q : ℤ) * (k - 1) * ht'⟩
    exact_mod_cast hd
  have hpk : k + 2 ≤ p := by
    by_contra hcon
    obtain rfl : p = k + 1 := by omega
    have : k + 1 ∣ 1 := by
      have h1 : k + 1 ∣ k ^ 2 + k := ⟨k, by ring⟩
      exact (Nat.dvd_add_right h1).1 ⟨t, ht⟩
    have := Nat.le_of_dvd Nat.one_pos this
    omega
  have htk : t ≤ k := by
    by_contra hcon
    nlinarith [Nat.mul_le_mul hpk (show k + 1 ≤ t by omega)]
  have ht0 : 0 < t := Nat.pos_of_ne_zero fun h => by subst h; simp at ht
  refine ⟨k + 1, true, by omega, by omega, ?_, ?_, fun G _ X Y hR hS => ?_⟩
  · obtain ⟨c, hc⟩ : p ∣ q + k := hqD
    refine ⟨(t : ℤ) - k * c, ?_⟩
    have hc' : ((q : ℤ) + k) = p * c := by exact_mod_cast hc
    have ht' : ((k : ℤ) ^ 2 + k + 1) = p * t := by exact_mod_cast ht
    push_cast
    linear_combination ht' - (k : ℤ) * hc'
  · exact ⟨t, by push_cast; exact_mod_cast (show (k + 1) * k + 1 = p * t by rw [← ht]; ring)⟩
  -- the two halves of the period
  obtain ⟨d, hd⟩ : ∃ d, p + t = 2 * k + 1 + d := ⟨p + t - (2 * k + 1), by
    have : 2 * k + 1 ≤ p + t := by
      by_contra hcon
      zify at hcon ht hpk ht0 htk
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ (k : ℤ) - t by linarith)
        (show (0 : ℤ) ≤ (k : ℤ) + 1 - t by linarith)]
    omega⟩
  have hdet : t * d = (k - t) * (k + 1 - t) + 1 := by
    zify [htk, show t ≤ k + 1 by omega] at hd ⊢ ht
    linear_combination (-(t : ℤ)) * hd - ht
  obtain ⟨o, ho⟩ := exists_substMatrix_eq t (k - t) (k + 1 - t) d hdet
  have hsubst := subst_eq_segment X Y o
  rw [ho] at hsubst
  simp only [show t + (k + 1 - t) = k + 1 by omega] at hsubst
  have hdetz : (t : ℤ) * ((k - t + d : ℕ) : ℤ) - ((k - t : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ) = 1 := by
    zify [htk, show t ≤ k + 1 by omega] at hdet ⊢
    linear_combination hdet
  have hsplit : k + 1 + (k - t + d) = p := by omega
  have hone := descend_one X Y (la := k + 1) (a := t) (lb := k - t + d) (b := k - t) (by omega)
    (by omega) (by omega) hdetz (by omega)
  rw [hsplit, show t + (k - t) = k by omega] at hone
  rw [segment_congr (f := descend p k (k + 1)) (t := 0) fun i _ => hit_eq_descend hqD _, hone] at hR
  have hdesc : ∀ i ≤ k, descend (k + 1) t t i = descend p k k i := fun i hi => by
    have := (descend_mediant (la := k + 1) (a := t) (lb := k - t + d) (b := k - t) (by omega)
      (by omega) hdetz).1 i (by omega)
    rwa [hsplit, show t + (k - t) = k by omega] at this
  have hU : christoffel X Y (k + 1) t = Y := by
    have h0 : descend (k + 1) t t 0 = true := by simp [descend, ht0]
    have hlast : descend (k + 1) t t k = false := by
      rw [descend, decide_eq_false_iff_not, show -((k : ℤ) * t) =
        (t : ℤ) + ((k + 1 : ℕ) : ℤ) * (-(t : ℤ)) by push_cast; ring, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by positivity) (by omega)]
      exact lt_irrefl _
    rw [christoffel_eq_letter_mul X Y (by omega), show k + 1 - 2 = k - 1 by omega,
      show k + 1 - 1 = k by omega, h0, hlast, segment_congr (f := hit p q (k + 1)) (t := 1)
        fun i hi => ?_, eq_inv_of_mul_eq_one_left hS]
    · simp [letter]
    · rw [hdesc _ (by omega), hit_eq_descend hqD]
      have hw := (descend_wider (la := k + 1) (a := t) (lb := k - t + d) (b := k - t) hdetz
        (by omega) (i := 1 + i) (by omega)).1
      rw [hsplit, show t + (k - t) = k by omega] at hw
      rw [hw]
      simp
      omega
  rw [hU] at hR hsubst
  refine eq_one_of_subst_eq_seven o.length o rfl (by rw [ho]; dsimp only; omega) X Y ?_
  rw [hsubst]
  refine Prod.ext rfl (mul_right_cancel (b := Y⁻¹ * X) ?_)
  rw [← mul_assoc, eq_inv_of_mul_eq_one_right hR]
  group

/-- **Type VIII**: `p ∣ k² - k - 1`; the knot makes `k - 1` steps. -/
theorem killsBoth_eight {p q k : ℕ} (hp : 2 ≤ p) (hk : 2 ≤ k) (hkp : k < p)
    (hviii : (p : ℤ) ∣ (k : ℤ) ^ 2 - k - 1) (hq : (p : ℤ) ∣ q + k + 1) :
    ∃ a m, 0 < a ∧ a < p ∧ (p : ℤ) ∣ a - q * (k - 1 : ℕ) ∧ (p : ℤ) ∣ a * (k - 1 : ℕ) + 1 ∧
      KillsBoth p q (k - 1) a m := by
  obtain ⟨t', ht⟩ := hviii
  have ht0 : 0 < t' := by
    by_contra hcon
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hcon) (show (0 : ℤ) ≤ p by omega)]
  lift t' to ℕ using ht0.le with t
  have hpk : k + 2 ≤ p := by
    by_contra hcon
    obtain rfl : p = k + 1 := by omega
    obtain ⟨c, hc⟩ : ((k + 1 : ℕ) : ℤ) ∣ 1 := ⟨t - ((k : ℤ) - 2), by
      push_cast at ht ⊢; linarith⟩
    have := Int.le_of_dvd Int.one_pos ⟨c, hc⟩
    omega
  have hk3 : 3 ≤ k := by
    by_contra hcon
    obtain rfl : k = 2 := by omega
    have := Int.le_of_dvd Int.one_pos (show (p : ℤ) ∣ 1 from ⟨t, by push_cast at ht; linarith⟩)
    omega
  have htk : t + 2 ≤ k := by
    by_contra hcon
    zify at hcon hpk
    nlinarith [mul_le_mul hpk (show (k : ℤ) - 1 ≤ t by linarith) (by omega) (by omega)]
  have hqD : p ∣ q + (k + 1) := by
    exact_mod_cast (show (p : ℤ) ∣ ((q + (k + 1) : ℕ) : ℤ) by push_cast; rwa [← add_assoc])
  refine ⟨p - k, false, by omega, by omega, ?_, ?_, fun G _ X Y hR hS => ?_⟩
  · obtain ⟨c, hc⟩ := hq
    refine ⟨1 + t - c * (k - 1), ?_⟩
    push_cast [Nat.cast_sub hkp.le, Nat.cast_sub (show 1 ≤ k by omega)]
    linear_combination ht - ((k : ℤ) - 1) * hc
  · exact ⟨(k : ℤ) - 1 - t, by
      push_cast [Nat.cast_sub hkp.le, Nat.cast_sub (show 1 ≤ k by omega)]
      linear_combination -ht⟩
  obtain ⟨d, hd⟩ : ∃ d, p + t + 1 = 2 * k + d := ⟨p + t + 1 - 2 * k, by
    have : 2 * k ≤ p + t + 1 := by
      by_contra hcon
      zify at hcon hpk ht0 htk
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ (k : ℤ) - 2 - t by linarith)
        (show (0 : ℤ) ≤ (k : ℤ) + 1 - t by linarith)]
    omega⟩
  have hdet : t * d = (k + 1 - t) * (k - 2 - t) + 1 := by
    zify [show t ≤ k - 2 by omega, show 2 ≤ k by omega, show t ≤ k + 1 by omega] at hd ⊢
    linear_combination (-(t : ℤ)) * hd - ht
  obtain ⟨o, ho⟩ := exists_substMatrix_eq t (k + 1 - t) (k - 2 - t) d hdet
  have hsubst := subst_eq_segment Y X o
  rw [ho] at hsubst
  simp only [show t + (k - 2 - t) = k - 2 by omega] at hsubst
  have hdetz : (t : ℤ) * ((k + 1 - t + d : ℕ) : ℤ) - ((k + 1 - t : ℕ) : ℤ) * ((k - 2 : ℕ) : ℤ) = 1 := by
    zify [show t ≤ k - 2 by omega, show 2 ≤ k by omega, show t ≤ k + 1 by omega] at hdet ⊢
    linear_combination hdet
  have hsplit : k - 2 + (k + 1 - t + d) = p := by omega
  have hs := descend_split Y X (la := k - 2) (a := t) (lb := k + 1 - t + d) (b := k + 1 - t)
    (by omega) (by omega) hdetz
  rw [hsplit, show t + (k + 1 - t) = k + 1 by omega] at hs
  set f := fun i => !hit p q (p - k) (1 + i) with hf
  -- the complementary sequence from the first place on is the rotation by `k + 1`
  have hshift : ∀ i < p, f i = (descend p (k + 1) (k + 1) i && decide (i ≠ 0)) := fun i hi => by
    have hp0 : (0 : ℤ) < p := by omega
    simp only [hf, hit_eq_descend hqD, descend, ← Bool.decide_and, ← decide_not, decide_eq_decide]
    push_cast [Nat.cast_sub hkp.le]
    set ρ := (-((i : ℤ) * (k + 1))) % (p : ℤ) with hρ
    set σ := (-((1 + (i : ℤ)) * (k + 1))) % (p : ℤ) with hσ
    have hρ0 : 0 ≤ ρ := Int.emod_nonneg _ hp0.ne'
    have hρ1 : ρ < p := Int.emod_lt_of_pos _ hp0
    have hσ' : σ = if ρ < k + 1 then ρ - (k + 1) + p else ρ - (k + 1) := by
      have : σ = (ρ - (k + 1)) % (p : ℤ) := by
        rw [hρ, Int.emod_sub_emod, hσ]; ring_nf
      rw [this]
      split
      · rw [← Int.add_mul_emod_self_left (b := (p : ℤ)) (c := 1), mul_one,
          Int.emod_eq_of_lt (by omega) (by omega)]
      · exact Int.emod_eq_of_lt (by omega) (by omega)
    have hzero : ρ = 0 ↔ i = 0 := by
      refine ⟨fun h => ?_, fun h => by simp [hρ, h]⟩
      have hco : IsCoprime (p : ℤ) ((k : ℤ) + 1) :=
        ⟨(t : ℤ), -((k : ℤ) - 2), by linear_combination -ht⟩
      have := hco.dvd_of_dvd_mul_right (dvd_neg.1 (Int.dvd_of_emod_eq_zero (hρ ▸ h)))
      by_contra hne
      have := Int.le_of_dvd (by omega) this
      omega
    rw [hσ']
    split <;> omega
  have hX0 : hit p q (p - k) 0 = true := by simp [hit]; omega
  have hA : segment Y X f 0 (k - 2) = X * Y⁻¹ * christoffel Y X (k - 2) t := by
    obtain ⟨n, hn⟩ : ∃ n, k - 2 = n + 1 := ⟨k - 3, by omega⟩
    rw [← hs.1, hn, segment_succ, segment_succ, segment_congr (e := f)
      (f := descend p (k + 1) (k + 1)) (t := 0 + 1) fun i hi => by
        rw [hshift _ (by omega)]; simp]
    rw [hshift 0 (by omega), show descend p (k + 1) (k + 1) 0 = true by simp [descend]]
    simp [letter]
  have hB : segment Y X f (k - 2) (k + 1 - t + d) =
      christoffel Y X (k + 1 - t + d) (k + 1 - t) := by
    rw [← hs.2]
    exact segment_congr fun i hi => by rw [hshift _ (by omega)]; simp; omega
  have hR' : segment Y X f 0 p = 1 := by
    refine segment_rotate (e := f) (f := fun i => !hit p q (p - k) i) (c := p - 1) (by omega)
      (fun i hi => ?_) (by rw [segment_not]; exact hR)
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp only [hf, Nat.zero_add, Nat.mod_eq_of_lt (show p - 1 < p by omega), show 1 + (p - 1) = p
        by omega]
      simp [hit]
    · simp only [hf]
      rw [show i + (p - 1) = i - 1 + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
        show 1 + (i - 1) = i by omega]
  rw [show p = k - 2 + (k + 1 - t + d) from hsplit.symm, segment_add, Nat.zero_add, hA, hB] at hR'
  have hS' : segment Y X f 0 (k - 2) * Y = 1 := by
    rw [show k - 1 - 1 = k - 2 by omega, ← segment_not] at hS
    rw [← hS, segment_congr (e := f) (f := fun i => !hit p q (p - k) i) (t := 1) fun i hi => by
      simp [hf]]
    rfl
  rw [hA] at hS'
  have hU : christoffel Y X (k - 2) t = Y * X⁻¹ * Y⁻¹ := by
    calc christoffel Y X (k - 2) t
        = Y * X⁻¹ * (X * Y⁻¹ * christoffel Y X (k - 2) t * Y) * Y⁻¹ := by group
      _ = Y * X⁻¹ * Y⁻¹ := by rw [hS', mul_one]
  rw [hU] at hR' hsubst
  have h := eq_one_of_subst_eq_eight o.length o rfl (by rw [ho]; dsimp only; omega) Y X (by
    rw [hsubst]
    refine Prod.ext rfl ?_
    calc _ = Y * (X * Y⁻¹ * (Y * X⁻¹ * Y⁻¹) * christoffel Y X (k + 1 - t + d) (k + 1 - t)) := by
          group
      _ = _ := by rw [hR', mul_one])
  exact ⟨h.2, h.1⟩

end FarFloer.BergeWords
