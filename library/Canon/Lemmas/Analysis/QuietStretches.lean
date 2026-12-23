/-
Functions that grow little over short times and over stretches of little energy.
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Quiet stretches

Let a function grow by at most `C` over times of length one, and over quiet stretches, on which all
windows of a fixed size have little energy.  If the whole energy is bounded, then there are few
windows that are not quiet, and the function grows by a bounded amount altogether.

## Main results

* `exists_le_add_of_quiet`
-/

open Set MeasureTheory

/-- A function that grows by at most `C` over times of length one. -/
private theorem le_add_nat_mul {f : ℝ → ℝ} {a b C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s t, a ≤ s → s ≤ t → t ≤ s + 1 → t ≤ b → f t ≤ f s + C) {s t : ℝ} (has : a ≤ s)
    (hst : s ≤ t) (htb : t ≤ b) {n : ℕ} (hn : t ≤ s + n) : f t ≤ f s + n * C := by
  induction n generalizing s with
  | zero =>
    obtain rfl : s = t := le_antisymm hst (by simpa using hn)
    simp
  | succ n ih =>
    push_cast at hn ⊢
    obtain h1 | h1 := le_total t (s + 1)
    · nlinarith [h s t has hst h1 htb, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · linarith [h s (s + 1) has (by linarith) le_rfl (h1.trans htb),
        ih (has.trans (by linarith)) h1 (by linarith)]

/-- The growth between times which are not near the ends, by induction on the energy. -/
private theorem le_add_of_integral_le {e f : ℝ → ℝ} {a b C R ι L : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hR : 0 < R) (hι : 0 < ι) (hm : 1 + 2 * R ≤ m) (he : Continuous e) (he0 : ∀ t, 0 ≤ e t)
    (h1 : ∀ s t, a ≤ s → s ≤ t → t ≤ s + 1 → t ≤ b → f t ≤ f s + C)
    (h2 : ∀ s t, a + R ≤ s → s ≤ t → t + R ≤ b →
      (∀ τ ∈ Icc s t, ∫ σ in (τ - R)..(τ + R), e σ ≤ ι) → f s ≤ L → f t ≤ f s + C)
    (n : ℕ) {s t : ℝ} (has : a + R ≤ s) (hst : s ≤ t) (htb : t + R ≤ b)
    (hn : ∫ τ in (s - R)..b, e τ ≤ n * ι) (hL : f s + (n + 1) * ((m + 1) * C) ≤ L) :
    f t ≤ f s + (n + 1) * ((m + 1) * C) := by
  have hi (c d : ℝ) : IntervalIntegrable e volume c d := he.intervalIntegrable _ _
  have hI {c d : ℝ} (h : c ≤ d) : 0 ≤ ∫ τ in c..d, e τ :=
    intervalIntegral.integral_nonneg h fun τ _ => he0 τ
  have hK : 0 ≤ (m + 1) * C := by positivity
  have hK1 : C ≤ (m + 1) * C := le_mul_of_one_le_left hC (by simp)
  induction n generalizing s with
  | zero =>
    rw [Nat.cast_zero, zero_add, one_mul] at hL ⊢
    refine (h2 s t has hst htb (fun τ hτ => ?_) (by linarith)).trans (by linarith)
    have h3 := intervalIntegral.integral_add_adjacent_intervals (hi (s - R) (τ - R)) (hi _ b)
    have h4 := intervalIntegral.integral_add_adjacent_intervals (hi (τ - R) (τ + R)) (hi _ b)
    rw [Nat.cast_zero, zero_mul] at hn
    linarith [hI (c := s - R) (d := τ - R) (by linarith [hτ.1]),
      hI (c := τ + R) (d := b) (by linarith [hτ.2])]
  | succ n ih =>
    push_cast at hn hL ⊢
    have hnK : 0 ≤ n * ((m + 1) * C) := by positivity
    let S : Set ℝ := {τ | τ ∈ Icc s t ∧ ι < ∫ σ in (τ - R)..(τ + R), e σ}
    obtain hS | hS := S.eq_empty_or_nonempty
    · have h3 := h2 s t has hst htb (fun τ hτ => not_lt.1 fun h => (hS ▸ ⟨hτ, h⟩ : τ ∈ (∅ : Set ℝ)))
        (by linarith)
      linarith
    obtain ⟨r, ⟨hr, hrι⟩, hrS⟩ := exists_lt_of_csInf_lt hS (lt_add_one (sInf S))
    -- up to the time `x` there is no loud time
    obtain ⟨x, hsx, hrx, hxr, hfx⟩ : ∃ x, s ≤ x ∧ r ≤ x + 1 ∧ x ≤ r ∧ f x ≤ f s + C := by
      obtain h3 | h3 := le_total (r - 1) s
      · exact ⟨s, le_rfl, by linarith, hr.1, by linarith⟩
      · refine ⟨r - 1, h3, by linarith, by linarith, h2 s _ has h3 (by linarith [hr.2])
          (fun τ hτ => not_lt.1 fun h => ?_) (by linarith)⟩
        have h4 : sInf S ≤ τ := csInf_le ⟨s, fun _ h => h.1.1⟩
          ⟨⟨hτ.1, by linarith [hτ.2, hr.2]⟩, h⟩
        linarith [hτ.2]
    obtain h3 | h3 := le_total t (r + 2 * R)
    · obtain h4 | h4 := le_total x t
      · have h5 := le_add_nat_mul hC h1 (by linarith) h4 (by linarith) (n := m) (by linarith)
        linarith
      · linarith [hr.2, hfx, (le_antisymm (hxr.trans hr.2) h4 : x = t) ▸ hfx]
    · have h4 := le_add_nat_mul hC h1 (s := x) (t := r + 2 * R) (by linarith) (by linarith)
        (by linarith) (n := m) (by linarith)
      have h5 := intervalIntegral.integral_add_adjacent_intervals (hi (s - R) (r - R)) (hi _ b)
      have h6 := intervalIntegral.integral_add_adjacent_intervals (hi (r - R) (r + R)) (hi _ b)
      have h7 := ih (s := r + 2 * R) (by linarith [hr.1]) h3
        (by
          rw [show r + 2 * R - R = r + R by ring]
          linarith [hI (c := s - R) (d := r - R) (by linarith [hr.1])]) (by linarith)
      linarith

/-- **Quiet stretches**: a function grows by a bounded amount, if it does so over times of length
one and over all stretches on which the windows have little energy. -/
theorem exists_le_add_of_quiet (A C : ℝ) {R ι : ℝ} (hR : 0 < R) (hι : 0 < ι) : ∃ M,
    ∀ (e f : ℝ → ℝ) (a b L : ℝ), Continuous e → (∀ t, 0 ≤ e t) → ∫ τ in a..b, e τ ≤ A →
      (∀ s t, a ≤ s → s ≤ t → t ≤ s + 1 → t ≤ b → f t ≤ f s + C) →
      (∀ s t, a + R ≤ s → s ≤ t → t + R ≤ b →
        (∀ τ ∈ Icc s t, ∫ σ in (τ - R)..(τ + R), e σ ≤ ι) → f s ≤ L + M → f t ≤ f s + C) →
      ∀ s t, a ≤ s → s ≤ t → t ≤ b → f s ≤ L → f t ≤ f s + M := by
  set m := ⌈1 + 2 * R⌉₊
  have hm : 1 + 2 * R ≤ m := Nat.le_ceil _
  set n := ⌈A / ι⌉₊
  have hn : A ≤ n * ι := (div_le_iff₀ hι).1 (Nat.le_ceil _)
  refine ⟨m * C + (n + 1) * ((m + 1) * C) + m * C,
    fun e f a b L he he0 hA h1 h2 s t has hst htb hs => ?_⟩
  have hC : 0 ≤ C := by linarith [h1 s s has le_rfl (by linarith) (hst.trans htb)]
  have hm0 : 0 ≤ m * C := by positivity
  have hn0 : 0 ≤ (n + 1) * ((m + 1) * C) := by positivity
  have h3 {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (h : t ≤ s + R) :
      f t ≤ f s + m * C := le_add_nat_mul hC h1 has hst htb (by linarith)
  obtain h4 | h4 := le_total t (max s (a + R))
  · obtain h5 | h5 := le_max_iff.1 h4
    · linarith [h3 has hst htb (by linarith)]
    · linarith [h3 has hst htb (by linarith)]
  obtain ⟨x, hsx, hax, hxt, hxs⟩ : ∃ x, s ≤ x ∧ a + R ≤ x ∧ x ≤ t ∧ x ≤ s + R :=
    ⟨_, le_max_left _ _, le_max_right _ _, h4, max_le (by linarith) (by linarith)⟩
  have h5 := h3 has hsx (hxt.trans htb) hxs
  obtain h6 | h6 := le_total b (x + R)
  · linarith [h3 (has.trans hsx) hxt htb (htb.trans h6)]
  obtain ⟨y, hxy, hyb, hyt, hty⟩ : ∃ y, x ≤ y ∧ y + R ≤ b ∧ y ≤ t ∧ t ≤ y + R := by
    obtain h7 | h7 := le_total (t + R) b
    · exact ⟨t, hxt, h7, le_rfl, by linarith⟩
    · exact ⟨b - R, by linarith, by linarith, by linarith, by linarith⟩
  have h7 : ∫ τ in (x - R)..b, e τ ≤ ∫ τ in a..b, e τ :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl
      (ae_of_all _ he0) (he.intervalIntegrable _ _)
  have h8 := le_add_of_integral_le hC hR hι hm he he0 h1 h2 n hax hxy hyb (by linarith)
    (by linarith)
  linarith [h3 (by linarith) hyt htb hty]
