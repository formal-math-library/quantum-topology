/-
Meetings of a periodic curve with its translates along its own axis.
-/
import Canon.Lemmas.BorderedFloer.CurvePosition.Meeting
import Canon.Lemmas.BorderedFloer.CurvePosition.SelfMeeting
import Canon.Lemmas.BorderedFloer.CurvePosition.Strip

/-!
# Meetings along the axis

Let `W = V ^ n`.  In coordinates in which `W` is the shift by one, `V` is the shift by `1 / n`.  A
curve that `W` shifts by one period meets its translate by a power of `V` that is not one of `W`
twice at least in every period: between the times where its second coordinate is largest and least
and between the times where it is least and largest.

## Main definitions

* `BorderedFloer.CurvePosition.Strip.pow`: the coordinates of a power.

## Main results

* `BorderedFloer.CurvePosition.exists_pair_shift_eq`: two meetings of a periodic graph with a
  shift of it.
* `BorderedFloer.CurvePosition.Strip.exists_two_meetings`: two meetings in every period.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace BorderedFloer.CurvePosition

open PuncturedTorus

namespace Strip

variable {V : FreeGroup (Fin 2)} (S : Strip V)

/-- The powers act as whole shifts. -/
theorem act_zpow_toFun (m : ℤ) (t y : ℝ) :
    act (V ^ m) (S.toFun (t, y)) = S.toFun (t + m, y) :=
  ((S.isEquivariantCurve_line (σ := fun _ => y) continuous_const fun _ => rfl).apply_add_intCast
    t m).symm

/-- The coordinates in which the `n`-th power is the shift by one. -/
def pow {n : ℕ} (hn : n ≠ 0) : Strip (V ^ n) where
  toFun x := S.toFun (n * x.1, x.2)
  coord z := ((S.coord z).1 / n, (S.coord z).2)
  mem_disc _ := S.mem_disc _
  coord_toFun x := by
    rw [S.coord_toFun]
    simp [mul_div_cancel_left₀ x.1 (Nat.cast_ne_zero.2 hn)]
  toFun_coord z hz := by
    simp only [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn : (n : ℝ) ≠ 0)]
    exact S.toFun_coord z hz
  contDiff_toFun := S.contDiff_toFun.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
  contDiffAt_coord z hz :=
    ((S.contDiffAt_coord z hz).fst.div_const _).prodMk (S.contDiffAt_coord z hz).snd
  act_toFun t y := by
    rw [← zpow_natCast, S.act_zpow_toFun]
    simp [mul_add]

/-- In the coordinates of the `n`-th power the element is the shift by `1 / n`. -/
theorem pow_act_zpow_toFun {n : ℕ} (hn : n ≠ 0) (m : ℤ) (t y : ℝ) :
    act (V ^ m) ((S.pow hn).toFun (t, y)) = (S.pow hn).toFun (t + m / n, y) := by
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  show act (V ^ m) (S.toFun (n * t, y)) = S.toFun (n * (t + m / n), y)
  rw [S.act_zpow_toFun, mul_add, mul_div_cancel₀ _ this]

end Strip

variable {τ φ : ℝ → ℝ}

/-- A function that grows by one over every period grows by `k` over `k` periods. -/
theorem apply_add_intCast_of_shift (hτ1 : ∀ t, τ (t + 1) = τ t + 1) (t : ℝ) (k : ℤ) :
    τ (t + k) = τ t + k := by
  have h : Function.Periodic (fun u => τ u - u) 1 := fun u => by simp only [hτ1]; ring
  have := h.int_mul k t
  simp only [mul_one] at this
  linarith

/-- Between a time where a periodic function is least and one where it is largest it takes a
value again at a time shifted by `a`. -/
theorem exists_shift_eq_mem_Icc (hτ : Continuous τ) (hτ1 : ∀ t, τ (t + 1) = τ t + 1)
    (hφ : Continuous φ) (a : ℝ) {p q : ℝ} (hpq : p ≤ q) (hp : ∀ x, φ p ≤ φ x)
    (hq : ∀ x, φ x ≤ φ q) :
    ∃ s ∈ Icc p q, ∃ t, τ s = τ t + a ∧ φ s = φ t := by
  obtain ⟨K, hK⟩ : ∃ K, ∀ s ∈ Icc p q, |τ s - a - τ 0| ≤ K := by
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hτ.sub continuous_const).sub continuous_const).continuousOn (s := Icc p q)
      (f := fun s => τ s - a - τ 0)
    exact ⟨K, hK⟩
  obtain ⟨N, hN⟩ := exists_nat_gt K
  set e : ℝ → ℝ := fun u => p + (q - p) * ((u + 1) / 2)
  have he : ∀ u, |u| ≤ 1 → e u ∈ Icc p q := fun u hu => by
    obtain ⟨h1, h2⟩ := abs_le.1 hu
    constructor <;> simp only [e] <;> nlinarith
  have hτN : ∀ b : ℤ, τ b = τ 0 + b := fun b => by
    rw [← apply_add_intCast_of_shift hτ1 0 b, zero_add]
  set F : ℝ × ℝ → ℝ × ℝ := fun x =>
    (φ (e x.1) - φ (N * x.2), τ (N * x.2) + a - τ (e x.1))
  obtain ⟨x, hx, hx0⟩ : ∃ x : ℝ × ℝ, max |x.1| |x.2| ≤ 1 ∧ F x = 0 := by
    by_contra hno
    push Not at hno
    obtain ⟨x, hx, hx0⟩ := exists_zero_of_boundary (F := F) (by fun_prop) LinearMap.id
      Function.injective_id (z₀ := 0) (by simp) fun x hx u hu h0 => by
        obtain ⟨hu0, hu1⟩ := hu
        rcases hu0.eq_or_lt with rfl | hu0
        · exact hno x hx.le (by simpa using h0)
        obtain ⟨hx1, hx2⟩ : |x.1| ≤ 1 ∧ |x.2| ≤ 1 := max_le_iff.1 hx.le
        have hKx := abs_le.1 (hK _ (he _ hx1))
        have hτ2 := hτN N
        have hτ2' := hτN (-N)
        push_cast at hτ2 hτ2'
        simp only [F, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          Prod.fst_zero, Prod.snd_zero, LinearMap.id_coe, id_eq, sub_zero, smul_eq_mul] at h0
        obtain ⟨e1, e2⟩ := h0
        rcases max_cases |x.1| |x.2| with ⟨hm, -⟩ | ⟨hm, -⟩ <;> rw [hm] at hx
        · rcases (abs_eq zero_le_one).1 hx with hv | hv <;>
            simp only [hv, e, add_self_div_two, neg_add_cancel, zero_div, mul_one, mul_zero,
              add_zero, add_sub_cancel] at e1
          · nlinarith [hq (N * x.2)]
          · nlinarith [hp (N * x.2)]
        · rcases (abs_eq zero_le_one).1 hx with hv | hv <;>
            simp only [hv, mul_one, mul_neg, hτ2, hτ2'] at e2
          · nlinarith
          · nlinarith
    exact hno x hx hx0
  simp only [F, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at hx0
  exact ⟨e x.1, he _ (max_le_iff.1 hx).1, N * x.2, by linarith [hx0.2], by linarith [hx0.1]⟩

/-- A periodic function takes a value again at a time shifted by `a`, no whole number, at two
different pairs of times at least in every period. -/
theorem exists_pair_shift_eq (hτ : Continuous τ) (hτ1 : ∀ t, τ (t + 1) = τ t + 1)
    (hφ : Continuous φ) (hφ1 : Function.Periodic φ 1) {a : ℝ} (ha : ∀ k : ℤ, a ≠ k) :
    ∃ x y : ℝ × ℝ, (τ x.1 = τ x.2 + a ∧ φ x.1 = φ x.2) ∧ (τ y.1 = τ y.2 + a ∧ φ y.1 = φ y.2) ∧
      (Int.fract x.1, Int.fract x.2) ≠ (Int.fract y.1, Int.fract y.2) := by
  by_contra hno
  push Not at hno
  have hper : ∀ (s : ℝ) (k : ℤ), φ (s + k) = φ s := fun s k => by
    simpa using hφ1.int_mul k s
  have hfr : ∀ s, φ (Int.fract s) = φ s := fun s => by
    rw [← hper (Int.fract s) ⌊s⌋, Int.fract_add_floor]
  have hsurj : Function.Surjective τ := fun r => by
    have h := intermediate_value_univ (X := ℝ) ((⌊r - τ 0⌋ : ℤ) : ℝ) ((⌊r - τ 0⌋ + 1 : ℤ) : ℝ) hτ
    refine h ⟨?_, ?_⟩
    · rw [← zero_add ((⌊r - τ 0⌋ : ℤ) : ℝ), apply_add_intCast_of_shift hτ1]
      linarith [Int.floor_le (r - τ 0)]
    · rw [← zero_add ((⌊r - τ 0⌋ + 1 : ℤ) : ℝ), apply_add_intCast_of_shift hτ1]
      push_cast
      linarith [Int.lt_floor_add_one (r - τ 0)]
  by_cases hconst : ∀ s t, φ s = φ t
  · obtain ⟨s, hs⟩ := hsurj (τ 0 + a)
    obtain ⟨s', hs'⟩ := hsurj (τ (1 / 2) + a)
    have := congrArg Prod.snd
      (hno (s, 0) (s', 1 / 2) ⟨hs, hconst _ _⟩ ⟨hs', hconst _ _⟩)
    norm_num [Int.fract] at this
  obtain ⟨u, -, hu⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hφ.continuousOn
  obtain ⟨v, -, hv⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hφ.continuousOn
  have hmem : ∀ s : ℝ, Int.fract s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  have hu : ∀ s, φ s ≤ φ u := fun s => hfr s ▸ hu (hmem s)
  have hv : ∀ s, φ v ≤ φ s := fun s => hfr s ▸ hv (hmem s)
  have hneg : ∀ {p q : ℝ}, p ≤ q → (∀ x, φ x ≤ φ p) → (∀ x, φ q ≤ φ x) →
      ∃ s ∈ Icc p q, ∃ t, τ s = τ t + a ∧ φ s = φ t := fun hpq hp hq => by
    obtain ⟨s, hs, t, h1, h2⟩ := exists_shift_eq_mem_Icc hτ hτ1 (φ := fun x => -φ x) hφ.neg a hpq
      (fun x => neg_le_neg (hp x)) fun x => neg_le_neg (hq x)
    exact ⟨s, hs, t, h1, neg_inj.1 h2⟩
  have hend : ∀ u v : ℝ, (∀ x, φ x ≤ φ u) → (∀ x, φ v ≤ φ x) →
      ∀ s t, τ s = τ t + a → φ s = φ t →
        Int.fract s = Int.fract u ∨ Int.fract s = Int.fract v := by
    intro u v hu hv s t h1 h2
    set v' := v + ⌊u - v⌋
    have hv' : ∀ x, φ v' ≤ φ x := fun x => by rw [hper]; exact hv x
    have hv'' : ∀ x, φ (v' + 1) ≤ φ x := fun x => by rw [hφ1]; exact hv' x
    have hl : v' ≤ u := by simp only [v']; linarith [Int.floor_le (u - v)]
    have hr : u ≤ v' + 1 := by simp only [v']; linarith [Int.lt_floor_add_one (u - v)]
    obtain ⟨s₁, hs₁, t₁, h11, h12⟩ := exists_shift_eq_mem_Icc hτ hτ1 hφ a hl hv' hu
    obtain ⟨s₂, hs₂, t₂, h21, h22⟩ := hneg hr hu hv''
    have e1 := congrArg Prod.fst (hno (s₁, t₁) (s, t) ⟨h11, h12⟩ ⟨h1, h2⟩)
    have e2 := congrArg Prod.fst (hno (s₂, t₂) (s, t) ⟨h21, h22⟩ ⟨h1, h2⟩)
    simp only at e1 e2
    obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 (e2.trans e1.symm)
    rw [mem_Icc] at hs₁ hs₂
    have hk0 : (0 : ℤ) ≤ k := by
      have : (0 : ℝ) ≤ k := by rw [← hk]; linarith
      exact_mod_cast this
    have hk1 : k ≤ 1 := by
      have : (k : ℝ) ≤ 1 := by rw [← hk]; linarith
      exact_mod_cast this
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · left
      rw [← e1]
      congr 1
      push_cast at hk
      linarith
    · right
      rw [← e1, show s₁ = v' by push_cast at hk; linarith]
      exact Int.fract_add_intCast _ _
  obtain ⟨s, -, t, h1, h2⟩ := exists_shift_eq_mem_Icc hτ hτ1 hφ a (p := v + ⌊u - v⌋) (q := u)
    (by linarith [Int.floor_le (u - v)]) (fun x => by rw [hper]; exact hv x) hu
  have hst : Int.fract s ≠ Int.fract t := fun e => by
    obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 e
    rw [show s = t + k by linarith, apply_add_intCast_of_shift hτ1] at h1
    exact ha k (by linarith)
  have hne : φ u ≠ φ v := fun e => hconst fun x y =>
    le_antisymm ((hu x).trans (e.le.trans (hv y))) ((hu y).trans (e.le.trans (hv x)))
  rcases hend u v hu hv s t h1 h2 with hs | hs
  · have hsu : φ s = φ u := by rw [← hfr s, hs, hfr]
    rcases hend t v (fun x => by rw [← h2, hsu]; exact hu x) hv s t h1 h2 with hs' | hs'
    · exact hst hs'
    · exact hne (by rw [← hsu, ← hfr s, hs', hfr])
  · have hsv : φ s = φ v := by rw [← hfr s, hs, hfr]
    rcases hend u t hu (fun x => by rw [← h2, hsv]; exact hv x) s t h1 h2 with hs' | hs'
    · exact hne (by rw [← hsv, ← hfr s, hs', hfr])
    · exact hst hs'

/-- A curve that `V ^ n` shifts by one period meets each translate by a power of `V` that is not
one of `V ^ n` at two different pairs of times at least in every period. -/
theorem Strip.exists_two_meetings {V : FreeGroup (Fin 2)} (S : Strip V) {n : ℕ} (hn : n ≠ 0)
    {L : ℝ → ℝ × ℝ} (hL : IsEquivariantCurve (V ^ n) L) {r : ℤ} (hr : ¬ (n : ℤ) ∣ r) :
    ∃ x y : ℝ × ℝ, L x.1 = act (V ^ r) (L x.2) ∧ L y.1 = act (V ^ r) (L y.2) ∧
      (Int.fract x.1, Int.fract x.2) ≠ (Int.fract y.1, Int.fract y.2) := by
  set T := S.pow hn
  have hc : Continuous fun t => T.coord (L t) := continuous_iff_continuousAt.2 fun t =>
    (T.contDiffAt_coord _ (hL.2.1 t)).continuousAt.comp hL.1.continuousAt
  have hco : ∀ t, T.coord (L (t + 1)) = ((T.coord (L t)).1 + 1, (T.coord (L t)).2) := fun t => by
    rw [hL.2.2, T.coord_act (hL.2.1 t)]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hmeet : ∀ s t, (T.coord (L s)).1 = (T.coord (L t)).1 + r / n →
      (T.coord (L s)).2 = (T.coord (L t)).2 → L s = act (V ^ r) (L t) := fun s t h1 h2 => by
    rw [← T.toFun_coord _ (hL.2.1 s), ← T.toFun_coord _ (hL.2.1 t),
      ← Prod.eta (T.coord (L t)), S.pow_act_zpow_toFun hn, ← h1, ← h2]
  obtain ⟨x, y, hx, hy, hne⟩ := exists_pair_shift_eq (τ := fun t => (T.coord (L t)).1)
    (φ := fun t => (T.coord (L t)).2) hc.fst (fun t => by simp only [hco]) hc.snd
    (fun t => by simp only [hco]) (a := r / n) fun k e => hr ⟨k, by
      rw [div_eq_iff hn'] at e
      exact_mod_cast e.trans (mul_comm _ _)⟩
  exact ⟨x, y, hmeet _ _ hx.1 hx.2, hmeet _ _ hy.1 hy.2, hne⟩

end BorderedFloer.CurvePosition
