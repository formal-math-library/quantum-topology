/-
Long rectangles on the torus.
-/
import Canon.Lemmas.FerromagneticPoint.Boxes
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Long rectangles on the torus

If the bonds in a rectangle twice as long as high tell the left side from the right side with a
small error, then three such rectangles on top of each other, made longer by gluing, err much less.
So the error decreases quickly from scale to scale.

## Main definitions

* `ComparisonTheorems.RandomBond.RectTells`: a rectangle tells its left side from its right side.

## Main results

* `ComparisonTheorems.RandomBond.RectTells.lengthen`: longer rectangles.
* `ComparisonTheorems.RandomBond.RectTells.triple`: the next scale.
-/

open Finset
open scoped Classical Function
open ToricCode (edgeFaces)

namespace ComparisonTheorems.RandomBond

/-- On the torus of size `L` with the noise `q`, the bonds in a rectangle of length `a` and height
`b` tell the relative sign of its left and of its right side with error at most `ε`. -/
def RectTells (L : ℕ) [NeZero L] (q : ℝ) (a b : ℕ) (ε : ℝ) : Prop :=
  Tells (edgeFaces L) (fun _ => q) (box L 0 a 0 b) (box L 0 0 0 b) (box L a a 0 b) ε

variable {L : ℕ} [NeZero L] {q ε : ℝ} {a b x₁ x₂ y₁ y₂ : ℕ}

omit [NeZero L] in
/-- Coordinates after a translation. -/
theorem val_add_natCast {v : ZMod L} {x a : ℕ} (hv : v.val ≤ a) (h : x + a < L) :
    (v + (x : ZMod L)).val = v.val + x := by
  have := ZMod.val_natCast_of_lt (n := L) (a := x) (by omega)
  rw [ZMod.val_add_of_lt (by omega), this]

/-- A rectangle at any place. -/
theorem RectTells.row (h : RectTells L q a b ε) (hx : x₁ + a = x₂) (hy : y₁ + b = y₂)
    (hx₂ : x₂ < L) (hy₂ : y₂ < L) : Tells (edgeFaces L) (fun _ => q) (box L x₁ x₂ y₁ y₂)
      (box L x₁ x₁ y₁ y₂) (box L x₂ x₂ y₁ y₂) ε := by
  have key (c d : ℕ) (hd : d ≤ a) : Set.MapsTo (· + ((x₁ : ZMod L), (y₁ : ZMod L)))
      (box L c d 0 b) (box L (x₁ + c) (x₁ + d) y₁ y₂) := fun v hv => by
    rw [mem_box] at *
    rw [Prod.fst_add, Prod.snd_add, val_add_natCast hv.1.2 (by omega),
      val_add_natCast hv.2.2 (by omega)]
    omega
  subst hx
  exact Tells.add h _ (key 0 a le_rfl) (key 0 0 (Nat.zero_le _)) (key a a le_rfl)

/-- A rectangle turned up. -/
theorem RectTells.column (h : RectTells L q a b ε) (hx : x₁ + b = x₂) (hy : y₁ + a = y₂)
    (hx₂ : x₂ < L) (hy₂ : y₂ < L) : Tells (edgeFaces L) (fun _ => q) (box L x₁ x₂ y₁ y₂)
      (box L x₁ x₂ y₁ y₁) (box L x₁ x₂ y₂ y₂) ε :=
  (h.row hy hx hy₂ hx₂).swap (fun _ hv => hv.symm) (fun _ hv => hv.symm) fun _ hv => hv.symm

/-- A larger error. -/
theorem RectTells.mono {ε' : ℝ} (h : RectTells L q a b ε) (hε : ε ≤ ε') : RectTells L q a b ε' :=
  Tells.mono h subset_rfl subset_rfl subset_rfl hε

/-- A higher rectangle. -/
theorem RectTells.higher {b' : ℕ} (h : RectTells L q a b ε) (hb : b ≤ b') : RectTells L q a b' ε :=
  Tells.mono h (fun _ hv => ⟨hv.1, hv.2.1, hv.2.2.trans hb⟩)
    (fun _ hv => ⟨hv.1, hv.2.1, hv.2.2.trans hb⟩) (fun _ hv => ⟨hv.1, hv.2.1, hv.2.2.trans hb⟩)
    le_rfl

/-- A shorter rectangle. -/
theorem RectTells.shorter (hq : 0 < q ∧ q < 1) {a' : ℕ} (h : RectTells L q a b ε) (ha : a' ≤ a)
    (ha' : a + 2 ≤ L) (hb : b + 2 ≤ L) : RectTells L q a' b ε := by
  refine Tells.shorten (fun _ => hq) h (fun e he he' => ?_) (fun v hv => ?_) fun v hv hv' => ?_
  · have := val_of_mem_inside ha' hb he
    simp only [inside, Set.mem_ofPred_eq, mem_box] at *
    omega
  · rw [mem_box] at *; omega
  · rw [mem_box] at *; omega

/-- **Longer rectangles.** -/
theorem RectTells.lengthen (hq : 0 < q ∧ q < 1) (h : RectTells L q (2 * b) b ε) (hb : 1 ≤ b)
    (hb' : 2 * b + 2 ≤ L) (hε : 0 ≤ ε) (k : ℕ) {a : ℕ} (ha : a ≤ (k + 2) * b) (ha' : a + 2 ≤ L) :
    RectTells L q a b ((3 * k + 1) * ε) := by
  induction k generalizing a with
  | zero => exact (h.shorter hq (by omega) hb' (by omega)).mono (by simp)
  | succ k ih =>
    rcases le_or_gt a ((k + 2) * b) with hk | hk
    · exact (ih hk ha').mono (by push_cast; nlinarith)
    have h1 : 2 * b ≤ (k + 2) * b := Nat.mul_le_mul_right b (by omega)
    have h2 : (k + 1 + 2) * b = (k + 2) * b + b := by ring
    have h3 := (ih (a := a - b) (by omega) (by omega)).row (x₁ := 0) (y₁ := 0) (zero_add _)
      (zero_add _) (by omega) (by omega)
    have h4 := h.row (x₁ := a - 2 * b) (x₂ := a) (y₁ := 0) (by omega) (zero_add _) (by omega)
      (by omega)
    have h5 := (h.shorter hq (a' := b) (by omega) hb' (by omega)).column (x₁ := a - 2 * b)
      (x₂ := a - b) (y₁ := 0) (by omega) (zero_add _) (by omega) (by omega)
    refine Tells.mono (Tells.glue_right hq (Nat.zero_le _) (by omega) (by omega) (by omega) ha'
      (by omega) h3 h4 h5) subset_rfl subset_rfl subset_rfl (le_of_eq ?_)
    push_cast
    ring

/-- **The next scale.** Three rectangles on top of each other. -/
theorem RectTells.triple (hq : 0 < q ∧ q < 1) (h : RectTells L q a b ε) (ha : a + 2 ≤ L)
    (hb : 3 * b + 4 ≤ L) : RectTells L q a (3 * b + 2) (3 * ε ^ 2) := by
  refine Tells.parallel (fun _ => hq) (w := fun i => box L 0 a (i * (b + 1)) (i * (b + 1) + b))
    (fun i j hij => Set.disjoint_left.2 fun v hv hv' => ?_) (fun i => ?_) fun i v hv => ?_
  · rw [mem_box] at hv hv'
    fin_cases i <;> fin_cases j <;> simp at hij hv hv' <;> omega
  · have hi : i.val * (b + 1) ≤ 2 * (b + 1) := Nat.mul_le_mul_right _ (by omega)
    refine Tells.mono (h.row (x₁ := 0) (y₁ := i * (b + 1)) (zero_add _) rfl (by omega) (by omega))
      subset_rfl (fun v hv => ?_) (fun v hv => ?_) le_rfl <;> rw [mem_box] at * <;> omega
  · have hi : i.val * (b + 1) ≤ 2 * (b + 1) := Nat.mul_le_mul_right _ (by omega)
    rw [mem_box] at *
    omega

/-- The error of a rectangle twice as long as high is squared from scale to scale. -/
theorem RectTells.pow {c : ℝ} (hq : 0 < q ∧ q < 1) (hc : 0 ≤ c) (hb : 1 ≤ b)
    (h : 2 * b + 2 ≤ L → RectTells L q (2 * b) b (c / 1875)) (j : ℕ) {m : ℕ}
    (hm : m + 1 = 3 ^ j * (b + 1)) (hL : 2 * m + 2 ≤ L) :
    RectTells L q (2 * m) m (c ^ 2 ^ j / 1875) := by
  induction j generalizing m with
  | zero =>
    obtain rfl : m = b := by omega
    simpa using h hL
  | succ j ih =>
    have h1 : 1 * (b + 1) ≤ 3 ^ j * (b + 1) :=
      Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by norm_num))
    obtain ⟨n, hn⟩ : ∃ n, n + 1 = 3 ^ j * (b + 1) := ⟨_, Nat.sub_add_cancel (by omega)⟩
    obtain rfl : m = 3 * n + 2 := by rw [pow_succ'] at hm; linarith
    refine RectTells.mono (RectTells.triple hq (RectTells.lengthen hq (ih hn (by omega)) (by omega)
      (by omega) (by positivity) 8 (by omega) hL) hL (by omega)) (le_of_eq ?_)
    push_cast
    ring

/-- The errors of the scales decrease faster than the scales grow. -/
theorem exists_pow_mul_le (b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ J, ∀ j ≥ J, b * 3 ^ j * (1 / 2) ^ 2 ^ j ≤ δ := by
  have h := ((tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (r := 1 / 2)
    (by norm_num [abs_lt])).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_mul |b|
  rw [mul_zero] at h
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.1 (h.eventually_le_const hδ)
  refine ⟨J, fun j hj => le_trans ?_ (hJ j hj)⟩
  simp only [Function.comp_apply, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_assoc]
  have h3 : (3 : ℝ) ^ j ≤ (2 ^ j) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
  exact mul_le_mul (le_abs_self b) (mul_le_mul_of_nonneg_right h3 (by positivity)) (by positivity)
    (abs_nonneg b)

/-- **All scales.** If the error of one rectangle twice as long as high is small enough, then the
errors of all long rectangles of height `n` together are small. -/
theorem exists_rectTells (hq : 0 < q ∧ q < 1) (hb : 1 ≤ b)
    (h : ∀ (L : ℕ) [NeZero L], 2 * b + 2 ≤ L → RectTells L q (2 * b) b (1 / 4000)) {δ : ℝ}
    (hδ : 0 < δ) : ∃ N, ∀ n ≥ N, ∀ (L : ℕ) [NeZero L] (a : ℕ), a ≤ 16 * n → a + 2 ≤ L →
      2 * n + 2 ≤ L → RectTells L q a n (δ / n) := by
  obtain ⟨J, hJ⟩ := exists_pow_mul_le (b + 1) hδ
  refine ⟨3 ^ J * (b + 1), fun n hn L _ a ha hL hL' => ?_⟩
  -- the scale before `n`
  obtain ⟨j, hj, hj'⟩ : ∃ j, 3 ^ j * (b + 1) ≤ n + 1 ∧ n + 1 < 3 ^ (j + 1) * (b + 1) := by
    have h0 : 1 * (b + 1) ≤ 3 ^ J * (b + 1) :=
      Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by norm_num))
    have ht : (n + 1) / (b + 1) ≠ 0 := (Nat.div_pos (by omega) (by omega)).ne'
    exact ⟨Nat.log 3 ((n + 1) / (b + 1)), (Nat.mul_le_mul_right _ (Nat.pow_log_le_self 3 ht)).trans
      (Nat.div_mul_le_self _ _), (Nat.div_lt_iff_lt_mul (by omega)).1
        (Nat.lt_pow_succ_log_self (by norm_num) _)⟩
  have hJj : J ≤ j := by
    by_contra! hc
    have := Nat.mul_le_mul_right (b + 1) (Nat.pow_le_pow_right (n := 3) (by norm_num)
      (show j + 1 ≤ J from hc))
    omega
  have h1 : 1 * (b + 1) ≤ 3 ^ j * (b + 1) :=
    Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by norm_num))
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = 3 ^ j * (b + 1) := ⟨_, Nat.sub_add_cancel (by omega)⟩
  rw [← hm] at hj
  rw [pow_succ', mul_assoc, ← hm] at hj'
  have h2 := RectTells.pow (L := L) (c := 1 / 2) hq (by norm_num) hb
    (fun hL => (h L hL).mono (by norm_num)) j hm (by omega)
  refine ((h2.lengthen hq (by omega) (by omega) (by positivity) 62 (by omega) hL).higher
    (by omega)).mono ?_
  have hn : 0 < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hn' : (n : ℝ) ≤ 3 * ((b + 1) * 3 ^ j) := by
    have : n ≤ 3 * (m + 1) := by omega
    rw [hm] at this
    exact_mod_cast this.trans_eq (by ring)
  rw [le_div_iff₀ hn]
  refine le_trans ?_ (hJ j hJj)
  have h3 : (0 : ℝ) ≤ (1 / 2) ^ 2 ^ j := by positivity
  have h4 : (0 : ℝ) ≤ (b + 1) * 3 ^ j * (1 / 2) ^ 2 ^ j := by positivity
  have h5 := mul_le_mul_of_nonneg_left hn' h3
  push_cast
  linarith

end ComparisonTheorems.RandomBond
