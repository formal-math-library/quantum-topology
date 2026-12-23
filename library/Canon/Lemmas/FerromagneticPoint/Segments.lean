/-
Spins at a large distance from each other.
-/
import Canon.Lemmas.FerromagneticPoint.Chains
import Canon.Lemmas.FerromagneticPoint.FiniteEnergy
import Canon.Lemmas.FerromagneticPoint.TorusMagnetisation

/-!
# Spins at a large distance from each other

The relative sign of two small segments is known if the errors of long rectangles are small.  When
the bonds of the segments are not told, something is still known about the relative sign of two
spins, because a finite number of bonds changes the knowledge by a bounded factor only.

## Main definitions

* `ComparisonTheorems.RandomBond.segment`: the bonds of a vertical segment.

## Main results

* `ComparisonTheorems.RandomBond.Tells.signError_le`: a window and bonds that are told.
* `ComparisonTheorems.RandomBond.le_one_sub_signError`: two spins at a large distance.
* `ComparisonTheorems.RandomBond.exists_le_meanSquaredMagnetisation`: the finite-size criterion for the
  magnetisation.
-/

open Finset
open scoped Classical Function
open ToricCode (edgeFaces)

namespace ComparisonTheorems.RandomBond

section Network

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {ends : E → V × V}
  {p : E → ℝ} {W A B : Set V} {ε : ℝ}

/-- If the bonds in a window tell the relative sign of two sets, and the bonds in `T` are told and
join the spins of each set, then the relative sign of two spins in these sets is known. -/
theorem Tells.signError_le (h : ∀ e, 0 < p e ∧ p e < 1) (hF : Tells ends p W A B ε) {T : Set E}
    {u v : V} (hA : ∀ σ : V → ZMod 2, (∀ e ∈ T, cut ends σ e = 0) → ∀ w ∈ A, σ w = σ u)
    (hB : ∀ σ : V → ZMod 2, (∀ e ∈ T, cut ends σ e = 0) → ∀ w ∈ B, σ w = σ v) :
    signError ends (Tᶜ.indicator p) u v ≤ 2 * ε := by
  obtain ⟨F, h0, -, h2, h3⟩ := hF
  obtain ⟨F', h0', h1', h3', h4⟩ := exists_dependsOn h Tᶜ h0
  have hp : ∀ e, 0 ≤ Tᶜ.indicator p e ∧ Tᶜ.indicator p e ≤ 1 := fun e => by
    have := h e
    rw [Set.indicator_apply]
    split_ifs <;> constructor <;> linarith
  -- bonds that are told are never wrong
  have h5 : ∀ c : E → ZMod 2, noise (Tᶜ.indicator p) c * (if ∀ e ∈ T, c e = 0 then 0 else 1) = 0 :=
    fun c => by
      split_ifs with hc
      · rw [mul_zero]
      · push Not at hc
        obtain ⟨e, he, hce⟩ := hc
        rw [mul_one]
        exact prod_eq_zero (mem_univ e) ((if_neg hce).trans (Set.indicator_of_notMem (by simpa) p))
  refine (pairProb_le_two_mul_sum (noise_nonneg (fun e => (hp e).1) fun e => (hp e).2)
    (F := fun c => F' c + if ∀ e ∈ T, c e = 0 then 0 else 1) (fun c => ?_)
    fun c x s hxs => ?_).trans ?_
  · have := h0' c
    positivity
  · have h6 := h0' (c + cut ends x)
    have h7 := h0' (c + cut ends s)
    by_cases hx : ∀ e ∈ T, (c + cut ends x) e = 0
    · by_cases hs : ∀ e ∈ T, (c + cut ends s) e = 0
      · have h8 : ∀ e ∈ T, cut ends (x + s) e = 0 := fun e he => by
          have h9 := hx e he
          have h10 := hs e he
          rw [Pi.add_apply] at h9 h10
          rw [map_add, Pi.add_apply]
          linear_combination h9 + h10 - CharTwo.add_self_eq_zero (c e)
        have h9 := h4 (cut ends (x + s)) (fun e he => h8 e (not_not.1 he))
          (fun c' => h2 c' _ _ _ (fun h => hxs ?_) (hA _ h8) (hB _ h8)) (c + cut ends x)
        · have h10 : c + cut ends x + cut ends (x + s) = c + cut ends s := by
            rw [map_add]
            ext e
            simp only [Pi.add_apply]
            linear_combination CharTwo.add_self_eq_zero (cut ends x e)
          rw [h10] at h9
          simpa only [if_pos hx, if_pos hs, add_zero] using h9
        · rw [Pi.add_apply, Pi.add_apply] at h
          linear_combination h + CharTwo.add_self_eq_zero (x v) - CharTwo.add_self_eq_zero (s u)
      · rw [if_neg hs]
        have : (0 : ℝ) ≤ if ∀ e ∈ T, (c + cut ends x) e = 0 then 0 else 1 := by positivity
        linarith
    · rw [if_neg hx]
      have : (0 : ℝ) ≤ if ∀ e ∈ T, (c + cut ends s) e = 0 then 0 else 1 := by positivity
      linarith
  · simp only [mul_add, h5, add_zero]
    have := noiseMean_congr h1' fun e he => (Set.indicator_of_mem he p).symm
    exact mul_le_mul_of_nonneg_left ((this.symm.trans h3').trans_le h3) zero_le_two

/-- **Finite energy.** One bond more is told, and no bond at one of its ends has been told yet. -/
theorem one_sub_signError_insert_le {q r : ℝ} (hr : 0 < r) (hrq : r ≤ q) (hqr : q ≤ 1 / 2 - r)
    {T : Set E} {e₀ : E} {w : V} (he₀ : cut ends (Pi.single w 1) e₀ ≠ 0)
    (hT : ∀ e ∈ T, cut ends (Pi.single w 1) e = 0) {m : ℕ}
    (hm : #{e | cut ends (Pi.single w 1) e ≠ 0} ≤ m) (u v : V) :
    1 - 2 * signError ends ((insert e₀ T)ᶜ.indicator fun _ => q) u v ≤
      (r⁻¹) ^ (m + 2) * (1 - 2 * signError ends (Tᶜ.indicator fun _ => q) u v) := by
  have h1 : ((insert e₀ T)ᶜ.indicator fun _ => q) =
      Function.update (Tᶜ.indicator fun _ => q) e₀ 0 := by
    ext e
    rcases eq_or_ne e e₀ with rfl | he
    · simp
    · simp [he, Set.indicator_apply]
  rw [h1]
  refine one_sub_signError_update_le ends (fun e => ?_) (fun e => ?_) hr ?_ (Pi.single w 1) he₀
    (fun e he => ?_) hm u v
  · rw [Set.indicator_apply]
    split_ifs <;> linarith
  · rw [Set.indicator_apply]
    split_ifs <;> linarith
  · rw [Set.indicator_apply]
    split_ifs <;> linarith
  · rwa [Set.indicator_of_mem (show e ∈ Tᶜ from fun h => he (hT e h))]

end Network

variable {L : ℕ} [NeZero L]

/-- The bonds between the faces `(x, y)`, `(x, y + 1)`, …, `(x, y + b)`. -/
def segment (x y : ZMod L) (b : ℕ) : Set (ZMod L × ZMod L × Fin 2) :=
  (fun j : ℕ => (x, y + j + 1, 0)) '' Set.Iio b

omit [NeZero L] in
/-- If no bond of the segment is cut, then all its faces have the same spin. -/
theorem eq_of_cut_segment {x y : ZMod L} {b : ℕ} {σ : ZMod L × ZMod L → ZMod 2}
    (h : ∀ e ∈ segment x y b, cut (edgeFaces L) σ e = 0) {j : ℕ} (hj : j ≤ b) :
    σ (x, y + j) = σ (x, y) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : σ (x, y + j + 1) + σ (x, y + j + 1 - 1) = 0 :=
      h _ (Set.mem_image_of_mem _ (show j < b from hj))
    rw [add_sub_cancel_right, ih (by omega), CharTwo.add_eq_zero] at h1
    rw [Nat.cast_succ, ← add_assoc, h1]

omit [NeZero L] in
/-- The bonds at the face `w`. -/
theorem eq_of_cut_single_ne_zero {w : ZMod L × ZMod L} {e : ZMod L × ZMod L × Fin 2}
    (he : cut (edgeFaces L) (Pi.single w 1) e ≠ 0) :
    (edgeFaces L e).1 = w ∨ (edgeFaces L e).2 = w := by
  by_contra! hc
  exact he (by rw [cut_apply, Pi.single_eq_of_ne hc.1, Pi.single_eq_of_ne hc.2, add_zero])

/-- A face has four bonds. -/
theorem card_cut_single_le (w : ZMod L × ZMod L) :
    #{e | cut (edgeFaces L) (Pi.single w 1) e ≠ 0} ≤ 4 := by
  refine (card_le_card fun e he => ?_).trans (card_le_four (a := (w.1, w.2, 0))
    (b := (w.1, w.2 + 1, 0)) (c := (w.1, w.2, 1)) (d := (w.1 + 1, w.2, 1)))
  have h := eq_of_cut_single_ne_zero (mem_filter.1 he).2
  obtain ⟨x, y, i⟩ := e
  revert h
  fin_cases i <;> rintro (rfl | rfl) <;> simp [edgeFaces]

/-- **Finite energy for a segment.** The bonds of a segment are told, which has no face in common
with the bonds that have been told before. -/
theorem one_sub_signError_segment_le {q r : ℝ} (hr : 0 < r) (hrq : r ≤ q) (hqr : q ≤ 1 / 2 - r)
    {T : Set (ZMod L × ZMod L × Fin 2)} {x y : ZMod L} {b : ℕ} (hb : b < L)
    (hT : ∀ e ∈ T, (edgeFaces L e).1.1 ≠ x ∧ (edgeFaces L e).2.1 ≠ x) (u v : ZMod L × ZMod L) :
    1 - 2 * signError (edgeFaces L) ((segment x y b ∪ T)ᶜ.indicator fun _ => q) u v ≤
      ((r⁻¹) ^ 6) ^ b * (1 - 2 * signError (edgeFaces L) (Tᶜ.indicator fun _ => q) u v) := by
  induction b with
  | zero => simp [segment]
  | succ b ih =>
    have h1 : segment x y (b + 1) ∪ T = insert (x, y + b + 1, 0) (segment x y b ∪ T) := by
      have : Set.Iio (b + 1) = insert b (Set.Iio b) := Set.ext fun j => by
        simp only [Set.mem_Iio, Set.mem_insert_iff]
        omega
      rw [segment, segment, ← Set.insert_union, this, Set.image_insert_eq]
    rw [h1, pow_succ', mul_assoc]
    refine (one_sub_signError_insert_le (w := (x, y + b + 1)) hr hrq hqr ?_ (fun e he => ?_)
      (card_cut_single_le _) u v).trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity))
    · have : Fact (1 < L) := ⟨by omega⟩
      have h2 : ((x, y + b + 1 - 1) : ZMod L × ZMod L) ≠ (x, y + b + 1) := by simp
      change (Pi.single _ 1 : ZMod L × ZMod L → ZMod 2) (x, y + b + 1) +
        (Pi.single _ 1 : ZMod L × ZMod L → ZMod 2) (x, y + b + 1 - 1) ≠ 0
      rw [Pi.single_eq_same, Pi.single_eq_of_ne h2, add_zero]
      exact one_ne_zero
    · by_contra hc
      have h2 := eq_of_cut_single_ne_zero hc
      have h3 : ∀ i < L, ∀ j < L, (i : ZMod L) = j → i = j := fun i hi j hj h => by
        have := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at this
      rcases he with ⟨j, hj, rfl⟩ | he
      · have hj : j < b := hj
        rcases h2 with h2 | h2
        · have h4 : y + j + 1 = y + b + 1 := congrArg Prod.snd h2
          have := h3 j (by omega) b (by omega) (add_left_cancel (add_right_cancel h4))
          omega
        · have h4 : y + j + 1 - 1 = y + b + 1 := congrArg Prod.snd h2
          rw [add_sub_cancel_right, add_assoc] at h4
          have := h3 j (by omega) (b + 1) hb (by rw [add_left_cancel h4, Nat.cast_succ])
          omega
      · rcases h2 with h2 | h2
        exacts [(hT e he).1 (congrArg Prod.fst h2), (hT e he).2 (congrArg Prod.fst h2)]

/-- **Two spins.** If the errors of all long rectangles are small, then something is known about the
relative sign of two spins, however large their distance is. -/
theorem le_one_sub_signError {q r δ : ℝ} (hr : 0 < r) (hrq : r ≤ q) (hqr : q ≤ 1 / 2 - r) {b : ℕ}
    (hb : 1 ≤ b) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 176)
    (h : ∀ n ≥ b, ∀ a ≤ 16 * n, a + 2 ≤ L → 2 * n + 2 ≤ L → RectTells L q a n (δ / n)) {k m : ℕ}
    (hm : m = 4 ^ k * b) (hL : 3 * m + 2 ≤ L) {x y x' y' : ℕ} (hx : x ≤ m) (hy : y ≤ m)
    (hx' : x' ≤ m) (hy' : y' ≤ m) (hxx' : x ≠ x') :
    (r ^ 6) ^ b * (r ^ 6) ^ b / 2 ≤
      1 - 2 * signError (edgeFaces L) (fun _ => q) ((x : ZMod L), (y : ZMod L)) (x', y') := by
  have hbm : 1 * b ≤ 4 ^ k * b := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by norm_num))
  have hq : 0 < q ∧ q < 1 := ⟨hr.trans_le hrq, by linarith⟩
  have key {x y : ℕ} (hx : x ≤ m) (hy : y ≤ m) {T : Set (ZMod L × ZMod L × Fin 2)}
      (hT : segment x y b ⊆ T) (σ : ZMod L × ZMod L → ZMod 2)
      (hσ : ∀ e ∈ T, cut (edgeFaces L) σ e = 0) (w) (hw : w ∈ box L x x y (y + b)) :
      σ w = σ (x, y) := by
    rw [mem_box] at hw
    have h1 : w.1 = x := by rw [← ZMod.natCast_zmod_val w.1, show w.1.val = x by omega]
    have h2 : w.2 = y + (w.2.val - y : ℕ) := by
      rw [← Nat.cast_add, Nat.add_sub_cancel' hw.2.1, ZMod.natCast_zmod_val]
    exact (congrArg σ (Prod.ext h1 h2)).trans
      (eq_of_cut_segment (fun e he => hσ e (hT he)) (by omega))
  have h1 := (tells_segments hq hb hδ h k hm hL hx hy hx' hy').signError_le (fun _ => hq)
    (T := segment x y b ∪ segment x' y' b) (key hx hy Set.subset_union_left)
    (key hx' hy' Set.subset_union_right)
  have h2 := one_sub_signError_segment_le (L := L) hr hrq hqr (T := segment x' y' b) (x := x)
    (y := y) (b := b) (by omega) (fun e he => ?_) (x, y) (x', y')
  · have h3 := one_sub_signError_segment_le (L := L) hr hrq hqr (T := ∅) (x := x') (y := y')
      (b := b) (by omega) (fun e he => absurd he (Set.notMem_empty e)) (x, y) (x', y')
    rw [Set.union_empty, Set.compl_empty, Set.indicator_univ] at h3
    have h4 : δ / b ≤ 1 / 176 := (div_le_self hδ (Nat.one_le_cast.2 hb)).trans hδ'
    have h5 : 0 < (r ^ 6) ^ b := by positivity
    have h6 : (r⁻¹ ^ 6) ^ b = ((r ^ 6) ^ b)⁻¹ := by rw [inv_pow, inv_pow]
    rw [h6] at h2 h3
    have h7 := h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    rw [← div_eq_inv_mul, ← div_eq_inv_mul, le_div_iff₀ h5, le_div_iff₀ h5] at h7
    nlinarith
  · obtain ⟨j, -, rfl⟩ := he
    have h3 : (x' : ZMod L) ≠ x := fun h => hxx' <| by
      have := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega), eq_comm] at this
    exact ⟨h3, h3⟩

/-- **A positive fraction.** If something is known about the relative sign of any two spins in a
square, then the magnetisation is positive. -/
theorem le_meanSquaredMagnetisation {q c : ℝ} (hq : 0 < q) (hq' : q < 1) {n : ℕ} (hn : 2 * n ≤ L)
    (hc : ∀ x < n, ∀ y < n, ∀ x' < n, ∀ y' < n, c ≤ 1 - 2 * signError (edgeFaces L) (fun _ => q)
      ((x : ZMod L), (y : ZMod L)) ((n + x' : ℕ), y')) :
    c * (n / L) ^ 4 ≤ meanSquaredMagnetisation L (ToricCode.nishimoriCoupling q) q := by
  have hL : 0 < (L : ℝ) := Nat.cast_pos.2 (NeZero.pos L)
  rw [meanSquaredMagnetisation_eq hq hq', div_pow, mul_div_assoc', ← pow_mul]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h0 : ∀ f g, 0 ≤ 1 - 2 * signError (edgeFaces L) (fun _ => q) f g := fun f g => by
    rw [← pairMean_sign]
    exact pairMean_mul_self_nonneg (noise_nonneg (fun _ => hq.le) fun _ => hq'.le) _
  -- the faces of a square
  set S : ℕ → Finset (ZMod L × ZMod L) := fun m =>
    (range n ×ˢ range n).image fun z => ((m + z.1 : ℕ), (z.2 : ZMod L)) with hS
  have hcard : ∀ m ≤ n, #(S m) = n ^ 2 := fun m hm => by
    rw [hS, card_image_of_injOn, card_product, card_range, pow_two]
    rintro ⟨x, y⟩ hz ⟨x', y'⟩ hz' h
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hz hz'
    have h1 := congrArg (ZMod.val ∘ Prod.fst) h
    have h2 := congrArg (ZMod.val ∘ Prod.snd) h
    simp only [Function.comp_apply] at h1 h2
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h1 h2
    exact Prod.ext (by simpa using h1) h2
  calc c * n ^ 4 = ∑ f ∈ S 0, ∑ g ∈ S n, c := by
        rw [sum_const, sum_const, hcard 0 (Nat.zero_le _), hcard n le_rfl]
        simp only [nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ∑ f ∈ S 0, ∑ g ∈ S n, (1 - 2 * signError (edgeFaces L) (fun _ => q) f g) := by
        refine sum_le_sum fun f hf => sum_le_sum fun g hg => ?_
        obtain ⟨⟨x, y⟩, hz, rfl⟩ := mem_image.1 hf
        obtain ⟨⟨x', y'⟩, hz', rfl⟩ := mem_image.1 hg
        simp only [mem_product, mem_range] at hz hz'
        simpa using hc x hz.1 y hz.2 x' hz'.1 y' hz'.2
    _ ≤ ∑ f ∈ S 0, ∑ g, (1 - 2 * signError (edgeFaces L) (fun _ => q) f g) :=
        sum_le_sum fun f _ => sum_le_univ_sum_of_nonneg (h0 f)
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun f => sum_nonneg fun g _ => h0 f g

omit [NeZero L] in
/-- **The finite-size criterion for the magnetisation.** If the bonds in one rectangle twice as long
as high tell its left side from its right side well enough, then the magnetisation does not tend to
zero. -/
theorem exists_le_meanSquaredMagnetisation {q : ℝ} (hq : 0 < q) (hq' : q < 1 / 2) {b : ℕ}
    (hb : 1 ≤ b)
    (h : ∀ (L : ℕ) [NeZero L], 2 * b + 2 ≤ L → RectTells L q (2 * b) b (1 / 4000)) :
    ∃ c > 0, ∃ N, ∀ n ≥ N,
      c ≤ meanSquaredMagnetisation (n + 2) (ToricCode.nishimoriCoupling q) q := by
  obtain ⟨N, hN⟩ := exists_rectTells ⟨hq, by linarith⟩ hb h (show (0 : ℝ) < 1 / 176 by norm_num)
  obtain ⟨d, hd, hd'⟩ : ∃ d, 2 ≤ d ∧ N ≤ d := ⟨N + 2, by omega, by omega⟩
  obtain ⟨r, hr, hrq, hqr⟩ : ∃ r > 0, r ≤ q ∧ q ≤ 1 / 2 - r :=
    ⟨min q (1 / 2 - q), lt_min hq (by linarith), min_le_left _ _,
      by linarith [min_le_right q (1 / 2 - q)]⟩
  refine ⟨(r ^ 6) ^ d * (r ^ 6) ^ d / 2 * (1 / 40) ^ 4, by positivity, 12 * d, fun n hn => ?_⟩
  -- the largest scale
  obtain ⟨k, hk, hk'⟩ : ∃ k, 3 * (4 ^ k * d) ≤ n ∧ n < 12 * (4 ^ k * d) := by
    have hd0 : 0 < 3 * d := by omega
    have h1 := Nat.pow_log_le_self 4 (Nat.div_pos (show 3 * d ≤ n by omega) hd0).ne'
    have h2 := Nat.lt_pow_succ_log_self (b := 4) (by norm_num) (n / (3 * d))
    rw [Nat.le_div_iff_mul_le hd0] at h1
    rw [Nat.div_lt_iff_lt_mul hd0, pow_succ] at h2
    exact ⟨_, by linarith, by linarith⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 4 ^ k * d := ⟨_, rfl⟩
  have hdm : 1 * d ≤ 4 ^ k * d := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by norm_num))
  refine le_trans ?_ (le_meanSquaredMagnetisation (n := m / 2) hq (by linarith) (by omega)
    (c := (r ^ 6) ^ d * (r ^ 6) ^ d / 2) fun x hx y hy x' hx' y' hy' => ?_)
  · refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ?_ 4) (by positivity)
    rw [div_le_div_iff₀ (by norm_num) (by positivity), one_mul]
    have : n + 2 ≤ m / 2 * 40 := by omega
    exact_mod_cast this
  · exact le_one_sub_signError hr hrq hqr (by omega) (by norm_num) le_rfl
      (fun i hi a ha h1 h2 => hN i (hd'.trans hi) _ a ha h1 h2) hm (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)

end ComparisonTheorems.RandomBond
