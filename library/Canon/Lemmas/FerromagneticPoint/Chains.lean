/-
Chains of boxes that start at a small segment.
-/
import Canon.Lemmas.FerromagneticPoint.Rectangles

/-!
# Chains of boxes

Boxes that grow from scale to scale connect a small segment with the far side of a large box.  Two
such chains that end in the same strip connect two segments that are far from each other.

## Main results

* `ComparisonTheorems.RandomBond.Tells.turn`: gluing around a corner.
* `ComparisonTheorems.RandomBond.tells_chain`: a segment and the far side of a large box.
* `ComparisonTheorems.RandomBond.tells_segments`: two segments at a large distance.
-/

open Finset
open scoped Classical Function
open ToricCode (edgeFaces)

namespace ComparisonTheorems.RandomBond

variable {L : ℕ} [NeZero L] {q ε₁ ε₂ ε₃ ε₄ : ℝ} {x₁ x₂ x₃ y₁ y₂ y₃ : ℕ}

/-- **Around a corner.** A box that tells a set `A` on its left from its right side is continued
upwards by a box over its right end. -/
theorem Tells.turn (hq : 0 < q ∧ q < 1) (hx₁ : x₁ ≤ x₂) (hx₂ : x₂ < x₃) (hy₁ : y₁ < y₂)
    (hy₂ : y₂ ≤ y₃) (hx₃ : x₃ + 2 ≤ L) (hy₃ : y₃ + 2 ≤ L) {A : Set (ZMod L × ZMod L)}
    (hA : ∀ v ∈ A, v.1.val ≤ x₂)
    (h₁ : Tells (edgeFaces L) (fun _ => q) (box L x₁ x₃ y₁ y₂) A (box L x₃ x₃ y₁ y₂) ε₁)
    (h₂ : Tells (edgeFaces L) (fun _ => q) (box L x₂ x₃ y₁ y₃) (box L x₂ x₃ y₁ y₁)
      (box L x₂ x₃ y₃ y₃) ε₂)
    (h₃ : Tells (edgeFaces L) (fun _ => q) (box L x₂ x₃ y₁ y₂) (box L x₂ x₃ y₁ y₁)
      (box L x₂ x₃ y₂ y₂) ε₃)
    (h₄ : Tells (edgeFaces L) (fun _ => q) (box L x₂ x₃ y₁ y₂) (box L x₂ x₂ y₁ y₂)
      (box L x₃ x₃ y₁ y₂) ε₄) :
    Tells (edgeFaces L) (fun _ => q) (box L x₁ x₃ y₁ y₃) A (box L x₁ x₃ y₃ y₃)
      (ε₁ + ε₂ + (2 * ε₃ + 2 * ε₄)) := by
  have h₃' := h₃.witnessMean_le (fun _ => hq) (fun v hv => ?_) subset_rfl
    fun e he he' => absurd he he'
  have h₄' := h₄.witnessMean_le (fun _ => hq) (fun v hv => ?_) subset_rfl
    fun e he he' => absurd he he'
  · have h₅ := add_le_add h₃' h₄'
    rw [← witnessMean_add] at h₅
    refine Tells.mono (Tells.glue (S := box L x₂ x₃ y₁ y₂) (A₁ := box L x₂ x₂ y₁ y₂)
      (A₂ := box L x₂ x₃ y₂ y₂) (W := box L x₁ x₃ y₁ y₃) (fun _ => hq) h₁ h₂ (fun v hv => ?_)
      (fun v hv => ?_) (fun e he he' => ?_) (fun e he he' => ?_) (fun v hv hv' => ?_)
      (fun v hv hv' => ?_) ((witnessMean_mono (fun _ => hq) fun _ τ => ite_le_add ?_).trans h₅)
      (fun v hv => ?_) (fun v hv => ?_) fun v hv => ?_) subset_rfl subset_rfl (fun v hv => ?_)
        le_rfl
    · rw [mem_box] at *; omega
    · rw [mem_box] at *; omega
    · have := val_of_mem_inside (by omega) (by omega) he
      simp only [inside, Set.mem_ofPred_eq, mem_box] at *
      omega
    · have := val_of_mem_inside (by omega) (by omega) he
      simp only [inside, Set.mem_ofPred_eq, mem_box] at *
      omega
    · have := hA v hv
      rw [mem_box] at *; omega
    · rw [mem_box] at *; omega
    · rintro ⟨a, u, hu, v, hv, h⟩ ⟨a', u', hu', v', hv', h'⟩
      obtain ⟨w, rfl, rfl⟩ := exists_of_linked_of_linked hx₂ hy₁ hx₃ (by omega) hu' hv' hu hv h' h
      refine ⟨_, (not_linked_of_linked hx₂ hy₁ hx₃ (by omega) hu hv h).1, fun u hu v hv h => ?_⟩
      obtain ⟨w, hw, hw'⟩ := exists_of_linked_of_linked hx₂ hy₁ hx₃ (by omega) hu' hv' hv hu h'
        h.symm
      exact hw' hw
    · rw [mem_box] at *; omega
    · rw [mem_box] at *; omega
    · rw [mem_box] at *; omega
    · rw [mem_box] at *; omega
  · rw [mem_box] at *; omega
  · rw [mem_box] at *; omega

variable {A : Set (ZMod L × ZMod L)} {b m x y x' y' : ℕ} {δ ε : ℝ}

/-- **A chain of boxes.** A box that tells a small set from its right side is continued by a box of
twice the size.  The coordinates are exchanged. -/
theorem Tells.grow (hq : 0 < q ∧ q < 1) (hm : 1 ≤ m) (hL : 4 * m + 2 ≤ L)
    (hA : ∀ v ∈ A, v.1.val ≤ m)
    (h : Tells (edgeFaces L) (fun _ => q) (box L 0 (2 * m) 0 m) A (box L (2 * m) (2 * m) 0 m) ε)
    (h₁ : RectTells L q (4 * m) m δ) (h₂ : RectTells L q m m δ) :
    Tells (edgeFaces L) (fun _ => q) (box L 0 (2 * (2 * m)) 0 (2 * m)) (Prod.swap ⁻¹' A)
      (box L (2 * (2 * m)) (2 * (2 * m)) 0 (2 * m)) (ε + 5 * δ) := by
  refine (Tells.turn hq (Nat.zero_le m) (by omega) (by omega) (by omega) (by omega) (by omega) hA h
    (h₁.column (by omega) (zero_add _) (by omega) (by omega)) (h₂.column (by omega) (zero_add _)
      (by omega) (by omega)) (h₂.row (by omega) (zero_add _) (by omega) (by omega))).swap
        (fun v hv => ?_) (fun v hv => hv) (fun v hv => ?_) |>.mono subset_rfl subset_rfl subset_rfl
          (by linarith)
  · rw [mem_box] at *
    exact ⟨by simpa [← mul_assoc] using hv.2, hv.1⟩
  · rw [mem_box] at *
    exact ⟨by simpa [← mul_assoc] using hv.2, hv.1⟩

/-- **From a segment to all scales.** If the errors of all long rectangles are small, then a segment
and the far side of a large box are connected by a chain of boxes. -/
theorem tells_chain (hq : 0 < q ∧ q < 1) (hb : 1 ≤ b)
    (h : ∀ n ≥ b, ∀ a ≤ 16 * n, a + 2 ≤ L → 2 * n + 2 ≤ L → RectTells L q a n (δ / n)) (k : ℕ)
    (hm : m = 4 ^ k * b) (hL : 2 * m + 2 ≤ L) :
    Tells (edgeFaces L) (fun _ => q) (box L 0 (2 * m) 0 m) (box L 0 0 0 b)
      (box L (2 * m) (2 * m) 0 m) (11 * (δ / b) - 10 * (δ / m)) := by
  induction k generalizing m with
  | zero =>
    obtain rfl : m = b := by omega
    exact Tells.mono (h m le_rfl (2 * m) (by omega) hL hL) subset_rfl subset_rfl subset_rfl
      (by linarith)
  | succ k ih =>
    obtain ⟨n, hn⟩ : ∃ n, n = 4 ^ k * b := ⟨_, rfl⟩
    have hbn : 1 * b ≤ 4 ^ k * b := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by norm_num))
    obtain rfl : m = 2 * (2 * n) := by rw [hm, hn]; ring
    have h1 := (ih hn (by omega)).grow hq (by omega) (by omega) (fun v hv => by
      rw [mem_box] at hv; omega) (h n (by omega) _ (by omega) (by omega) (by omega))
      (h n (by omega) _ (by omega) (by omega) (by omega))
    have h2 := h1.grow hq (by omega) (by omega) (fun v hv => by
      rw [Set.mem_preimage, mem_box] at hv; exact hv.2.2.trans (by omega))
      (h (2 * n) (by omega) _ (by omega) (by omega) (by omega))
      (h (2 * n) (by omega) _ (by omega) (by omega) (by omega))
    refine h2.mono subset_rfl subset_rfl subset_rfl (le_of_eq ?_)
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    push_cast
    field_simp
    ring

/-- **To the top.** A segment anywhere in a large square and the top of a larger square. -/
theorem tells_top (hq : 0 < q ∧ q < 1) (hb : 1 ≤ b)
    (h : ∀ n ≥ b, ∀ a ≤ 16 * n, a + 2 ≤ L → 2 * n + 2 ≤ L → RectTells L q a n (δ / n)) (k : ℕ)
    (hm : m = 4 ^ k * b) (hL : 3 * m + 2 ≤ L) (hx : x ≤ m) (hy : y ≤ m) :
    Tells (edgeFaces L) (fun _ => q) (box L x (x + 2 * m) y (3 * m)) (box L x x y (y + b))
      (box L x (x + 2 * m) (3 * m) (3 * m)) (11 * (δ / b) - 5 * (δ / m)) := by
  have hbm : 1 * b ≤ 4 ^ k * b := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by norm_num))
  have key {x₁ x₂ y₁ y₂ : ℕ} (hx₂ : x₂ ≤ 2 * m) (hy₂ : y₂ ≤ m) :
      Set.MapsTo (· + ((x : ZMod L), (y : ZMod L))) (box L x₁ x₂ y₁ y₂)
        (box L (x + x₁) (x + x₂) (y + y₁) (y + y₂)) := fun v hv => by
    rw [mem_box] at *
    rw [Prod.fst_add, Prod.snd_add, val_add_natCast hv.1.2 (by omega),
      val_add_natCast hv.2.2 (by omega)]
    omega
  have h1 := (tells_chain hq hb h k hm (by omega)).add _ (key le_rfl le_rfl)
    (key (Nat.zero_le _) (by omega)) (key le_rfl le_rfl)
  refine (h1.turn (x₂ := x + m) (y₃ := 3 * m) hq (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (fun v hv => by rw [mem_box] at hv; omega)
    ((h m (by omega) (3 * m - y) (by omega) (by omega) (by omega)).column (by omega) (by omega)
      (by omega) (by omega))
    ((h m (by omega) m (by omega) (by omega) (by omega)).column (by omega) (by omega)
      (by omega) (by omega))
    ((h m (by omega) m (by omega) (by omega) (by omega)).row (by omega) (by omega)
      (by omega) (by omega))).mono subset_rfl subset_rfl subset_rfl (by linarith)

/-- **Two segments.** If the errors of all long rectangles are small, then the relative sign of two
small segments is known, however large their distance is. -/
theorem tells_segments (hq : 0 < q ∧ q < 1) (hb : 1 ≤ b) (hδ : 0 ≤ δ)
    (h : ∀ n ≥ b, ∀ a ≤ 16 * n, a + 2 ≤ L → 2 * n + 2 ≤ L → RectTells L q a n (δ / n)) (k : ℕ)
    (hm : m = 4 ^ k * b) (hL : 3 * m + 2 ≤ L) (hx : x ≤ m) (hy : y ≤ m) (hx' : x' ≤ m)
    (hy' : y' ≤ m) :
    Tells (edgeFaces L) (fun _ => q) Set.univ (box L x x y (y + b)) (box L x' x' y' (y' + b))
      (22 * (δ / b)) := by
  have hbm : 1 * b ≤ 4 ^ k * b := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by norm_num))
  have h1 := tells_top hq hb h k hm hL hx hy
  have h2 := (tells_top hq hb h k hm hL hx' hy').symm
  have h3 := ((h m (by omega) (3 * m) (by omega) (by omega) (by omega)).row (x₁ := 0) (y₁ := 2 * m)
    (zero_add _) rfl (by omega) (by omega)).witnessMean_le (fun _ => hq) (fun v hv => ?_)
      subset_rfl fun e he he' => absurd he he'
  · refine (Tells.glue (S := box L 0 (3 * m) (2 * m) (2 * m + m))
      (A₁ := box L 0 (3 * m) (2 * m) (2 * m)) (A₂ := box L 0 (3 * m) (2 * m) (2 * m))
      (fun _ => hq) h1 h2 (fun v hv => ?_) (fun v hv => ?_) (fun e he he' => ?_)
      (fun e he he' => ?_) (fun v hv hv' => ?_) (fun v hv hv' => ?_)
      ((witnessMean_mono (fun _ => hq) fun _ τ => ite_le_ite_of_imp ?_).trans h3)
      (Set.subset_univ _) (Set.subset_univ _) (Set.subset_univ _)).mono subset_rfl subset_rfl
        subset_rfl ?_
    · rw [mem_box] at *; omega
    · rw [mem_box] at *; omega
    · have := val_of_mem_inside (by omega) (by omega) he
      simp only [inside, Set.mem_ofPred_eq, mem_box] at *
      omega
    · have := val_of_mem_inside (by omega) (by omega) he
      simp only [inside, Set.mem_ofPred_eq, mem_box] at *
      omega
    · rw [mem_box] at *; omega
    · rw [mem_box] at *; omega
    · rintro ⟨a, u, hu, v, hv, h⟩
      refine ⟨a, fun u' hu' v' hv' h' => ?_, fun u' hu' v' hv' h' => ?_⟩
      · obtain ⟨w, hw, hw'⟩ := exists_of_linked_of_linked (by omega) (by omega) (by omega)
          (by omega) hu hv hu' (by rw [mem_box] at *; omega) h h'
        exact hw' hw
      · obtain ⟨w, hw, hw'⟩ := exists_of_linked_of_linked (by omega) (by omega) (by omega)
          (by omega) hu hv hu' (by rw [mem_box] at *; omega) h h'
        exact hw' hw
    · have : 0 ≤ δ / m := by positivity
      linarith
  · rw [mem_box] at *; omega

end ComparisonTheorems.RandomBond
