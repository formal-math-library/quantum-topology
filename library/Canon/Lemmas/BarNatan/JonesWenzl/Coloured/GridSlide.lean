/-
Caps slide through grids of crossings.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Slide
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CurlComplex

/-!
# Caps through grids of crossings

The grid `gridWord n m` moves the last `m` of `n + m` strands across the first `n`.  A cap on top
of it on two strands of either group slides to the bottom of that group by pair moves alone, with
degree and shift the number of strands of the other group, and leaves the grid with two strands
less in its group.

## Main results

* `BarNatan.TwistSlide.slide_gridWord_left`: a cap on the strands that come from the right.
* `BarNatan.TwistSlide.slide_gridWord_right`: a cap on the strands that come from the left.
-/

namespace BarNatan

namespace TwistSlide

/-- Moving a range of positions down by two. -/
theorem range'_map_sub_two {s : ℕ} (hs : 2 ≤ s) (k : ℕ) :
    (List.range' s k).map (· - 2) = List.range' (s - 2) k := by
  refine List.ext_getElem (by simp) fun x _ _ => ?_
  simp
  omega

/-- A cap slides down by one through a run of crossings that starts left of it. -/
theorem slide_range' {N p s k : ℕ} (hs : s < p) (hp : p < s + k) (hN : s + k < N) :
    Slide N p (List.range' s k) (List.range' s (k - 2)) (p - 1) 1 1 := by
  obtain ⟨q, rfl⟩ : ∃ q, p = s + q + 1 := ⟨p - (s + 1), by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, k = q + 1 + 1 + r := ⟨k - (q + 2), by omega⟩
  have h₁ : Slide N (s + q + 1) (List.range' s q) (List.range' s q) (s + q + 1) 0 0 :=
    Slide.farLeftWord (by omega) _ fun x hx => by
      have := List.mem_range'_1.1 hx
      omega
  have h₂ : Slide N (s + q + 1) [s + q, s + q + 1] [] (s + q) 1 1 :=
    Slide.pair (by omega) (by omega) (Or.inl rfl)
  have h₃ : Slide N (s + q) (List.range' (s + q + 2) r)
      ((List.range' (s + q + 2) r).map (· - 2)) (s + q) 0 0 :=
    Slide.farRightWord (by omega) _ fun x hx => by
      have := List.mem_range'_1.1 hx
      omega
  refine (h₁.append (h₂.append h₃)).congr rfl ?_ ?_ (by omega) (by omega) (by omega)
  · rw [show q + 1 + 1 + r = q + (r + 1 + 1) by omega, ← List.range'_append_1, List.range'_succ,
      List.range'_succ]
    simp [Nat.add_assoc]
  · rw [range'_map_sub_two (by omega), show q + 1 + 1 + r - 2 = q + r by omega,
      ← List.range'_append_1, show s + q + 2 - 2 = s + q by omega]
    rfl

/-- **A cap on two strands coming from the left slides to their bottom ends**, one pair move for
each chain of the grid. -/
theorem slide_gridWord_right {N n i : ℕ} (hi : i + 1 < n) :
    ∀ m : ℕ, n + m ≤ N → Slide N (m + i) (gridWord n m) (gridWord (n - 2) m) i m m
  | 0, hN => (Slide.nil (by omega)).congr (by omega) rfl rfl rfl rfl rfl
  | m + 1, hN =>
    (((slide_range' (p := m + 1 + i) (s := m) (k := n) (by omega) (by omega) (by omega)).congr
      rfl rfl rfl (show m + 1 + i - 1 = m + i by omega) rfl rfl).append
      (slide_gridWord_right hi m (by omega))).congr rfl rfl rfl rfl (by omega) (by omega)

/-- **A cap on two strands coming from the right slides to their bottom ends**, one pair move for
each strand it passes. -/
theorem slide_gridWord_left {N n p : ℕ} :
    ∀ m : ℕ, p + 1 < m → n + m ≤ N →
      Slide N p (gridWord n m) (gridWord n (m - 2)) (n + p) n n
  | 0, hp, _ => absurd hp (by omega)
  | m + 1, hp, hN => by
    rcases Nat.lt_or_ge (p + 1) m with h | h
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
      have h₁ : Slide N p (List.range' (m' + 2) n) ((List.range' (m' + 2) n).map (· - 2)) p 0 0 :=
        Slide.farRightWord (by omega) _ fun x hx => by
          have := List.mem_range'_1.1 hx
          omega
      refine (h₁.append (slide_gridWord_left (m' + 2) h (by omega))).congr rfl rfl ?_ rfl
        (by omega) (by omega)
      rw [range'_map_sub_two (by omega)]
      rfl
    · obtain rfl : m = p + 1 := by omega
      have h₁ := Slide.far (farEquiv_interleave p n) (slide_pairs (n := N) n p (by omega))
      have h₂ : Slide N (p + n) (gridWord n p) (gridWord n p) (p + n) 0 0 :=
        Slide.farLeftWord (by omega) _ fun x hx => by
          have := lt_of_mem_gridWord x hx
          omega
      refine (h₁.append h₂).congr rfl ?_ ?_ (by omega) (by omega) (by omega)
      · simp [gridWord]
      · simp

end TwistSlide

end BarNatan
