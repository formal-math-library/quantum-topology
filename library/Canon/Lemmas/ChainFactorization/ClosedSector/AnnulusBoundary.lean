/-
The degenerations of an annulus, block by block.
-/
import Canon.Lemmas.ChainFactorization.Cellular.BoundarySquare.Plain
import Canon.Lemmas.ChainFactorization.ClosedSector.CyclicBar

/-!
# The boundary of an annulus as a cyclic bar differential

An annulus with a word of `n` slots degenerates by letting a block of `s ≥ 2` cyclically
consecutive slots leave for a new disc.  Rotating the word by `j` puts the block at a position `i`
such that the slot at the marked point ends up first; the pairs `(i, j)` are those over which the
cyclic bar differential sums, and the sign is that of the operation times `(-1) ^ s`.

* `ChainFactorization.ClosedSector.degeneration`: the items of one degeneration.
* `ChainFactorization.ClosedSector.signedSum_splitTerms_annulus`: the boundary.
-/

universe u v w

namespace ChainFactorization.ClosedSector

variable {L : Type u} {W CI OI OO : Type}

/-- What stays on the annulus when the block of `s` letters from position `i` leaves. -/
def stayWord (u : List (ℕ × Option L)) (i s : ℕ) : List (ℕ × Option L) :=
  u.take i ++ (0, lastBrane ((u.drop i).take s)) :: u.drop (i + s)

/-- The disc made by that block. -/
def leaveWord (u : List (ℕ × Option L)) (i s : ℕ) : List (ℕ × Option L) :=
  (u.drop i).take s ++ [(1, lastBrane (if i = 0 then u else u.take i))]

/-- The items into which an annulus degenerates when that block leaves. -/
def degeneration (c : W) (u : List (ℕ × Option L)) (i s : ℕ) :
    List (CellItem L W CI OI OO) :=
  [.annulus c (stayWord u i s), .disc (leaveWord u i s), .edge 0 1]

/-- The sum over the cuts of a word by the two positions. -/
theorem cutSum_eq_sum {E : Type*} {M : Type w} [AddCommMonoid M]
    (F : List E → List E → List E → M) (x : List E) :
    cutSum F x = ∑ p ∈ (Finset.range (x.length + 1) ×ˢ Finset.range (x.length + 1)).filter
      (fun p => p.1 + p.2 ≤ x.length),
      F (x.take p.1) ((x.drop p.1).take p.2) (x.drop (p.1 + p.2)) := by
  have hr : ∀ (m : ℕ) (G : ℕ → M), ((List.range m).map G).sum = ∑ i ∈ Finset.range m, G i :=
    fun m G => (Finset.sum_range G).trans (by rw [← List.sum_ofFn, List.ofFn_eq_map,
      ← List.map_coe_finRange_eq_range, List.map_map]; rfl) |>.symm
  rw [cutSum, wordSum_eq_sum_range, hr, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [wordSum_eq_sum_range, hr, List.length_drop]
  rw [Finset.mem_range] at hi
  simp only [List.drop_drop]
  refine (Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega)) (fun k hk => ?_)
    (fun k hk => ?_))
  · simp only [Finset.mem_sdiff, Finset.mem_range] at hk
    exact if_neg (by omega)
  · simp only [Finset.mem_range] at hk
    exact (if_pos (by omega)).symm

variable {K : Type v} [CommRing K] {M : Type w} [AddCommGroup M] [Module K M]

/-- The exponent of the sign of a degeneration: that of the operation on the rotated word,
times `(-1) ^ s`. -/
def blockExponent (n s i j : ℕ) : ℤ :=
  (i : ℤ) + s * ((n : ℤ) - i - s) + j * ((n : ℤ) - 1) + s

/-- **The boundary of an annulus.** -/
theorem signedSum_splitTerms_annulus (d : ℤ) (g : List (CellItem L W CI OI OO) → M) (c : W)
    (x : List (ℕ × Option L)) :
    signedSum K g ((CellItem.annulus c x : CellItem L W CI OI OO).splitTerms d) =
      ∑ s ∈ Finset.Icc 2 x.length,
        ∑ p ∈ (Finset.range (x.length + 1) ×ˢ Finset.range x.length).filter
          (fun p => p.1 + s ≤ x.length ∧ CyclicBar.collapse p.1 s p.2 = 0),
          (((blockExponent x.length s p.1 p.2).negOnePow : ℤ) : K) •
            g (degeneration c (x.rotate (x.length - p.2)) p.1 s) := by
  classical
  rw [show (CellItem.annulus c x : CellItem L W CI OI OO).splitTerms d = _ ++ _ from rfl,
    signedSum_append, signedSum_filterMap_cuts (K := K) g
      (fun P B _ => P ≠ [] ∧ 2 ≤ B.length)
      (fun P B R => ((P.length : ℤ) + B.length * (R.length + 1),
        [CellItem.annulus c (CellItem.splitWord P B R).1, .disc (CellItem.splitWord P B R).2,
          .edge 0 1])),
    signedSum_filterMap_cuts (K := K) g (fun P _ R => P ≠ [] ∧ 2 ≤ P.length + R.length)
      (fun P M R => ((P.length : ℤ) * (M.length + R.length + 1) + R.length,
        [CellItem.annulus c ((0, lastBrane P) :: M),
          .disc (R ++ P ++ [(1, lastBrane (P ++ M))]), .edge 0 1])),
    cutSum_eq_sum, cutSum_eq_sum, ← Finset.sum_filter, ← Finset.sum_filter]
  rw [Finset.sum_sigma', ← Finset.sum_filter_add_sum_filter_not
    ((Finset.Icc 2 x.length).sigma fun s => (Finset.range (x.length + 1) ×ˢ
      Finset.range x.length).filter fun p => p.1 + s ≤ x.length ∧ CyclicBar.collapse p.1 s p.2 = 0)
    (fun z => 1 ≤ z.2.1)]
  congr 1
  · refine Finset.sum_nbij' (fun p => ⟨p.2, (p.1, 0)⟩) (fun z => (z.2.1, z.1)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨i, k⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, List.length_take,
        List.length_drop, Finset.mem_sigma, Finset.mem_Icc, ne_eq, List.take_eq_nil_iff] at h ⊢
      have hi : 1 ≤ i := Nat.one_le_iff_ne_zero.2 fun h0 => h.2.1 (Or.inl h0)
      refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, ?_⟩, hi⟩
      simp only [CyclicBar.collapse]
      split_ifs <;> omega
    · rintro ⟨s, i, j⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, List.length_take,
        List.length_drop, Finset.mem_sigma, Finset.mem_Icc, ne_eq, List.take_eq_nil_iff] at h ⊢
      obtain ⟨⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅, -⟩, hi⟩ := h
      refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_, by omega⟩
      rintro (h | h)
      · omega
      · rw [h] at h₄; simp at h₄
    · rintro ⟨i, k⟩ -
      rfl
    · rintro ⟨s, i, j⟩ h
      simp only [Finset.mem_filter, Finset.mem_sigma, CyclicBar.collapse] at h
      obtain ⟨⟨-, -, -, hc⟩, hi⟩ := h
      have : j = 0 := by split_ifs at hc <;> omega
      subst this
      rfl
    · rintro ⟨i, k⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, ne_eq,
        List.take_eq_nil_iff, List.length_take, List.length_drop] at h
      have hi : 1 ≤ i := Nat.one_le_iff_ne_zero.2 fun h0 => h.2.1 (Or.inl h0)
      simp only [Nat.sub_zero, List.rotate_length, degeneration, stayWord, leaveWord,
        if_neg (show i ≠ 0 by omega), CellItem.splitWord, List.length_take, List.length_drop]
      refine congrArg₂ (· • ·) (congrArg (fun z : ℤˣ => ((z : ℤ) : K))
        ((Int.negOnePow_eq_iff _ _).2 ⟨0, ?_⟩)) rfl
      rw [blockExponent, min_eq_left (by omega), min_eq_left (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
  · refine Finset.sum_nbij' (fun p => ⟨x.length - p.2, (0, x.length - (p.1 + p.2))⟩)
      (fun z => (z.1 - z.2.2, x.length - z.1)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, m⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, List.length_take,
        List.length_drop, Finset.mem_sigma, Finset.mem_Icc, ne_eq, List.take_eq_nil_iff] at h ⊢
      have ha : 1 ≤ a := Nat.one_le_iff_ne_zero.2 fun h0 => h.2.1 (Or.inl h0)
      refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, ?_⟩, by omega⟩
      simp only [CyclicBar.collapse]
      split_ifs <;> omega
    · rintro ⟨s, i, j⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, List.length_take,
        List.length_drop, Finset.mem_sigma, Finset.mem_Icc, ne_eq, List.take_eq_nil_iff,
        CyclicBar.collapse] at h ⊢
      obtain ⟨⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅, hc⟩, hi⟩ := h
      have : j < s := by split_ifs at hc <;> omega
      refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_, by omega⟩
      rintro (h | h)
      · omega
      · rw [h] at h₄; simp at h₄
    · rintro ⟨a, m⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
      simp only [Prod.mk.injEq]
      omega
    · rintro ⟨s, i, j⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_sigma,
        Finset.mem_Icc, CyclicBar.collapse] at h
      obtain ⟨⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅, hc⟩, hi⟩ := h
      have : j < s := by split_ifs at hc <;> omega
      simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq]
      omega
    · rintro ⟨a, m⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, ne_eq,
        List.take_eq_nil_iff, List.length_take, List.length_drop] at h
      have ha : 1 ≤ a := Nat.one_le_iff_ne_zero.2 fun h0 => h.2.1 (Or.inl h0)
      have hle : a + m ≤ x.length := h.1.2
      have hne : x.take a ≠ [] := fun h0 => h.2.1 (List.take_eq_nil_iff.1 h0)
      have hrot : x.rotate (x.length - (x.length - (a + m))) =
          x.drop (a + m) ++ x.take a ++ (x.drop a).take m := by
        rw [Nat.sub_sub_self hle, List.rotate_eq_drop_append_take hle, List.take_add,
          List.append_assoc]
      have hlen : (x.drop (a + m) ++ x.take a).length = x.length - m := by simp; omega
      have htake : (x.drop (a + m) ++ x.take a ++ (x.drop a).take m).take (x.length - m) =
          x.drop (a + m) ++ x.take a := by rw [← hlen, List.take_left]
      have hdrop : (x.drop (a + m) ++ x.take a ++ (x.drop a).take m).drop (x.length - m) =
          (x.drop a).take m := by rw [← hlen, List.drop_left]
      have hlast : lastBrane (x.drop (a + m) ++ x.take a ++ (x.drop a).take m) =
          lastBrane (x.take a ++ (x.drop a).take m) := by
        rw [List.append_assoc, CellItem.lastBrane_append (by simp [hne])]
      simp only [degeneration, stayWord, leaveWord, hrot, if_true, List.take_zero, List.nil_append,
        List.drop_zero, Nat.zero_add, htake, hdrop, hlast, CellItem.lastBrane_append hne,
        List.length_take, List.length_drop]
      refine congrArg₂ (· • ·) (congrArg (fun z : ℤˣ => ((z : ℤ) : K))
        ((Int.negOnePow_eq_iff _ _).2 ?_)) rfl
      rw [blockExponent, min_eq_left (by omega), min_eq_left (by omega), Nat.cast_sub hle,
        Nat.cast_sub (by omega)]
      push_cast
      generalize (x.length : ℤ) = n
      obtain ⟨t, ht⟩ := Int.even_mul_succ_self (n - a - m - 1)
      exact ⟨-((n - a - m) * m) - t, by linear_combination -ht⟩

end ChainFactorization.ClosedSector
