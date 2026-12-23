/-
The area of a rational Dyck path, counted on the lattice squares of the real plane.
-/
import Canon.Lemmas.TorusLinkHomology.DyckPathCalculus
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card

/-!
# The area of a rational Dyck path

The number `RationalDyck.area m n π` is computed from the vertices of the path `π`.  The source
counts the lattice squares between the path and the diagonal.  Here the path is drawn in the real
plane, and the lattice squares of the whole plane that lie in the region between it and the diagonal
are counted.

## Main results

* `Checks.DyckPathArea.square_subset_between_iff`: the squares in that region.
* `Checks.DyckPathArea.area_eq_ncard`: their number is the area of the path.
-/

namespace Checks.DyckPathArea

open RationalDyck

/-- The path `π` in the real plane: the union of its steps. -/
def drawnPath (π : List (ℕ × ℕ)) : Set (ℝ × ℝ) :=
  ⋃ i ∈ Set.Iio π.length, segment ℝ (((vertex π i).1 : ℝ), ((vertex π i).2 : ℝ))
    (((vertex π (i + 1)).1 : ℝ), ((vertex π (i + 1)).2 : ℝ))

/-- The closed region between the diagonal and the path `π`: the points on or above the line through
`(0, 0)` and `(m, n)` that lie on or below a point of the path. -/
def between (m n : ℕ) (π : List (ℕ × ℕ)) : Set (ℝ × ℝ) :=
  {p | n * p.1 ≤ m * p.2 ∧ ∃ t, p.2 ≤ t ∧ (p.1, t) ∈ drawnPath π}

/-- The closed lattice square of side `1` with the lower left corner `c`. -/
def square (c : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Set.Icc (c.1 : ℝ) (c.1 + 1) ×ˢ Set.Icc (c.2 : ℝ) (c.2 + 1)

variable {m n : ℕ} {π : List (ℕ × ℕ)}

/-- A lattice square of the plane lies between a Dyck path and the diagonal exactly when it is one
of the squares counted by `RationalDyck.area`. -/
theorem square_subset_between_iff (hπ : π ∈ dyckPaths m n) (c : ℤ × ℤ) :
    square c ⊆ between m n π ↔ ∃ a b : ℕ, c = (↑a, ↑b) ∧ (a < m ∧ b < n) ∧
      0 ≤ level m n (a + 1, b) ∧ ∃ i ≤ π.length, (vertex π i).1 = a ∧ b + 1 ≤ (vertex π i).2 := by
  obtain ⟨hs, hsum, -⟩ := (Path.mem_dyckPaths_iff m n π).1 hπ
  obtain ⟨x, y⟩ := c
  constructor
  · intro h
    -- the middle of the upper side is below a step over it, which is horizontal
    obtain ⟨-, t, ht, hmem⟩ := h (a := ((x : ℝ) + 1 / 2, (y : ℝ) + 1))
      ⟨⟨by simp, by norm_num⟩, ⟨by simp, le_rfl⟩⟩
    simp only [drawnPath, Set.mem_iUnion, Set.mem_Iio] at hmem
    obtain ⟨i, hi, r, r', hr, hr', hrr, heq⟩ := hmem
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 heq
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h1 h2 ht
    rcases Path.step_cases hs hi with hstep | hstep
    · have hv := Path.vertex_succ_of_right hstep
      have hle := Path.vertex_le_sum π (i + 1)
      rw [hv, hsum] at hle
      rw [hv] at h1 h2
      push_cast at h1 h2
      have hx : x = (vertex π i).1 := by
        have e : ((x - (vertex π i).1 : ℤ) : ℝ) = r' - 1 / 2 := by
          push_cast
          linear_combination ((vertex π i).1 : ℝ) * hrr - h1
        have l1 : ((x - (vertex π i).1 : ℤ) : ℝ) < 1 := by rw [e]; linarith
        have l2 : (-1 : ℝ) < ((x - (vertex π i).1 : ℤ) : ℝ) := by rw [e]; linarith
        have l1' : x - (vertex π i).1 < 1 := by exact_mod_cast l1
        have l2' : -1 < x - (vertex π i).1 := by exact_mod_cast l2
        omega
      have hy : y + 1 ≤ (vertex π i).2 := by
        have e : (t : ℝ) = (vertex π i).2 := by linear_combination ((vertex π i).2 : ℝ) * hrr - h2
        rw [e] at ht
        exact_mod_cast ht
      -- the lower right corner is on or above the diagonal
      have hd : (n : ℤ) * (x + 1) ≤ m * y := by
        have : (n : ℝ) * (x + 1) ≤ m * y :=
          (h (a := ((x : ℝ) + 1, (y : ℝ))) ⟨⟨by simp, le_rfl⟩, ⟨le_rfl, by simp⟩⟩).1
        exact_mod_cast this
      have hm : (vertex π i).1 < m := hle.1
      have hy0 : 0 ≤ y := by
        have h0 : (0 : ℤ) ≤ m * y := le_trans (by rw [hx]; positivity) hd
        exact nonneg_of_mul_nonneg_right h0 (by omega)
      obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hy0
      have hn : (vertex π i).2 ≤ n := hle.2
      refine ⟨(vertex π i).1, b, by rw [hx], ⟨hm, by omega⟩, ?_, i, hi.le, rfl, by omega⟩
      rw [level, sub_nonneg]
      push_cast
      rw [← hx]
      exact hd
    · exfalso
      rw [Path.vertex_succ_of_up hstep, ← add_mul, hrr, one_mul] at h1
      have e : (2 * (vertex π i).1 : ℤ) = 2 * x + 1 := by
        have : (2 * (vertex π i).1 : ℝ) = 2 * x + 1 := by linear_combination 2 * h1
        exact_mod_cast this
      omega
  · rintro ⟨a, b, hc, ⟨ha, -⟩, hl, i, hi, hi1, hi2⟩ ⟨s, t⟩ ⟨⟨hs1, hs2⟩, ht1, ht2⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
    simp only [Int.cast_natCast] at hs1 hs2 ht1 ht2
    obtain ⟨j, hij, hstep, hj1⟩ := Path.exists_right_step hs (i := i) (by rw [hi1, hsum]; exact ha)
    have hv := Path.vertex_succ_of_right hstep
    refine ⟨?_, (vertex π j).2, ?_, ?_⟩
    · rw [level, sub_nonneg] at hl
      have hl' : (n : ℝ) * (a + 1) ≤ m * b := by exact_mod_cast hl
      exact (mul_le_mul_of_nonneg_left hs2 n.cast_nonneg).trans
        (hl'.trans (mul_le_mul_of_nonneg_left ht1 m.cast_nonneg))
    · have : b + 1 ≤ (vertex π j).2 := hi2.trans (Path.vertex_mono π hij).2
      exact ht2.trans (by exact_mod_cast this)
    · simp only [drawnPath, Set.mem_iUnion, Set.mem_Iio]
      refine ⟨j, (List.getElem?_eq_some_iff.1 hstep).1, a + 1 - s, s - a, by linarith, by linarith,
        by ring, ?_⟩
      rw [hv, hj1, hi1]
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        push_cast
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        ring

/-- The area of a Dyck path is the number of lattice squares of the plane that lie between the path
and the diagonal. -/
theorem area_eq_ncard (hπ : π ∈ dyckPaths m n) :
    area m n π = {c : ℤ × ℤ | square c ⊆ between m n π}.ncard := by
  have hinj : Function.Injective fun c : ℕ × ℕ => ((c.1 : ℤ), (c.2 : ℤ)) := fun c d h => by
    simpa [Prod.ext_iff] using h
  rw [area, ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ hinj]
  congr 1
  ext c
  rw [Set.mem_ofPred_eq, square_subset_between_iff hπ]
  simp only [Set.mem_image, Finset.coe_filter, Finset.mem_product, Finset.mem_range,
    Set.mem_ofPred_eq, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨h1, h2⟩, h3⟩ => ⟨a, b, h3.symm, h1, h2⟩,
    fun ⟨a, b, h1, h2, h3⟩ => ⟨a, b, ⟨h2, h3⟩, h1.symm⟩⟩

end Checks.DyckPathArea
