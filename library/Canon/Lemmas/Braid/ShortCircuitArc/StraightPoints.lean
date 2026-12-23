/-
The points of a knot along the straightened strands.
-/
import Canon.Lemmas.Braid.ShortCircuitArc.Traverse

/-!
# The points of a knot along the straightened strands

Let the knot `K` run along the straightened strands of a word in turn
(`Braid.ShortCircuitArc.IsStraight`).  Every point of `K` is a point of a strand or lies outside
the box in the plane of the picture.

## Main statements

* `Braid.ShortCircuitArc.IsStraight.mem_or`: a parameter of the period that begins on the first
  strand is on a strand or in a gap between two strands.
* `Braid.ShortCircuitArc.IsStraight.abs_apply_one_le`: the knot stays within `1 / 2` of the plane
  of the picture.
* `Braid.ShortCircuitArc.IsStraight.apply_one_eq_zero_or`: the knot leaves the plane of the
  picture over the middle half of the box only.
-/

open Set
open scoped Manifold ContDiff

namespace Braid.ShortCircuitArc

variable {k : ℕ} {w : List (Fin (2 * k + 1 - 1) × Bool)}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {a b : ℕ → ℝ}

/-- A number between `a 0` and `b m` lies in one of the intervals `[a j, b j]` with `j ≤ m` or
in one of the gaps `(b j, a (j + 1))` with `j < m`. -/
theorem exists_mem_Icc_or_mem_Ioo (a b : ℕ → ℝ) (m : ℕ) {u : ℝ} (hu : u ∈ Icc (a 0) (b m)) :
    ∃ j ≤ m, u ∈ Icc (a j) (b j) ∨ (j < m ∧ u ∈ Ioo (b j) (a (j + 1))) := by
  induction m with
  | zero => exact ⟨0, le_rfl, Or.inl hu⟩
  | succ m ih =>
    rcases le_or_gt u (b m) with h | h
    · obtain ⟨j, hj, hj'⟩ := ih ⟨hu.1, h⟩
      refine ⟨j, hj.trans (Nat.le_succ m), ?_⟩
      rcases hj' with hj' | ⟨hjm, hj'⟩
      · exact Or.inl hj'
      · exact Or.inr ⟨by omega, hj'⟩
    · rcases lt_or_ge u (a (m + 1)) with h' | h'
      · exact ⟨m, Nat.le_succ m, Or.inr ⟨Nat.lt_succ_self m, h, h'⟩⟩
      · exact ⟨m + 1, le_rfl, Or.inl ⟨h', hu.2⟩⟩

/-- A parameter of the period that begins on the first strand is on a strand, or the knot is
there outside the box, in the plane of the picture. -/
theorem IsStraight.mem_or (hS : IsStraight w K a b) {t : ℝ}
    (ht : t ∈ Ico (a 0) (a 0 + 2 * Real.pi)) :
    (∃ j ≤ 2 * k, t ∈ Icc (a j) (b j)) ∨ (K 0 t 1 = 0 ∧ K 0 t ∉ braidBox (2 * k + 1)) := by
  rcases le_or_gt t (b (2 * k)) with h | h
  · obtain ⟨j, hj, hj' | ⟨hjm, hj'⟩⟩ := exists_mem_Icc_or_mem_Ioo a b (2 * k) ⟨ht.1, h⟩
    · exact Or.inl ⟨j, hj, hj'⟩
    · exact Or.inr (hS.out j hjm t hj')
  · exact Or.inr (hS.out_last t ⟨h, ht.2⟩)

/-- A knot along the straightened strands stays within `1 / 2` of the plane of the picture. -/
theorem IsStraight.abs_apply_one_le (hS : IsStraight w K a b) (t : ℝ) : |K 0 t 1| ≤ 1 / 2 := by
  obtain ⟨t', ht', hK⟩ := (K.periodic 0).exists_mem_Ico Real.two_pi_pos t (a 0)
  rw [hK]
  rcases hS.mem_or ht' with ⟨j, hj, hjt⟩ | ⟨h0, -⟩
  · rw [hS.on j (by omega) t' hjt]
    exact strand_abs_im_le w _ _
  · rw [h0, abs_zero]
    norm_num

/-- A point of a knot along the straightened strands lies in the plane of the picture, or over
the middle half of the box. -/
theorem IsStraight.apply_one_eq_zero_or (hS : IsStraight w K a b) (t : ℝ) :
    K 0 t 1 = 0 ∨
      ((0 ≤ K 0 t 0 ∧ K 0 t 0 ≤ 2 * (k : ℝ)) ∧ 1 / 4 < K 0 t 2 ∧ K 0 t 2 < 3 / 4) := by
  obtain ⟨t', ht', hK⟩ := (K.periodic 0).exists_mem_Ico Real.two_pi_pos t (a 0)
  rw [hK]
  rcases hS.mem_or ht' with ⟨j, hj, hjt⟩ | ⟨h0, -⟩
  · have hon := hS.on j (by omega) t' hjt
    rcases le_or_gt (1 - K 0 t' 2) (1 / 4) with h1 | h1
    · left
      rw [hon, spoint_of_le w _ h1]
      rfl
    rcases le_or_gt (3 / 4) (1 - K 0 t' 2) with h2 | h2
    · left
      rw [hon, spoint_of_ge w _ h2]
      rfl
    · right
      refine ⟨?_, by linarith, by linarith⟩
      have hre := strand_re_mem w ⟨j, by omega⟩ (w.length * flatDepth (1 - K 0 t' 2))
      have h0 : K 0 t' 0 = (strand w ⟨j, by omega⟩ (w.length * flatDepth (1 - K 0 t' 2))).re :=
        congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hon
      rw [h0]
      refine ⟨hre.1, hre.2.trans (le_of_eq ?_)⟩
      push_cast
      ring
  · exact Or.inl h0

end Braid.ShortCircuitArc
