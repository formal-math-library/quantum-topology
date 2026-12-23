import Canon.Lemmas.Braid.Geometric
import Canon.Tangle.BraidSet

/-!
# The geometric braid of a word as a tangle

Squeezed across the picture into a box of unit width, the geometric braid of a word on `n`
strands is the image of a tangle with `n` descending intervals and no circle, hence a braid in
the sense of `TangleB.IsBraidSet`, with the permutation inverse to the one of the word.
-/

open Set
open scoped ContDiff

namespace Braid

variable {n : ℕ}

/-- The affine map of space onto `ℝ × ℝ × ℝ` that squeezes the interval `[-1/2, n - 1/2]` of the
first coordinate onto `[0, 1]` and keeps the other two coordinates. -/
noncomputable def squeeze (n : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ × ℝ :=
  ((p 0 + 1 / 2) / n, p 1, p 2)

/-- The squeezed strand `k` of the word `w`, as a curve in space that descends at unit speed. -/
noncomputable def squeezedStrand (w : List (Fin (n - 1) × Bool)) (k : Fin n) (t : ℝ) :
    ℝ × ℝ × ℝ :=
  (((strand w k (w.length * t)).re + 1 / 2) / n, (strand w k (w.length * t)).im, 1 - t)

/-- A squeezed strand is smooth. -/
theorem contDiff_squeezedStrand (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    ContDiff ℝ ∞ (squeezedStrand w k) := by
  have hs : ContDiff ℝ ∞ fun t : ℝ => strand w k (w.length * t) :=
    (contDiff_strand w k).comp (contDiff_const.mul contDiff_id)
  exact (((Complex.reCLM.contDiff.comp hs).add contDiff_const).div_const _).prodMk
    ((Complex.imCLM.contDiff.comp hs).prodMk (contDiff_const.sub contDiff_id))

/-- A squeezed strand descends with vertical velocity `-1`. -/
theorem deriv_squeezedStrand_height (w : List (Fin (n - 1) × Bool)) (k : Fin n) (t : ℝ) :
    (deriv (squeezedStrand w k) t).2.2 = -1 := by
  have h := (((contDiff_squeezedStrand w k).differentiable (by simp)) t).hasDerivAt
  have h2 : HasDerivAt (fun s => (squeezedStrand w k s).2.2)
      (deriv (squeezedStrand w k) t).2.2 t := h.snd.snd
  have h3 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  exact h2.unique h3

/-- Every point of a squeezed strand has first coordinate strictly between `0` and `1` and
second coordinate strictly between `-1` and `1`. -/
theorem squeezedStrand_mem (w : List (Fin (n - 1) × Bool)) (k : Fin n) (t : ℝ) :
    (squeezedStrand w k t).1 ∈ Ioo (0 : ℝ) 1 ∧ (squeezedStrand w k t).2.1 ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := strand_re_mem w k (w.length * t)
  have h2 := abs_le.1 (strand_abs_im_le w k (w.length * t))
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos k)
  refine ⟨⟨div_pos (by linarith) hn, (div_lt_one hn).2 ?_⟩, ⟨?_, ?_⟩⟩
  · linarith
  · show -1 < (strand w k (w.length * t)).im
    linarith [h2.1]
  · show (strand w k (w.length * t)).im < 1
    linarith [h2.2]

/-- At the top a squeezed strand is over its starting point. -/
theorem squeezedStrand_zero (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    squeezedStrand w k 0 = (((k.val : ℝ) + 1 / 2) / n, 0, 1) := by
  simp [squeezedStrand, strand_zero]

/-- At the bottom a squeezed strand is over the image of its starting point under the inverse of
the permutation of the word. -/
theorem squeezedStrand_one (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    squeezedStrand w k 1 =
      (((((((BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w)))⁻¹ : Equiv.Perm (Fin n))
        k).val : ℕ) : ℝ) + 1 / 2) / n, 0, 0) := by
  simp [squeezedStrand, mul_one, strand_length, strandPerm_eq_toPerm_inv]

/-- The squeezed strands of a word form a tangle with `n` intervals in the box of width and
height `1`. -/
noncomputable def squeezedTangle (w : List (Fin (n - 1) × Bool)) : TangleB n 0 where
  width := 1
  height := 1
  width_pos := one_pos
  height_pos := one_pos
  arc := squeezedStrand w
  circle := fun j => j.elim0
  arc_contDiff := contDiff_squeezedStrand w
  circle_contDiff := fun j => j.elim0
  circle_periodic := fun j => j.elim0
  arc_deriv_ne_zero := fun k t _ h => by
    have h1 := deriv_squeezedStrand_height w k t
    rw [h] at h1
    norm_num at h1
  circle_deriv_ne_zero := fun j => j.elim0
  arc_injective := fun k k' t _ t' _ h => by
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos k).ne'
    obtain ⟨h1, h2, h3⟩ : ((strand w k (w.length * t)).re + 1 / 2) / n =
          ((strand w k' (w.length * t')).re + 1 / 2) / n ∧
        (strand w k (w.length * t)).im = (strand w k' (w.length * t')).im ∧ 1 - t = 1 - t' := by
      simpa [squeezedStrand] using h
    have ht : t = t' := by linarith
    subst ht
    refine ⟨strand_injective w (w.length * t) (Complex.ext ?_ h2), rfl⟩
    exact add_right_cancel ((div_left_inj' hn).1 h1)
  circle_injective := fun j => j.elim0
  arc_ne_circle := fun _ j => j.elim0
  arc_mem_openBox := fun k t ht => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := squeezedStrand_mem w k t
    exact ⟨h1, h2, h3, h4, sub_pos.2 ht.2, sub_lt_self _ ht.1⟩
  circle_mem_openBox := fun j => j.elim0
  arc_zero_mem := fun k => by
    obtain ⟨⟨h1, h2⟩, -⟩ := squeezedStrand_mem w k 0
    refine ⟨h1, h2, ?_, Or.inr ?_⟩ <;> rw [squeezedStrand_zero]
  arc_one_mem := fun k => by
    obtain ⟨⟨h1, h2⟩, -⟩ := squeezedStrand_mem w k 1
    refine ⟨h1, h2, ?_, Or.inl ?_⟩ <;> rw [squeezedStrand_one]

/-- The image of the squeezed tangle of a word is the squeezed geometric braid of the word. -/
theorem carrier_squeezedTangle (w : List (Fin (n - 1) × Bool)) :
    (squeezedTangle w).carrier = squeeze n '' geometricBraid w := by
  ext q
  simp only [TangleB.carrier, squeezedTangle, mem_union, mem_iUnion, mem_image, mem_range,
    IsEmpty.exists_iff, or_false]
  constructor
  · rintro ⟨k, t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨_, strand_mem_geometricBraid w k ht0 ht1, by simp [squeeze, squeezedStrand]⟩
  · rintro ⟨p, ⟨k, s, hs0, hs1, rfl⟩, rfl⟩
    exact ⟨k, s, ⟨hs0, hs1⟩, by simp [squeeze, squeezedStrand]⟩

/-- The geometric braid of a word, squeezed into the box `[0, 1] × [-1, 1] × [0, 1]`, is a braid
over the points `(k + 1/2) / n` whose permutation is inverse to the permutation of the word. -/
theorem isBraidSet_squeeze_geometricBraid (w : List (Fin (n - 1) × Bool)) :
    TangleB.IsBraidSet 0 1 0 1 (fun k : Fin n => ((k.val : ℝ) + 1 / 2) / n)
      (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w)))⁻¹
      (squeeze n '' geometricBraid w) := by
  refine ⟨sub_zero 1, squeezedTangle w, (sub_zero 1).symm, (sub_zero 1).symm, ?_, fun k => ?_,
    fun k t _ => ?_⟩
  · rw [carrier_squeezedTangle]
    simp only [Prod.mk_zero_zero, add_zero, image_id']
  · simp only [Prod.mk_zero_zero, add_zero, squeezedTangle, squeezedStrand_zero,
      squeezedStrand_one]
  · show (deriv (squeezedStrand w k) t).2.2 ≠ 0
    rw [deriv_squeezedStrand_height]
    norm_num

end Braid
