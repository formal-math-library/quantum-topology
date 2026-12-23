import Canon.Lemmas.Blob.MarkingModule

/-! # Integral shifts of windows, and intervals inside gaps

Composites and merges depend only on the image of the interval in the circle: shifting both ends
by an integer changes nothing. An interval whose image lies in the image of an open interval of
length at most one has a shift inside it.
-/

namespace BlobComplex

open CategoryTheory Set

universe u w v

/-- Shifting by an integer does not move the point on the circle. -/
theorem coe_add_intCast (r : ℝ) (n : ℤ) : ((r + n : ℝ) : UnitAddCircle) = (r : UnitAddCircle) := by
  have hn : ((n : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨n, by simp⟩
  rw [AddCircle.coe_add, hn, add_zero]

/-- An interval whose image lies in the image of a short open interval has a shift inside it. -/
theorem exists_shift_subset {u v p q : ℝ} (huv : u ≤ v) (hq : q ≤ p + 1)
    (h : ((↑) : ℝ → UnitAddCircle) '' Icc u v ⊆ ((↑) : ℝ → UnitAddCircle) '' Ioo p q) :
    ∃ n : ℤ, Icc (u + n) (v + n) ⊆ Ioo p q := by
  obtain ⟨y, hy, hyu⟩ := h (mem_image_of_mem _ (left_mem_Icc.2 huv))
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 hyu)
  have hyn : y = u + ((-n : ℤ) : ℝ) := by
    push_cast
    rw [zsmul_one] at hn
    linarith
  refine ⟨-n, Icc_subset_Ioo (hyn ▸ hy.1) (not_le.1 fun hqv ↦ ?_)⟩
  obtain ⟨z, hz, hzq⟩ := h ⟨q - ((-n : ℤ) : ℝ),
    ⟨by linarith [hyn ▸ hy.2], by linarith⟩, rfl⟩
  have hq' : ((q - ((-n : ℤ) : ℝ) : ℝ) : UnitAddCircle) = q := by
    rw [← coe_add_intCast (q - ((-n : ℤ) : ℝ)) (-n), sub_add_cancel]
  exact isOutside_right (hz.1.trans hz.2) hq z hz (hzq.trans hq')

variable {k : Type u} [CommRing k] {C : Type w} [Category.{v} C]

namespace Marking

variable (X : Marking C)

/-- The composite over a shifted interval. -/
theorem composite_add_int {u v : ℝ} (hv : v ≤ u + 1) (n : ℤ) :
    X.composite (u + n) (v + n) = X.composite u v := by
  have hs : (X.lifts (u + n) (v + n)).sort (· ≤ ·) =
      ((X.lifts u v).sort (· ≤ ·)).map (· + (n : ℝ)) := by
    refine List.Perm.eq_of_pairwise' ((X.lifts (u + n) (v + n)).pairwise_sort _) ?_ ?_
    · exact List.pairwise_map.2 (((X.lifts u v).pairwise_sort _).imp fun h ↦ by simpa using h)
    · refine List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup _ _)
        ((Finset.sort_nodup _ _).map (add_left_injective _)) ?_
      ext w
      simp only [List.mem_toFinset, Finset.mem_sort, List.mem_map, X.mem_lifts hv,
        X.mem_lifts (show v + (n : ℝ) ≤ u + n + 1 by linarith), mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨w - n, ⟨⟨by linarith, by linarith⟩,
          by rwa [← coe_add_intCast (w - n) n, sub_add_cancel]⟩, sub_add_cancel _ _⟩
      · rintro ⟨z, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
        exact ⟨⟨by linarith, by linarith⟩, by rwa [coe_add_intCast]⟩
  rw [composite, composite, hs, List.map_map, coe_add_intCast]
  congr 1
  exact List.map_congr_left fun w _ ↦ congrArg X.arr (coe_add_intCast w n)

/-- Merging a shifted window is merging the window. -/
theorem merge_add_int (a b : ℝ) (n : ℤ) : X.merge (a + n) (b + n) = X.merge a b := by
  have hw : ∀ {a b : ℝ}, X.IsWindow a b → ∀ n : ℤ, X.IsWindow (a + n) (b + n) := fun h n ↦
    ⟨by linarith [h.lt], by linarith [h.lt_add_one], by rw [coe_add_intCast]; exact h.left_notMem,
      by rw [coe_add_intCast]; exact h.right_notMem⟩
  by_cases h : X.IsWindow a b
  swap
  · rw [merge, merge, dif_neg h, dif_neg fun h' ↦ h (by simpa using hw h' (-n))]
  have h' := hw h n
  have hout : ∀ x, IsOutside (a + n) (b + n) x ↔ IsOutside a b x := fun x ↦
    ⟨fun ho y hy ↦ by
      have := ho (y + n) ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rwa [coe_add_intCast] at this,
    fun ho y hy ↦ by
      have := ho (y - n) ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rwa [← coe_add_intCast (y - n) n, sub_add_cancel] at this⟩
  have hmid : (((a + n + (b + n)) / 2 : ℝ) : UnitAddCircle) = (((a + b) / 2 : ℝ) : UnitAddCircle) := by
    rw [show (a + n + (b + n)) / 2 = (a + b) / 2 + (n : ℝ) by ring, coe_add_intCast]
  refine ext' _ ?_ fun x ↦ ?_
  · ext x
    rw [X.mem_merge_pts h', X.mem_merge_pts h, hmid, hout]
  · rcases isOutside_or_exists a b x with ho | ⟨y, hy, rfl⟩
    · rw [X.merge_arr_of_isOutside ((hout x).2 ho), X.merge_arr_of_isOutside ho]
    · rw [X.merge_arr_coe h hy, ← coe_add_intCast y n,
        X.merge_arr_coe h' ⟨by linarith [hy.1], by linarith [hy.2]⟩,
        X.composite_add_int h.lt_add_one.le n, coe_add_intCast, coe_add_intCast]
      have e1 : y + (n : ℝ) < (a + n + (b + n)) / 2 ↔ y < (a + b) / 2 := by
        constructor <;> intro hlt <;> linarith
      have e2 : y + (n : ℝ) = (a + n + (b + n)) / 2 ↔ y = (a + b) / 2 := by
        constructor <;> intro he <;> linarith
      simp only [e1, e2]

end Marking

variable [Preadditive C] [Linear k C]

/-- Merging a shifted window, on fields. -/
theorem mergeMap_add_int (a b : ℝ) (n : ℤ) :
    mergeMap k C (a + n) (b + n) = mergeMap k C a b :=
  MarkingModule.linearMap_ext fun X ↦ by
    rw [mergeMap_field, mergeMap_field, X.merge_add_int]

end BlobComplex
