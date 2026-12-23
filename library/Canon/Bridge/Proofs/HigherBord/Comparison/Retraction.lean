import Canon.Lemmas.Bordism.ExtendedSimplex

/-!
# Faces and retractions of extended simplices

An extended simplex retracts onto the union of its face hyperplanes other than a given one, and
onto the union of all its face hyperplanes and the standard simplex. A point lies on the image of
the map induced by an injective map of vertices exactly when its coordinates vanish off the range.

## Main results

* `HigherBord.ExtSimplex.exists_map_eq`, `HigherBord.ExtSimplex.map_apply`
* `HigherBord.ExtSimplex.exists_retraction_horn`
* `HigherBord.ExtSimplex.exists_retraction_boundary`
-/

open Finset Filter
open scoped Topology

namespace HigherBord.ExtSimplex

variable {l m n : ℕ}

/-- The coordinates of the image under an injective map of vertices, at the image of a vertex. -/
theorem map_apply {f : Fin (m + 1) → Fin (l + 1)} (hf : Function.Injective f) (t : ExtSimplex m)
    (i : Fin (m + 1)) : (map f t).1 (f i) = t.1 i := by
  rw [map_val, pushforward_apply, sum_eq_single_of_mem i (by simp)
    fun j hj hne ↦ absurd (hf (mem_filter.1 hj).2) hne]

/-- The coordinates of an image outside the range of the map of vertices vanish. -/
theorem map_eq_zero_of_notMem_range {f : Fin (m + 1) → Fin (l + 1)} (t : ExtSimplex m)
    {j : Fin (l + 1)} (hj : j ∉ Set.range f) : (map f t).1 j = 0 := by
  rw [map_val, pushforward_apply]
  exact sum_eq_zero fun i hi ↦ absurd ⟨i, (mem_filter.1 hi).2⟩ hj

/-- An injective map of vertices gives an injective map of extended simplices. -/
theorem map_injective {f : Fin (m + 1) → Fin (l + 1)} (hf : Function.Injective f) :
    Function.Injective (map f) := fun t t' h ↦
  ext (funext fun i ↦ by rw [← map_apply hf t i, ← map_apply hf t' i, h])

/-- A point whose coordinates vanish off the range of an injective map of vertices is an image,
of the point with the same coordinates. -/
theorem exists_map_eq {f : Fin (m + 1) → Fin (l + 1)} (hf : Function.Injective f)
    (s : ExtSimplex l) (hs : ∀ j ∉ Set.range f, s.1 j = 0) :
    ∃ t : ExtSimplex m, map f t = s ∧ t.1 = s.1 ∘ f := by
  classical
  have hsum : ∑ i, s.1 (f i) = 1 := by
    rw [← sum_image (f := s.1) hf.injOn, sum_subset (subset_univ _) fun j _ hj ↦ hs j
      fun ⟨i, hi⟩ ↦ hj (mem_image.2 ⟨i, mem_univ _, hi⟩), s.2]
  refine ⟨⟨s.1 ∘ f, hsum⟩, ext (funext fun j ↦ ?_), rfl⟩
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hj
    exact map_apply hf ⟨s.1 ∘ f, hsum⟩ i
  · rw [map_eq_zero_of_notMem_range _ hj, hs j hj]

/-- An extended simplex retracts onto the union of its face hyperplanes other than the one
opposite to a given vertex. -/
theorem exists_retraction_horn (i : Fin (n + 2)) :
    ∃ r : C(ExtSimplex (n + 1), ExtSimplex (n + 1)), (∀ s, ∃ j, j ≠ i ∧ (r s).1 j = 0) ∧
      ∀ s, (∃ j, j ≠ i ∧ s.1 j = 0) → r s = s := by
  classical
  have hne : (univ.erase i).Nonempty :=
    ⟨i.succAbove 0, mem_erase.2 ⟨Fin.succAbove_ne _ _, mem_univ _⟩⟩
  -- move the coordinates other than the `i`-th towards zero by their least absolute value
  let μ : ExtSimplex (n + 1) → ℝ := fun s ↦ (univ.erase i).inf' hne fun j ↦ |s.1 j|
  let c : ExtSimplex (n + 1) → Fin (n + 2) → ℝ := fun s j ↦
    s.1 j - max (-μ s) (min (s.1 j) (μ s))
  let v : ExtSimplex (n + 1) → Fin (n + 2) → ℝ := fun s j ↦
    if j = i then 1 - ∑ k ∈ univ.erase i, c s k else c s j
  have hsum : ∀ s, ∑ j, v s j = 1 := fun s ↦ by
    rw [← add_sum_erase _ _ (mem_univ i), sum_congr rfl fun j hj ↦
      (show v s j = c s j from if_neg (mem_erase.1 hj).1)]
    simp [v]
  have hco : ∀ j, Continuous fun s : ExtSimplex (n + 1) ↦ s.1 j := fun j ↦
    (continuous_apply j).comp continuous_subtype_val
  have hμ : Continuous μ := Continuous.finset_inf'_apply hne fun j _ ↦ (hco j).abs
  have hc : ∀ j, Continuous fun s ↦ c s j := fun j ↦
    (hco j).sub (hμ.neg.max ((hco j).min hμ))
  refine ⟨⟨fun s ↦ ⟨v s, hsum s⟩, Continuous.subtype_mk (continuous_pi fun j ↦ ?_) _⟩,
    fun s ↦ ?_, fun s ⟨j, hji, hj⟩ ↦ ext (funext fun k ↦ ?_)⟩
  · simp only [v]
    split_ifs
    · exact continuous_const.sub (continuous_finsetSum _ fun k _ ↦ hc k)
    · exact hc j
  · obtain ⟨j, hj, hμj⟩ := exists_mem_eq_inf' hne fun j ↦ |s.1 j|
    refine ⟨j, (mem_erase.1 hj).1, ?_⟩
    show v s j = 0
    simp only [v, (mem_erase.1 hj).1, if_false, c, show μ s = |s.1 j| from hμj]
    rcases abs_cases (s.1 j) with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h, min_self, max_eq_right (by linarith), sub_self]
    · rw [h, neg_neg, min_eq_left (by linarith), max_self, sub_self]
  · have hμ0 : μ s = 0 := le_antisymm
      ((inf'_le _ (mem_erase.2 ⟨hji, mem_univ j⟩)).trans_eq (by rw [hj, abs_zero]))
      (le_inf' _ _ fun _ _ ↦ abs_nonneg _)
    have hck : ∀ k, c s k = s.1 k := fun k ↦ by
      simp only [c, hμ0, neg_zero]
      rcases le_total 0 (s.1 k) with h | h <;> simp [h]
    show v s k = s.1 k
    simp only [v, hck]
    split_ifs with hk
    · subst hk
      linarith [s.2, add_sum_erase univ s.1 (mem_univ k)]
    · rfl

/-- An extended simplex retracts onto the union of its face hyperplanes and the standard
simplex. -/
theorem exists_retraction_boundary (n : ℕ) :
    ∃ r : C(ExtSimplex n, ExtSimplex n), (∀ s, (∀ j, 0 ≤ (r s).1 j) ∨ ∃ j, (r s).1 j = 0) ∧
      ∀ s, ((∀ j, 0 ≤ s.1 j) ∨ ∃ j, s.1 j = 0) → r s = s := by
  classical
  let P : ExtSimplex n → ℕ := fun s ↦ #{j | 0 < s.1 j}
  let Q : ExtSimplex n → ℕ := fun s ↦ #{j | ¬ 0 < s.1 j}
  -- the number of coordinates of the sign of a given one, and the amount moved between the signs
  let w : ExtSimplex n → Fin (n + 1) → ℝ := fun s j ↦ if 0 < s.1 j then P s else Q s
  let T : ExtSimplex n → ℝ := fun s ↦ univ.inf' univ_nonempty fun j ↦ |s.1 j| * w s j
  let v : ExtSimplex n → Fin (n + 1) → ℝ := fun s j ↦
    if Q s = 0 then s.1 j else
      if 0 < s.1 j then s.1 j - T s / P s else s.1 j + T s / Q s
  have hPpos : ∀ s, 0 < P s := fun s ↦ card_pos.2 <| by
    by_contra h
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
    linarith [s.2, sum_nonpos fun j (_ : j ∈ univ) ↦ not_lt.1 (h (mem_univ j))]
  have hw0 : ∀ s j, 1 ≤ w s j := fun s j ↦ by
    simp only [w]
    split_ifs with h
    · exact_mod_cast (hPpos s)
    · exact_mod_cast card_pos.2 ⟨j, mem_filter.2 ⟨mem_univ _, h⟩⟩
  have hT0 : ∀ s, 0 ≤ T s := fun s ↦ le_inf' _ _ fun j _ ↦
    mul_nonneg (abs_nonneg _) (zero_le_one.trans (hw0 s j))
  have hTle : ∀ s j, T s ≤ |s.1 j| * (n + 1) := fun s j ↦ by
    refine (inf'_le _ (mem_univ j)).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    have : ∀ S : Finset (Fin (n + 1)), (S.card : ℝ) ≤ n + 1 := fun S ↦ by
      exact_mod_cast (card_le_univ S).trans_eq (Fintype.card_fin _)
    simp only [w]
    split_ifs <;> exact this _
  have hsum : ∀ s, ∑ j, v s j = 1 := fun s ↦ by
    simp only [v]
    by_cases hQ : Q s = 0
    · simp only [hQ, if_true]
      exact s.2
    · simp only [hQ, if_false]
      rw [← sum_filter_add_sum_filter_not univ fun j ↦ 0 < s.1 j,
        sum_congr rfl fun j hj ↦ if_pos (mem_filter.1 hj).2,
        sum_congr rfl fun j hj ↦ if_neg (mem_filter.1 hj).2, sum_sub_distrib, sum_add_distrib,
        sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      change _ - (P s : ℝ) * (T s / P s) + (_ + (Q s : ℝ) * (T s / Q s)) = 1
      have hP' : (P s : ℝ) ≠ 0 := by exact_mod_cast (hPpos s).ne'
      have hQ' : (Q s : ℝ) ≠ 0 := by exact_mod_cast hQ
      rw [mul_div_cancel₀ _ hP', mul_div_cancel₀ _ hQ']
      linarith [s.2, sum_filter_add_sum_filter_not univ (fun j ↦ 0 < s.1 j) s.1]
  -- each coordinate moves at most as far as the least absolute value allows
  have hdist : ∀ s j k, |v s j - s.1 j| ≤ |s.1 k| * (n + 1) := fun s j k ↦ by
    have h0 : 0 ≤ |s.1 k| * ((n : ℝ) + 1) := by positivity
    have hP : T s / P s ≤ |s.1 k| * (n + 1) :=
      (div_le_self (hT0 s) (by exact_mod_cast hPpos s)).trans (hTle s k)
    have hP0 : 0 ≤ T s / P s := div_nonneg (hT0 s) (Nat.cast_nonneg _)
    simp only [v]
    split_ifs with hQ hj
    · simpa using h0
    · rw [abs_sub_comm, sub_sub_cancel, abs_of_nonneg hP0]
      exact hP
    · rw [add_sub_cancel_left, abs_of_nonneg (div_nonneg (hT0 s) (Nat.cast_nonneg _))]
      exact (div_le_self (hT0 s) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hQ)).trans (hTle s k)
  have hfix : ∀ s, ((∀ j, 0 ≤ s.1 j) ∨ ∃ j, s.1 j = 0) → v s = s.1 := fun s hs ↦ funext fun j ↦ by
    by_cases hz : ∃ k, s.1 k = 0
    · obtain ⟨k, hk⟩ := hz
      have := hdist s j k
      rw [hk, abs_zero, zero_mul] at this
      exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
    · have hp := hs.resolve_right hz
      have hQ : Q s = 0 := card_eq_zero.2 <| filter_eq_empty_iff.2 fun k _ h ↦
        h ((hp k).lt_of_ne fun e ↦ hz ⟨k, e.symm⟩)
      simp only [v, hQ, if_true]
  have hco : ∀ j, Continuous fun s : ExtSimplex n ↦ s.1 j := fun j ↦
    (continuous_apply j).comp continuous_subtype_val
  refine ⟨⟨fun s ↦ ⟨v s, hsum s⟩, Continuous.subtype_mk (continuous_pi fun j ↦ ?_) _⟩,
    fun s ↦ ?_, fun s hs ↦ ext (hfix s hs)⟩
  · refine continuous_iff_continuousAt.2 fun s₀ ↦ ?_
    by_cases hz : ∃ k, s₀.1 k = 0
    · obtain ⟨k, hk⟩ := hz
      have e : v s₀ j = s₀.1 j := congrFun (hfix s₀ (Or.inr ⟨k, hk⟩)) j
      have h1 : Tendsto (fun s : ExtSimplex n ↦ v s j - s.1 j) (𝓝 s₀) (𝓝 0) := by
        refine squeeze_zero_norm (fun s ↦ hdist s j k) ?_
        have := ((hco k).abs.mul (continuous_const (y := (n : ℝ) + 1))).tendsto s₀
        simp only [Pi.mul_apply, hk, abs_zero, zero_mul] at this
        exact this
      simpa [ContinuousAt, e] using h1.add ((hco j).tendsto s₀)
    · -- near a point off the hyperplanes the signs are constant
      have hev : ∀ᶠ s in 𝓝 s₀, ∀ k, 0 < s.1 k ↔ 0 < s₀.1 k := by
        refine eventually_all.2 fun k ↦ ?_
        rcases lt_or_gt_of_ne (fun e ↦ hz ⟨k, e⟩ : s₀.1 k ≠ 0) with h | h
        · filter_upwards [(hco k).continuousAt.eventually_lt continuousAt_const h] with s hs
          exact iff_of_false hs.le.not_gt h.le.not_gt
        · filter_upwards [continuousAt_const.eventually_lt (hco k).continuousAt h] with s hs
          exact iff_of_true hs h
      have hT : ContinuousAt (fun s : ExtSimplex n ↦
          univ.inf' univ_nonempty fun k ↦ |s.1 k| * w s₀ k) s₀ :=
        (Continuous.finset_inf'_apply univ_nonempty fun k _ ↦
          (hco k).abs.mul continuous_const).continuousAt
      refine ContinuousAt.congr (f := fun s : ExtSimplex n ↦ if Q s₀ = 0 then s.1 j else
        if 0 < s₀.1 j then s.1 j - (univ.inf' univ_nonempty fun k ↦ |s.1 k| * w s₀ k) / P s₀
        else s.1 j + (univ.inf' univ_nonempty fun k ↦ |s.1 k| * w s₀ k) / Q s₀) ?_ ?_
      · split_ifs
        · exact (hco j).continuousAt
        · exact (hco j).continuousAt.sub (hT.div_const _)
        · exact (hco j).continuousAt.add (hT.div_const _)
      · filter_upwards [hev] with s hs
        have hP : P s = P s₀ := congrArg card (filter_congr fun k _ ↦ hs k)
        have hQ : Q s = Q s₀ := congrArg card (filter_congr fun k _ ↦ not_congr (hs k))
        simp only [v, T, w, hP, hQ, hs]
  · by_cases hQ : Q s = 0
    · left
      intro j
      have hj : 0 < s.1 j := not_not.1 (filter_eq_empty_iff.1 (card_eq_zero.1 hQ) (mem_univ j))
      show 0 ≤ v s j
      simp only [v, hQ, if_true]
      exact hj.le
    · right
      obtain ⟨j, -, hTj⟩ := exists_mem_eq_inf' univ_nonempty fun k ↦ |s.1 k| * w s k
      refine ⟨j, ?_⟩
      show v s j = 0
      simp only [v, hQ, if_false, show T s = |s.1 j| * w s j from hTj, w]
      split_ifs with hj
      · rw [mul_div_assoc, div_self (by exact_mod_cast (hPpos s).ne'), mul_one, abs_of_pos hj,
          sub_self]
      · rw [mul_div_assoc, div_self (by exact_mod_cast hQ), mul_one,
          abs_of_nonpos (not_lt.1 hj), add_neg_cancel]

end HigherBord.ExtSimplex
