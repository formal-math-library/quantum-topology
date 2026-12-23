import Canon.Lemmas.Bordism.ExtendedSimplexGeometry

/-!
# The collar of the boundary of the simplex

The depth of a point of the extended simplex is its least coordinate, or zero if this is
negative; where the depth is below that of the barycentre, pushing out from the barycentre takes
the point to the face hyperplanes.

## Main definitions

* `HigherBord.ExtSimplex.depth`, `HigherBord.ExtSimplex.pushOut`
* `HigherBord.ExtSimplex.hyperplanes`, `HigherBord.ExtSimplex.simplexAndHyperplanes`
-/

open Set

namespace HigherBord.ExtSimplex

variable {l : ℕ}

/-- The union of the face hyperplanes. -/
def hyperplanes (l : ℕ) : Set (ExtSimplex l) :=
  {s | ∃ j, s.1 j = 0}

/-- The union of the simplex and the face hyperplanes. -/
def simplexAndHyperplanes (l : ℕ) : Set (ExtSimplex l) :=
  {s | ∀ j, 0 ≤ s.1 j} ∪ hyperplanes l

/-- The least coordinate of a point, or zero if it is negative. -/
noncomputable def depth (s : ExtSimplex l) : ℝ :=
  max 0 (Finset.univ.inf' Finset.univ_nonempty fun j ↦ s.1 j)

/-- The depth is continuous. -/
theorem continuous_depth : Continuous (depth (l := l)) :=
  continuous_const.max <| Continuous.finset_inf'_apply _ fun j _ ↦
    (continuous_apply j).comp continuous_subtype_val

/-- The depth is not negative. -/
theorem depth_nonneg (s : ExtSimplex l) : 0 ≤ depth s :=
  le_max_left _ _

/-- The depth is at most one. -/
theorem depth_le_one (s : ExtSimplex l) : depth s ≤ 1 := by
  refine max_le zero_le_one ?_
  by_contra h
  simp only [not_le, Finset.lt_inf'_iff] at h
  have h1 : ∑ _j : Fin (l + 1), (1 : ℝ) < ∑ j, s.1 j :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ h j (Finset.mem_univ _)
  rw [s.2] at h1
  simp at h1
  exact absurd h1 (Nat.cast_nonneg l).not_gt

/-- On the hyperplanes the depth is zero. -/
theorem depth_eq_zero {s : ExtSimplex l} (hs : s ∈ hyperplanes l) : depth s = 0 := by
  obtain ⟨j, hj⟩ := hs
  exact max_eq_left (hj ▸ Finset.inf'_le (fun j ↦ s.1 j) (Finset.mem_univ j))

/-- A point of the simplex off the hyperplanes has positive depth. -/
theorem depth_pos {s : ExtSimplex l} (hs : s ∈ simplexAndHyperplanes l)
    (hH : s ∉ hyperplanes l) : 0 < depth s := by
  refine lt_max_of_lt_right ?_
  rw [Finset.lt_inf'_iff]
  intro j _
  exact ((hs.resolve_right hH) j).lt_of_ne fun h ↦ hH ⟨j, h.symm⟩

/-- The union of the simplex and the hyperplanes is closed. -/
theorem isClosed_simplexAndHyperplanes : IsClosed (simplexAndHyperplanes l) := by
  refine IsClosed.union ?_ ?_
  · rw [ofPred_forall]
    exact isClosed_iInter fun j ↦
      isClosed_le continuous_const ((continuous_apply j).comp continuous_subtype_val)
  · rw [hyperplanes, ofPred_exists]
    exact isClosed_iUnion_of_finite fun j ↦
      isClosed_eq ((continuous_apply j).comp continuous_subtype_val) continuous_const

/-- The point pushed out from the barycentre by its depth; the point itself from the depth of
the barycentre on. -/
noncomputable def pushOut (s : ExtSimplex l) : ExtSimplex l :=
  if h : (l + 1) * depth s < 1 then
    ⟨fun j ↦ (s.1 j - depth s) / (1 - (l + 1) * depth s), by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, s.2, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, div_eq_one_iff_eq (sub_pos.2 h).ne', Nat.cast_add,
        Nat.cast_one]⟩
  else s

/-- Pushing out is continuous below the depth of the barycentre. -/
theorem continuousOn_pushOut :
    ContinuousOn (pushOut (l := l)) {s | (l + 1) * depth s < 1} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : Continuous fun s : {s : ExtSimplex l | (l + 1) * depth s < 1} ↦ fun j ↦
      (s.1.1 j - depth s.1) / (1 - (l + 1) * depth s.1) :=
    continuous_pi fun j ↦ ((((continuous_apply j).comp continuous_subtype_val).comp
      continuous_subtype_val).sub (continuous_depth.comp continuous_subtype_val)).div
      (continuous_const.sub (continuous_const.mul (continuous_depth.comp continuous_subtype_val)))
      fun s ↦ (sub_pos.2 s.2).ne'
  refine continuous_induced_rng.2 (this.congr fun s ↦ ?_)
  have hs : ((l : ℝ) + 1) * depth s.1 < 1 := s.2
  simp only [Function.comp_apply, Set.domRestrict_apply, pushOut, dif_pos hs]

/-- A point of depth zero stays. -/
theorem pushOut_eq_self {s : ExtSimplex l} (hs : depth s = 0) : pushOut s = s := by
  refine ExtSimplex.ext ?_
  simp [pushOut, hs]

/-- Below the depth of the barycentre a point of the simplex or the hyperplanes is pushed to
the hyperplanes. -/
theorem pushOut_mem {s : ExtSimplex l} (hs : s ∈ simplexAndHyperplanes l)
    (h : (l + 1) * depth s < 1) : pushOut s ∈ hyperplanes l := by
  by_cases hH : s ∈ hyperplanes l
  · rwa [pushOut_eq_self (depth_eq_zero hH)]
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun j ↦ s.1 j
  have h0 : 0 ≤ Finset.univ.inf' Finset.univ_nonempty fun j ↦ s.1 j :=
    Finset.le_inf' _ _ fun j _ ↦ (hs.resolve_right hH) j
  refine ⟨j, ?_⟩
  simp only [pushOut, dif_pos h]
  rw [show depth s = s.1 j from (max_eq_right h0).trans hj, sub_self, zero_div]

/-- Pushing out keeps the simplex and the coordinates' lower bound `-1`. -/
theorem pushOut_ge_neg_one {s : ExtSimplex l} (hs : s ∈ simplexAndHyperplanes l)
    (h : (l + 1) * depth s < 1) (h1 : ∀ j, -1 ≤ s.1 j) (j : Fin (l + 1)) :
    -1 ≤ (pushOut s).1 j := by
  by_cases hH : s ∈ hyperplanes l
  · rw [pushOut_eq_self (depth_eq_zero hH)]
    exact h1 j
  simp only [pushOut, dif_pos h]
  have h2 : depth s ≤ s.1 j := max_le ((hs.resolve_right hH) j)
    (Finset.inf'_le (fun j ↦ s.1 j) (Finset.mem_univ j))
  exact (by norm_num : (-1 : ℝ) ≤ 0).trans (div_nonneg (sub_nonneg.2 h2) (sub_pos.2 h).le)

end HigherBord.ExtSimplex
