import Canon.Lemmas.Bordism.ExtendedSimplexGeometry

/-!
# Extending maps from the standard simplex and the hyperplanes of its faces

The extended simplex retracts onto the union of the standard simplex and the hyperplanes spanned
by its faces: outside this union the negative coordinates are raised and the positive ones are
lowered by equal totals until the first coordinate vanishes.  So continuous data on this union
extend, with values among those of the data.

## Main results

* `CobordismLow.exists_extSimplex_extension`: the extension.
-/

open HigherBord HigherBord.ExtSimplex

namespace CobordismLow

variable {l : ℕ}

/-- The closed orthant of points non-positive exactly at the coordinates in `S`, up to zeros. -/
def signOrthant (S : Finset (Fin (l + 2))) : Set (ExtSimplex (l + 1)) :=
  {x | ∀ k, (k ∈ S → x.1 k ≤ 0) ∧ (k ∉ S → 0 ≤ x.1 k)}

/-- The signed coordinates measured towards zero on the orthant of `S`, scaled by the sizes of the
two sign classes. -/
def scaledSize (S : Finset (Fin (l + 2))) (x : ExtSimplex (l + 1)) (k : Fin (l + 2)) : ℝ :=
  if k ∈ S then (S.card : ℝ) * -x.1 k else (Sᶜ.card : ℝ) * x.1 k

/-- The total moved across the sign classes: none when no coordinate is negative. -/
noncomputable def transfer (S : Finset (Fin (l + 2))) (x : ExtSimplex (l + 1)) : ℝ :=
  if S.Nonempty ∧ Sᶜ.Nonempty then Finset.univ.inf' Finset.univ_nonempty (scaledSize S x) else 0

/-- The movement towards the first hyperplane met, on the orthant of `S`. -/
noncomputable def orthantMove (S : Finset (Fin (l + 2))) (x : ExtSimplex (l + 1)) :
    ExtSimplex (l + 1) :=
  ⟨fun k => x.1 k + if k ∈ S then transfer S x / S.card else -(transfer S x / Sᶜ.card), by
    rw [Finset.sum_add_distrib, x.2, add_eq_left, Finset.sum_ite, Finset.sum_const,
      Finset.sum_const]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, nsmul_eq_mul]
    rw [show Finset.univ.filter (fun k => k ∉ S) = Sᶜ by ext k; simp]
    by_cases h : S.Nonempty ∧ Sᶜ.Nonempty
    · have h₁ : (S.card : ℝ) ≠ 0 := by simpa using h.1.card_pos.ne'
      have h₂ : (Sᶜ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h.2.card_pos.ne'
      field_simp
      ring
    · simp [transfer, h]⟩

/-- The movement on one orthant is continuous. -/
theorem continuous_orthantMove (S : Finset (Fin (l + 2))) : Continuous (orthantMove S) := by
  have hx : ∀ k, Continuous fun x : ExtSimplex (l + 1) => x.1 k := fun k =>
    (continuous_apply k).comp continuous_subtype_val
  have ht : Continuous (transfer (l := l) S) := by
    unfold transfer
    by_cases h : S.Nonempty ∧ Sᶜ.Nonempty
    · simp only [if_pos h]
      refine Continuous.finset_inf'_apply _ fun k _ => ?_
      by_cases hk : k ∈ S
      · simpa only [scaledSize, if_pos hk] using continuous_const.fun_mul (hx k).fun_neg
      · simpa only [scaledSize, if_neg hk] using continuous_const.fun_mul (hx k)
    · simp only [if_neg h]
      exact continuous_const
  refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
  by_cases hk : k ∈ S
  · simpa only [if_pos hk] using (hx k).fun_add (ht.div_const _)
  · simpa only [if_neg hk] using (hx k).fun_add (ht.div_const _).fun_neg

/-- Where a coordinate vanishes, nothing moves. -/
theorem orthantMove_eq_self {S : Finset (Fin (l + 2))} {x : ExtSimplex (l + 1)}
    (hx : x ∈ signOrthant S) {j : Fin (l + 2)} (hj : x.1 j = 0) : orthantMove S x = x := by
  have h0 : transfer S x = 0 := by
    unfold transfer
    split_ifs with h
    · refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ j)).trans ?_)
        ((Finset.le_inf'_iff _ _).2 fun k _ => ?_)
      · simp [scaledSize, hj]
      · by_cases hk : k ∈ S
        · simpa [scaledSize, hk] using mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg S.card)
            ((hx k).1 hk)
        · simpa [scaledSize, hk] using mul_nonneg (Nat.cast_nonneg Sᶜ.card) ((hx k).2 hk)
    · rfl
  refine ExtSimplex.ext (funext fun k => ?_)
  simp [orthantMove, h0]

/-- The coordinates that are negative. -/
noncomputable def negSet (x : ExtSimplex (l + 1)) : Finset (Fin (l + 2)) :=
  Finset.univ.filter fun k => x.1 k < 0

/-- A point lies in the orthant of its negative coordinates. -/
theorem mem_signOrthant_negSet (x : ExtSimplex (l + 1)) : x ∈ signOrthant (negSet x) := fun k =>
  ⟨fun h => le_of_lt (Finset.mem_filter.1 h).2, fun h => not_lt.1 fun hk =>
    h (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩)⟩

/-- The retraction onto the standard simplex and the hyperplanes of its faces. -/
noncomputable def simplexRetract (x : ExtSimplex (l + 1)) : ExtSimplex (l + 1) :=
  orthantMove (negSet x) x

/-- On each orthant the retraction is the movement of that orthant. -/
theorem simplexRetract_eq {S : Finset (Fin (l + 2))} {x : ExtSimplex (l + 1)}
    (hx : x ∈ signOrthant S) : simplexRetract x = orthantMove S x := by
  by_cases h : ∃ j, x.1 j = 0
  · obtain ⟨j, hj⟩ := h
    exact (orthantMove_eq_self (mem_signOrthant_negSet x) hj).trans
      (orthantMove_eq_self hx hj).symm
  · simp only [not_exists] at h
    have : negSet x = S := by
      ext k
      constructor
      · intro hk
        by_contra hkS
        exact absurd ((hx k).2 hkS) (not_le.2 (Finset.mem_filter.1 hk).2)
      · intro hk
        exact Finset.mem_filter.2 ⟨Finset.mem_univ k, lt_of_le_of_ne ((hx k).1 hk) (h k)⟩
    rw [simplexRetract, this]

/-- The retraction is continuous. -/
theorem continuous_simplexRetract : Continuous (simplexRetract (l := l)) := by
  refine LocallyFinite.continuous (f := signOrthant (l := l)) (locallyFinite_of_finite _)
    (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨negSet x, mem_signOrthant_negSet x⟩)
    (fun S => ?_) fun S => (continuous_orthantMove S).continuousOn.congr fun x hx =>
      simplexRetract_eq hx
  have hx : ∀ k, Continuous fun x : ExtSimplex (l + 1) => x.1 k := fun k =>
    (continuous_apply k).comp continuous_subtype_val
  simp only [signOrthant, Set.ofPred_forall, Set.ofPred_and]
  refine isClosed_iInter fun k => ?_
  by_cases hk : k ∈ S
  · simpa [hk] using isClosed_le (hx k) continuous_const
  · simpa [hk] using isClosed_le continuous_const (hx k)

/-- The image of the retraction is in the standard simplex or on one of the hyperplanes. -/
theorem simplexRetract_mem (x : ExtSimplex (l + 1)) :
    (∀ k, 0 ≤ (simplexRetract x).1 k) ∨ ∃ k, (simplexRetract x).1 k = 0 := by
  by_cases hS : (negSet x).Nonempty
  · have hSc : (negSet x)ᶜ.Nonempty := by
      by_contra hc
      rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hc
      have : ∑ k, x.1 k ≤ 0 := Finset.sum_nonpos fun k _ =>
        (mem_signOrthant_negSet x k).1 (hc ▸ Finset.mem_univ k)
      linarith [x.2]
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (scaledSize (negSet x) x)
    refine Or.inr ⟨k, ?_⟩
    have h1 : ((negSet x).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hS.card_pos.ne'
    have h2 : ((negSet x)ᶜ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hSc.card_pos.ne'
    change x.1 k + _ = 0
    simp only [transfer, if_pos (show (negSet x).Nonempty ∧ (negSet x)ᶜ.Nonempty from ⟨hS, hSc⟩),
      hk, scaledSize]
    split_ifs with hkS
    · field_simp
      ring
    · field_simp
      ring
  · refine Or.inl fun k => ?_
    have h : transfer (negSet x) x = 0 := if_neg fun h => hS h.1
    have hk : k ∉ negSet x := fun hk => hS ⟨k, hk⟩
    simpa [simplexRetract, orthantMove, h] using (mem_signOrthant_negSet x k).2 hk

/-- The retraction fixes the standard simplex. -/
theorem simplexRetract_of_nonneg {x : ExtSimplex (l + 1)} (hx : ∀ k, 0 ≤ x.1 k) :
    simplexRetract x = x := by
  have hS : ¬ (negSet x).Nonempty := fun ⟨k, hk⟩ =>
    absurd (hx k) (not_le.2 (Finset.mem_filter.1 hk).2)
  refine ExtSimplex.ext (funext fun k => ?_)
  simp [simplexRetract, orthantMove, transfer, hS]

/-- The retraction fixes the hyperplanes. -/
theorem simplexRetract_of_eq_zero {x : ExtSimplex (l + 1)} {j : Fin (l + 2)} (hj : x.1 j = 0) :
    simplexRetract x = x :=
  orthantMove_eq_self (mem_signOrthant_negSet x) hj

open Classical in
/-- **Continuous data on the standard simplex and on the hyperplanes of its faces extend to the
extended simplex**, with values among those of the data. -/
theorem exists_extSimplex_extension {X : Type*} [TopologicalSpace X]
    (g : C(stdSimplex ℝ (Fin (l + 2)), X)) (σ : Fin (l + 2) → C(ExtSimplex l, X))
    (hσ : ∀ (j k : Fin (l + 2)) (y : ExtSimplex (l + 1)),
      y.1 j = 0 → y.1 k = 0 → σ j (faceProj j y) = σ k (faceProj k y))
    (hg : ∀ (j : Fin (l + 2)) (y : stdSimplex ℝ (Fin (l + 2))),
      y.1 j = 0 → g y = σ j (faceProj j (ofStdSimplex y))) :
    ∃ τ : C(ExtSimplex (l + 1), X), (∀ y, τ (ofStdSimplex y) = g y) ∧
      (∀ j z, τ (map j.succAbove z) = σ j z) ∧
      ∀ x, (∃ y, τ x = g y) ∨ ∃ j z, τ x = σ j z := by
  let h : ExtSimplex (l + 1) → X := fun y =>
    if hy : ∀ k, 0 ≤ y.1 k then g ⟨y.1, hy, y.2⟩
    else if hk : ∃ k, y.1 k = 0 then σ hk.choose (faceProj hk.choose y)
    else g ⟨Pi.single 0 1, single_mem_stdSimplex ℝ (0 : Fin (l + 2))⟩
  have hpos : ∀ (y : ExtSimplex (l + 1)) (hy : ∀ k, 0 ≤ y.1 k), h y = g ⟨y.1, hy, y.2⟩ :=
    fun y hy => dif_pos hy
  have hzero : ∀ (y : ExtSimplex (l + 1)) (j : Fin (l + 2)), y.1 j = 0 →
      h y = σ j (faceProj j y) := by
    intro y j hj
    by_cases hy : ∀ k, 0 ≤ y.1 k
    · exact (hpos y hy).trans (hg j ⟨y.1, hy, y.2⟩ hj)
    · have hk : ∃ k, y.1 k = 0 := ⟨j, hj⟩
      refine ((dif_neg hy).trans (dif_pos hk)).trans (hσ _ _ y hk.choose_spec hj)
  let R : ExtSimplex (l + 1) → ExtSimplex (l + 1) := simplexRetract
  have hR : Continuous R := continuous_simplexRetract
  have hRk : ∀ k, Continuous fun x => (R x).1 k := fun k =>
    (continuous_apply k).comp (continuous_subtype_val.comp hR)
  let C : Option (Fin (l + 2)) → Set (ExtSimplex (l + 1)) := fun o =>
    o.elim {x | ∀ k, 0 ≤ (R x).1 k} fun j => {x | (R x).1 j = 0}
  have hc : Continuous fun x => h (R x) := by
    refine LocallyFinite.continuous (f := C) (locallyFinite_of_finite _)
      (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_) (fun o => ?_) fun o => ?_
    · rcases simplexRetract_mem x with hx | ⟨k, hk⟩
      · exact ⟨none, hx⟩
      · exact ⟨some k, hk⟩
    · cases o with
      | none =>
        simp only [C, Option.elim_none, Set.ofPred_forall]
        exact isClosed_iInter fun k => isClosed_le continuous_const (hRk k)
      | some j => exact isClosed_eq (hRk j) continuous_const
    · cases o with
      | none =>
        rw [continuousOn_iff_continuous_domRestrict]
        refine (g.continuous.comp (Continuous.subtype_mk
          ((continuous_subtype_val.comp hR).comp continuous_subtype_val)
          fun x => ⟨x.2, (R x.1).2⟩)).congr fun x => (hpos (R x.1) x.2).symm
      | some j =>
        exact ((σ j).continuous.comp ((continuous_faceProj j).comp hR)).continuousOn.congr
          fun x hx => hzero (R x) j hx
  refine ⟨⟨fun x => h (R x), hc⟩, fun y => ?_, fun j z => ?_, fun x => ?_⟩
  · change h (simplexRetract (ofStdSimplex y)) = g y
    rw [simplexRetract_of_nonneg y.2.1]
    exact hpos _ y.2.1
  · have h0 := map_succAbove_val_self j z
    change h (simplexRetract (map j.succAbove z)) = σ j z
    rw [simplexRetract_of_eq_zero h0, hzero _ j h0, faceProj_map]
  · rcases simplexRetract_mem x with hx | ⟨k, hk⟩
    · exact Or.inl ⟨_, hpos _ hx⟩
    · exact Or.inr ⟨_, _, hzero _ k hk⟩

end CobordismLow
