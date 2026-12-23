import Canon.Bridge.Proofs.HigherBord.Embedded.Slab
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Pulling bands of times around two distinct midpoints

Around two distinct midpoints of the intervals of an element there are disjoint bands of times,
inside the intervals, which a bump function pulls to the midpoints, constantly on smaller bands and
not at all outside.

## Main results

* `Canon.Bordism.exists_bandPull`.
-/

open CategoryTheory Simplicial Set Metric Filter
open scoped ContDiff Topology

noncomputable section

namespace Canon.Bordism

variable {d : ℕ}
  {v : BordismFamilyOfDim (d + 1) 1 1 (stepIndex ⦋1⦌) (⦋0⦌ : SimplexCategory).len}

variable (v) in
/-- The times within the distance `r` of one of the two midpoints. -/
def midBand (r : ℝ) : Set ℝ := closedBall (midOf v 0) r ∪ closedBall (midOf v 1) r

/-- The bands are compact. -/
theorem isCompact_midBand (r : ℝ) : IsCompact (midBand v r) :=
  (isCompact_closedBall _ _).union (isCompact_closedBall _ _)

/-- A band lies in the interior of each wider one. -/
theorem midBand_subset_interior {r r' : ℝ} (h : r < r') :
    midBand v r ⊆ interior (midBand v r') :=
  union_subset
    ((closedBall_subset_ball h).trans (isOpen_ball.subset_interior_iff.2
      (ball_subset_closedBall.trans subset_union_left)))
    ((closedBall_subset_ball h).trans (isOpen_ball.subset_interior_iff.2
      (ball_subset_closedBall.trans subset_union_right)))

/-- A time of a narrow band lies inside an interval. -/
theorem exists_mem_Ioo_of_mem_midBand {r t : ℝ}
    (hr : ∀ i : Fin 2, r < ((v.intervals 0).hi i (stdSimplex.vertex 0) -
      (v.intervals 0).lo i (stdSimplex.vertex 0)) / 2) (ht : t ∈ midBand v r) :
    ∃ j : Fin 2, t ∈ Ioo ((v.intervals 0).lo j (stdSimplex.vertex 0))
      ((v.intervals 0).hi j (stdSimplex.vertex 0)) := by
  rcases ht with ht | ht <;> rw [mem_closedBall, Real.dist_eq, abs_le] at ht
  · refine ⟨0, ?_, ?_⟩ <;> have h := hr 0 <;> simp only [midOf] at ht <;> linarith
  · refine ⟨1, ?_, ?_⟩ <;> have h := hr 1 <;> simp only [midOf] at ht <;> linarith

/-- Bands around two distinct midpoints can be pulled to them. -/
theorem exists_bandPull (hc : midOf v 0 < midOf v 1) :
    ∃ (r : ℝ) (G : ℝ → ℝ), 0 < r ∧ 4 * r < midOf v 1 - midOf v 0 ∧
      (∀ i : Fin 2, 4 * r < ((v.intervals 0).hi i (stdSimplex.vertex 0) -
        (v.intervals 0).lo i (stdSimplex.vertex 0)) / 2) ∧
      ContDiff ℝ ∞ G ∧ (∀ t, t ∉ midBand v (2 * r) → G t = 0) ∧
      (∀ (i : Fin 2) (t : ℝ), t ∈ closedBall (midOf v i) r → G t = midOf v i - t) ∧
      ∀ t ∈ midBand v (2 * r), ∃ i : Fin 2,
        t ∈ closedBall (midOf v i) (2 * r) ∧ t + G t ∈ closedBall (midOf v i) (2 * r) := by
  have h0 := (v.intervals 0).lo_lt_hi (0 : Fin 2) (stdSimplex.vertex 0)
  have h1 := (v.intervals 0).lo_lt_hi (1 : Fin 2) (stdSimplex.vertex 0)
  set c₀ := midOf v 0
  set c₁ := midOf v 1
  set L₀ := (v.intervals 0).hi 0 (stdSimplex.vertex 0) -
    (v.intervals 0).lo 0 (stdSimplex.vertex 0)
  set L₁ := (v.intervals 0).hi 1 (stdSimplex.vertex 0) -
    (v.intervals 0).lo 1 (stdSimplex.vertex 0)
  set m := min (min L₀ L₁) (c₁ - c₀)
  have hL₀ : m ≤ L₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hL₁ : m ≤ L₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hLc : m ≤ c₁ - c₀ := min_le_right _ _
  have hm : 0 < m := lt_min (lt_min (sub_pos.2 h0) (sub_pos.2 h1)) (by linarith)
  set r := m / 10 with hr
  have hr0 : 0 < r := by linarith
  let χ₀ : ContDiffBump c₀ := ⟨r, 2 * r, hr0, by linarith⟩
  let χ₁ : ContDiffBump c₁ := ⟨r, 2 * r, hr0, by linarith⟩
  let G : ℝ → ℝ := fun t ↦ χ₀ t * (c₀ - t) + χ₁ t * (c₁ - t)
  have hzero : ∀ t, t ∉ closedBall c₀ (2 * r) → χ₀ t = 0 := fun t ht ↦
    χ₀.zero_of_le_dist (le_of_lt (lt_of_not_ge ht))
  have hzero' : ∀ t, t ∉ closedBall c₁ (2 * r) → χ₁ t = 0 := fun t ht ↦
    χ₁.zero_of_le_dist (le_of_lt (lt_of_not_ge ht))
  have hfar : ∀ t, t ∈ closedBall c₀ (2 * r) → t ∉ closedBall c₁ (2 * r) := fun t ht ht' ↦ by
    rw [mem_closedBall, Real.dist_eq, abs_le] at ht ht'
    linarith
  have hpart : ∀ {c t a : ℝ}, t ∈ closedBall c (2 * r) → 0 ≤ a → a ≤ 1 →
      t + a * (c - t) ∈ closedBall c (2 * r) := fun {c t a} ht h0 h1 ↦ by
    have := (convex_closedBall c (2 * r)) ht (mem_closedBall_self (by linarith))
      (sub_nonneg.2 h1) h0 (sub_add_cancel 1 a)
    simp only [smul_eq_mul] at this
    convert this using 1
    ring
  refine ⟨r, G, hr0, by linarith, Fin.forall_fin_two.2 ⟨?_, ?_⟩,
    (χ₀.contDiff.mul (contDiff_const.sub contDiff_id)).add
      (χ₁.contDiff.mul (contDiff_const.sub contDiff_id)), fun t ht ↦ ?_,
    Fin.forall_fin_two.2 ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩
  · show 4 * r < L₀ / 2
    linarith
  · show 4 * r < L₁ / 2
    linarith
  · simp [G, hzero t fun h ↦ ht (.inl h), hzero' t fun h ↦ ht (.inr h)]
  · have ht' : t ∈ closedBall c₀ (2 * r) := closedBall_subset_closedBall (by linarith) ht
    simp [G, χ₀.one_of_mem_closedBall ht, hzero' t (hfar t ht'), c₀]
  · have ht' : t ∈ closedBall c₁ (2 * r) := closedBall_subset_closedBall (by linarith) ht
    simp [G, χ₁.one_of_mem_closedBall ht, hzero t fun h ↦ hfar t h ht', c₁]
  · rcases ht with ht | ht
    · exact ⟨0, ht, by simpa [G, hzero' t (hfar t ht)] using hpart ht χ₀.nonneg χ₀.le_one⟩
    · refine ⟨1, ht, ?_⟩
      simpa [G, hzero t fun h ↦ hfar t h ht] using hpart ht χ₁.nonneg χ₁.le_one

end Canon.Bordism
