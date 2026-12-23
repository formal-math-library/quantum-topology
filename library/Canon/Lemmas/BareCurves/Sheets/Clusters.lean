/-
Clusters of points of a measure space, found by their scores.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Clusters of points

Most points of a finite measure space may lie in few clusters of small diameter, far from each
other.  The score of a point is the measure of the points near it, less a multiple of that of the
points at a middle distance.  Points with a high score lie in few clusters, and the clusters of two
spaces that are close agree, up to their order.

## Main definitions

* `BareCurves.Sheets.score`
* `BareCurves.Sheets.cluster`: the clusters, as functions with values in `[0, 1]`.

## Main results

* `BareCurves.Sheets.exists_clusters`
* `BareCurves.Sheets.exists_perm_forall_abs_cluster_sub_le`
-/

open MeasureTheory Set

noncomputable section

namespace BareCurves.Sheets

/-- It is `1` up to `1 / 8`, `-M` on `[1 / 4, 5 / 4]`, and `0` from `3 / 2` on. -/
def penalty (M x : ℝ) : ℝ :=
  min 1 (max (-M) (1 - (1 + M) * (8 * x - 1))) + M * max 0 (min 1 (4 * x - 5))

theorem continuous_penalty (M : ℝ) : Continuous (penalty M) := by
  unfold penalty
  fun_prop

theorem penalty_eq_one {M x : ℝ} (hM : 0 ≤ M) (h : x ≤ 1 / 8) : penalty M x = 1 := by
  rw [penalty, min_eq_left (le_max_of_le_right (by nlinarith)),
    max_eq_left (b := min 1 _) (min_le_of_right_le (by linarith)), mul_zero, add_zero]

theorem penalty_eq_zero {M x : ℝ} (hM : 0 ≤ M) (h : 3 / 2 ≤ x) : penalty M x = 0 := by
  rw [penalty, max_eq_left (by nlinarith), min_eq_right (by linarith),
    min_eq_left (by linarith), max_eq_right zero_le_one, mul_one, neg_add_cancel]

theorem penalty_eq_neg {M x : ℝ} (hM : 0 ≤ M) (h : 1 / 4 ≤ x) (h' : x ≤ 5 / 4) :
    penalty M x = -M := by
  rw [penalty, max_eq_left (by nlinarith), min_eq_right (by linarith),
    max_eq_left (min_le_of_right_le (by linarith)), mul_zero, add_zero]

theorem penalty_nonpos {M x : ℝ} (hM : 0 ≤ M) (h : 1 / 4 ≤ x) : penalty M x ≤ 0 := by
  rw [penalty, max_eq_left (by nlinarith), min_eq_right (by linarith)]
  nlinarith [max_le zero_le_one (min_le_left (1 : ℝ) (4 * x - 5))]

theorem penalty_le_one {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : penalty M x ≤ 1 := by
  rcases le_or_gt (1 / 4) x with h | h
  · exact (penalty_nonpos hM h).trans zero_le_one
  · rw [penalty, max_eq_left (b := min 1 _) (min_le_of_right_le (by linarith)), mul_zero, add_zero]
    exact min_le_left _ _

theorem neg_le_penalty {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : -M ≤ penalty M x :=
  le_add_of_le_of_nonneg (le_min (by linarith) (le_max_left _ _))
    (mul_nonneg hM (le_max_left _ _))

variable {Y : Type*} [MeasurableSpace Y]

/-- The measure of the points near `y`, less `M` times that of the points at a middle distance. -/
def score (ν : Measure Y) (d : Y → Y → ℝ) (M : ℝ) (y : Y) : ℝ := ∫ y', penalty M (d y y') ∂ν

section

variable {ν : Measure Y} [IsFiniteMeasure ν] {d : Y → Y → ℝ} {M : ℝ} {y z : Y}

theorem integrable_penalty (hM : 0 ≤ M) (hm : Measurable (d y)) :
    Integrable (fun y' => penalty M (d y y')) ν :=
  .of_bound ((continuous_penalty M).measurable.comp hm).aestronglyMeasurable (max 1 M)
    (.of_forall fun _ => abs_le.2 ⟨(neg_le_neg (le_max_right _ _)).trans (neg_le_penalty hM _),
      (penalty_le_one hM _).trans (le_max_left _ _)⟩)

/-- The score of a point is at most the measure of a ball about it. -/
theorem score_le (hM : 0 ≤ M) (hm : Measurable (d y)) :
    score ν d M y ≤ ν.real {y' | d y y' < 1 / 4} := by
  set B := {y' | d y y' < 1 / 4}
  have hB : MeasurableSet B := measurableSet_lt hm measurable_const
  rw [← integral_indicator_one hB]
  refine integral_mono (integrable_penalty hM hm) ((integrable_const 1).indicator hB) fun y' => ?_
  by_cases h : y' ∈ B
  · simpa [h] using penalty_le_one hM _
  · simpa [h] using penalty_nonpos hM (not_lt.1 h)

/-- Points with a high score are near each other or far from each other. -/
theorem lt_or_lt_of_score (hs : ∀ y z, d y z = d z y) (ht : ∀ x y z, d x z ≤ d x y + d y z)
    (hm : ∀ y, Measurable (d y)) {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (hn : ν.real univ < n * θ)
    (hM : n ≤ M) (hy : θ ≤ score ν d M y) (hz : θ ≤ score ν d M z) : d y z < 1 / 2 ∨ 1 < d y z := by
  by_contra! h
  have hM0 : 0 ≤ M := n.cast_nonneg.trans hM
  set B := {y' | d z y' < 1 / 4}
  have hB : MeasurableSet B := measurableSet_lt (hm z) measurable_const
  have h1 : score ν d M y ≤ ν.real univ - (1 + M) * ν.real B := by
    have h2 : ∫ y', (1 - (1 + M) * B.indicator 1 y') ∂ν = ν.real univ - (1 + M) * ν.real B := by
      rw [integral_sub (integrable_const 1) (((integrable_const 1).indicator hB).const_mul _),
        integral_const_mul, integral_indicator_one hB, integral_const, smul_eq_mul, mul_one]
    rw [← h2]
    refine integral_mono (integrable_penalty hM0 (hm y)) ((integrable_const 1).sub
      (((integrable_const 1).indicator hB).const_mul _)) fun y' => ?_
    by_cases h3 : y' ∈ B
    · have h4 := ht y y' z
      have h5 := ht y z y'
      rw [hs y' z] at h4
      have h6 : d z y' < 1 / 4 := h3
      simp only [h3, indicator_of_mem, Pi.one_apply]
      rw [penalty_eq_neg hM0 (by linarith) (by linarith)]
      linarith
    · simpa [h3] using penalty_le_one hM0 _
  have h2 := hz.trans (score_le hM0 (hm z))
  nlinarith [mul_le_mul_of_nonneg_left h2 hM0, mul_le_mul_of_nonneg_right hM hθ.le]

/-- **The points with a high score** lie in few clusters. -/
theorem exists_clusters (h0 : ∀ y, d y y = 0) (hs : ∀ y z, d y z = d z y)
    (ht : ∀ x y z, d x z ≤ d x y + d y z) (hm : ∀ y, Measurable (d y)) {θ : ℝ} (hθ : 0 < θ) {n : ℕ}
    (hn : ν.real univ < n * θ) (hM : n ≤ M) :
    ∃ c : Y → Fin n, ∀ y z, θ ≤ score ν d M y → θ ≤ score ν d M z →
      (c y = c z ↔ d y z < 1 / 2) ∧ (c y ≠ c z → 1 < d y z) := by
  have hM0 : 0 ≤ M := n.cast_nonneg.trans hM
  let s : Setoid {y // θ ≤ score ν d M y} :=
    { r := fun y z => d y z < 1 / 2
      iseqv := ⟨fun y => by rw [h0]; norm_num, fun {y z} h => by rwa [hs], fun {x y z} h h' =>
        (lt_or_lt_of_score hs ht hm hθ hn hM x.2 z.2).resolve_right (by linarith [ht x y z])⟩ }
  have key (T : Finset (Quotient s)) : T.card < n := by
    have h1 : ∑ q ∈ T, ν.real {y | d q.out y < 1 / 4} ≤ ν.real univ := by
      rw [← measureReal_biUnion_finset]
      · exact measureReal_mono (subset_univ _)
      · refine fun q _ q' _ hq => disjoint_left.2 fun x hx hx' => hq (Quotient.out_equiv_out.1 ?_)
        have h1 := ht q.out x q'.out
        rw [hs x] at h1
        exact h1.trans_lt ((add_lt_add hx hx').trans_eq (by norm_num))
      · exact fun q _ => measurableSet_lt (hm _) measurable_const
    have h2 := T.card_nsmul_le_sum _ θ fun q _ => q.out.2.trans (score_le hM0 (hm _))
    rw [nsmul_eq_mul] at h2
    exact_mod_cast lt_of_mul_lt_mul_right ((h2.trans h1).trans_lt hn) hθ.le
  have : NeZero n := ⟨fun h => (key ∅).ne' (by simp [h])⟩
  have : Finite (Quotient s) := by
    by_contra h
    rw [not_finite_iff_infinite] at h
    obtain ⟨T, hT⟩ := Infinite.exists_subset_card_eq (Quotient s) n
    exact (key T).ne hT
  have := Fintype.ofFinite (Quotient s)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Quotient s) (β := Fin n)
    (by rw [Fintype.card_fin]; exact (key .univ).le)
  refine ⟨fun y => if h : θ ≤ score ν d M y then f ⟦⟨y, h⟩⟧ else 0, fun y z hy hz => ?_⟩
  have h1 : f ⟦⟨y, hy⟩⟧ = f ⟦⟨z, hz⟩⟧ ↔ d y z < 1 / 2 := f.apply_eq_iff_eq _ _ |>.trans Quotient.eq
  simp only [hy, hz, dite_true]
  exact ⟨h1, fun h => (lt_or_lt_of_score hs ht hm hθ hn hM hy hz).resolve_left (mt h1.2 h)⟩

end

/-- The clusters: functions with values in `[0, 1]`. -/
def cluster {n : ℕ} (s : Y → ℝ) (θ : ℝ) (c : Y → Fin n) (k : Fin n) (y : Y) : ℝ :=
  if c y = k then max 0 (min 1 (s y / θ - 1)) else 0

omit [MeasurableSpace Y] in
/-- **The clusters of two spaces that are close** agree up to their order. -/
theorem exists_perm_forall_abs_cluster_sub_le {Y' : Type*} {n : ℕ} {s : Y → ℝ} {s' : Y' → ℝ}
    {d : Y → Y → ℝ} {d' : Y' → Y' → ℝ} {c : Y → Fin n} {c' : Y' → Fin n} {θ ε : ℝ} (hθ : 0 < θ)
    (h : ∀ y z, θ ≤ s y → θ ≤ s z → (c y = c z ↔ d y z < 1 / 2) ∧ (c y ≠ c z → 1 < d y z))
    (h' : ∀ y z, θ ≤ s' y → θ ≤ s' z → (c' y = c' z ↔ d' y z < 1 / 2) ∧ (c' y ≠ c' z → 1 < d' y z))
    {Z : Set Y} {ψ : Y → Y'} (h1 : ∀ y ∈ Z, |s' (ψ y) - s y| ≤ ε)
    (h2 : ∀ y ∈ Z, ∀ z ∈ Z, |d' (ψ y) (ψ z) - d y z| ≤ 1 / 4) :
    ∃ π : Equiv.Perm (Fin n), ∀ k, ∀ y ∈ Z,
      |cluster s' θ c' (π k) (ψ y) - cluster s θ c k y| ≤ ε / θ := by
  set H := {y | y ∈ Z ∧ θ ≤ s y ∧ θ ≤ s' (ψ y)}
  have h3 {y z} (hy : y ∈ H) (hz : z ∈ H) : c y = c z ↔ c' (ψ y) = c' (ψ z) := by
    have h4 := abs_le.1 (h2 y hy.1 z hz.1)
    obtain ⟨h5, h6⟩ := h y z hy.2.1 hz.2.1
    obtain ⟨h7, h8⟩ := h' (ψ y) (ψ z) hy.2.2 hz.2.2
    constructor <;> intro h9
    · by_contra h10
      linarith [h5.1 h9, h8 h10]
    · by_contra h10
      linarith [h7.1 h9, h6 h10]
  obtain ⟨f, hf⟩ : ∃ f : Fin n → Fin n, ∀ y ∈ H, f (c y) = c' (ψ y) :=
    ⟨_, fun y hy => Function.FactorsThrough.extend_apply (f := fun y : H => c y)
      (g := fun y : H => c' (ψ y)) (fun y z h4 => (h3 y.2 z.2).1 h4) id ⟨y, hy⟩⟩
  obtain ⟨g, hg⟩ := MapsTo.exists_equiv_extend_of_card_eq (t := .univ) (s := c '' H) (f := f)
    (by simp) (fun _ _ => by simp) <| by
      rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ h4
      rwa [hf y hy, hf z hz, ← h3 hy hz] at h4
  refine ⟨g.trans (Equiv.subtypeUnivEquiv (by simp)), fun k y hy => ?_⟩
  have h5 : 0 ≤ ε / θ := div_nonneg ((abs_nonneg _).trans (h1 y hy)) hθ.le
  have h4 : |max 0 (min 1 (s' (ψ y) / θ - 1)) - max 0 (min 1 (s y / θ - 1))| ≤ ε / θ := by
    refine (abs_max_sub_max_le_max 0 _ 0 _).trans (max_le (by simpa) ((abs_min_sub_min_le_max 1 _ 1
      _).trans (max_le (by simpa) ?_)))
    rw [sub_sub_sub_cancel_right, ← sub_div, abs_div, abs_of_pos hθ]
    exact div_le_div_of_nonneg_right (h1 y hy) hθ.le
  by_cases hH : y ∈ H
  · have h6 : c' (ψ y) = g k ↔ c y = k := by
      rw [← hf y hH, ← hg _ (mem_image_of_mem c hH), Subtype.coe_inj, g.apply_eq_iff_eq]
    by_cases h7 : c y = k
    · simpa [cluster, h6, h7] using h4
    · simpa [cluster, h6, h7] using h5
  · have h6 {x : ℝ} (hx : x < θ) : max 0 (min 1 (x / θ - 1)) = 0 :=
      max_eq_left (min_le_of_right_le (by linarith [(div_lt_one hθ).2 hx]))
    rcases lt_or_ge (s y) θ with h7 | h7
    · rw [h6 h7] at h4
      simp only [cluster, h6 h7, ite_self]
      split_ifs
      exacts [h4, by simpa using h5]
    · have h8 := lt_of_not_ge fun h8 => hH ⟨hy, h7, h8⟩
      rw [h6 h8] at h4
      simp only [cluster, h6 h8, ite_self]
      split_ifs
      exacts [h4, by simpa using h5]

end BareCurves.Sheets
