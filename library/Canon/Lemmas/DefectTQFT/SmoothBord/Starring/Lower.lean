/-
Vectors lowered by a multiple of a nonnegative one.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Vectors lowered by a multiple of a nonnegative one

Let `a` be a vector with nonnegative entries.  A vector `v` with nonnegative entries stays so when
the multiple `share a v` of `a` is subtracted, and no larger one.  The map that subtracts this
multiple, or `θ` if this is less, is Lipschitz, and it moves along with `v` as long as only positive
entries of its values change.

## Main definitions

* `DefectTQFT.Linear.share`: the largest multiple of `a` below `v`.
* `DefectTQFT.Linear.subShare`: the vector `v` lowered by a multiple of `a`.

## Main results

* `DefectTQFT.Linear.exists_lipschitzWith_subShare`: the lowered vector is Lipschitz.
* `DefectTQFT.Linear.eventually_subShare_add`: changes of positive entries.
-/

open Set Filter Topology

noncomputable section

namespace DefectTQFT.Linear

variable {ι : Type*}

/-- The largest multiple of `a` which is at most `v` at the positive entries of `a`. -/
def share (a v : ι → ℝ) : ℝ := ⨅ i : {i // 0 < a i}, v i / a i

/-- The vector `v` lowered by the largest multiple of `a` below it, but at most by `θ • a`. -/
def subShare (a : ι → ℝ) (θ : ℝ) (v : ι → ℝ) : ι → ℝ := v - min (share a v) θ • a

variable [Fintype ι] {a v w c : ι → ℝ} {i : ι} {t θ : ℝ}

/-- The largest multiple of `a` below `v` is below `v`. -/
theorem share_mul_le (hi : 0 < a i) : share a v * a i ≤ v i :=
  (le_div_iff₀ hi).1 (ciInf_le (f := fun i : {i // 0 < a i} => v i / a i) (finite_range _).bddBelow
    ⟨i, hi⟩)

/-- At some positive entry the largest multiple of `a` below `v` is equal to `v`. -/
theorem exists_eq_share_mul (ha : ∃ i, 0 < a i) : ∃ i, 0 < a i ∧ v i = share a v * a i := by
  have : Nonempty {i // 0 < a i} := nonempty_subtype.2 ha
  obtain ⟨⟨i, hi⟩, h⟩ := exists_eq_ciInf_of_finite (f := fun i : {i // 0 < a i} => v i / a i)
  exact ⟨i, hi, (div_eq_iff hi.ne').1 h⟩

/-- These two properties determine the multiple. -/
theorem share_eq (h : ∀ i, 0 < a i → t * a i ≤ v i) (h' : ∃ i, 0 < a i ∧ v i = t * a i) :
    share a v = t := by
  obtain ⟨i, hi, h'⟩ := h'
  obtain ⟨j, hj, hj'⟩ := exists_eq_share_mul (v := v) ⟨i, hi⟩
  exact le_antisymm (le_of_mul_le_mul_right (h' ▸ share_mul_le hi) hi)
    (le_of_mul_le_mul_right (hj' ▸ h j hj) hj)

/-- The lowered vector has no negative entries if `v` has none. -/
theorem subShare_nonneg (ha : 0 ≤ a) (hv : ∀ i, a i = 0 → 0 ≤ v i) (i : ι) :
    0 ≤ subShare a θ v i := by
  rcases (ha i).eq_or_lt with h | h
  · simpa [subShare, ← h] using hv i h.symm
  · simpa [subShare] using
      (mul_le_mul_of_nonneg_right (min_le_left _ θ) h.le).trans (share_mul_le h)

/-- The largest multiple of `a` below a vector is a Lipschitz function. -/
theorem exists_forall_share_sub_le (ha : 0 ≤ a) (ha' : ∃ i, 0 < a i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v w : ι → ℝ, share a v - share a w ≤ C * ‖v - w‖ := by
  have h0 : ∀ i, 0 ≤ (a i)⁻¹ := fun i => inv_nonneg.2 (ha i)
  refine ⟨∑ i, (a i)⁻¹, Finset.sum_nonneg fun i _ => h0 i, fun v w => ?_⟩
  obtain ⟨i, hi, h⟩ := exists_eq_share_mul (v := w) ha'
  have h1 : (share a v - share a w) * a i ≤ ‖v - w‖ := by
    have := (le_abs_self _).trans (norm_le_pi_norm (v - w) i)
    rw [Pi.sub_apply] at this
    linarith [share_mul_le (v := v) hi]
  calc share a v - share a w ≤ (a i)⁻¹ * ‖v - w‖ := by
        rwa [← div_eq_inv_mul, le_div_iff₀ hi]
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i => (a i)⁻¹) (fun i _ => h0 i) (Finset.mem_univ i))
          (norm_nonneg _)

/-- The lowered vector is a Lipschitz function of the vector. -/
theorem exists_lipschitzWith_subShare (ha : 0 ≤ a) (ha' : ∃ i, 0 < a i) :
    ∃ C, ∀ θ, LipschitzWith C (subShare a θ) := by
  obtain ⟨C, hC, h⟩ := exists_forall_share_sub_le ha ha'
  refine ⟨.mk (1 + C * ‖a‖) (by positivity), fun θ => LipschitzWith.of_dist_le_mul fun v w => ?_⟩
  have h1 : |min (share a v) θ - min (share a w) θ| ≤ C * ‖v - w‖ :=
    (abs_min_sub_min_le_max _ _ _ _).trans (max_le (abs_sub_le_iff.2 ⟨h v w, by
      simpa [norm_sub_rev] using h w v⟩) (by simpa using by positivity))
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mk]
  calc ‖subShare a θ v - subShare a θ w‖
      = ‖(v - w) - (min (share a v) θ - min (share a w) θ) • a‖ := by
        congr 1; simp only [subShare]; module
    _ ≤ ‖v - w‖ + C * ‖v - w‖ * ‖a‖ := (norm_sub_le _ _).trans
        (add_le_add_right (by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) _)
    _ = _ := by ring

/-- As long as only positive entries of the lowered vector change it moves along. -/
theorem eventually_subShare_add (ha : 0 ≤ a) (ha' : ∃ i, 0 < a i)
    (hc : ∀ i, c i ≠ 0 → 0 < subShare a θ v i) :
    ∀ᶠ q : (ι → ℝ) × ℝ in 𝓝 (v, 0), subShare a θ (q.1 + q.2 • c) = subShare a θ q.1 + q.2 • c := by
  obtain ⟨C, hC⟩ := exists_lipschitzWith_subShare ha ha'
  have hcont := (hC θ).continuous
  have hpos : ∀ᶠ w in 𝓝 v, ∀ i, c i ≠ 0 → 0 < subShare a θ w i := eventually_all.2 fun i => by
    by_cases hi : c i = 0
    · exact Eventually.of_forall fun _ h => absurd hi h
    · exact (((continuous_apply i).comp hcont).tendsto v).eventually_const_lt (hc i hi)
        |>.mono fun _ h _ => h
  -- the multiple of `a` does not grow
  have key : ∀ w w' : ι → ℝ, (∀ i, c i ≠ 0 → 0 < subShare a θ w i) → (∀ i, c i = 0 → w' i = w i) →
      min (share a w') θ ≤ min (share a w) θ := by
    intro w w' hw hww
    obtain ⟨i, hi, h⟩ := exists_eq_share_mul (v := w) ha'
    by_cases hci : c i = 0
    · have := share_mul_le (v := w') hi
      rw [hww i hci, h] at this
      exact min_le_min_right _ (le_of_mul_le_mul_right this hi)
    · have h1 := hw i hci
      have h2 : θ < share a w := by
        by_contra h2
        rw [subShare, min_eq_left (not_lt.1 h2)] at h1
        simp [h] at h1
      rw [min_eq_right h2.le]
      exact min_le_right _ _
  have h2 : Tendsto (fun q : (ι → ℝ) × ℝ => q.1 + q.2 • c) (𝓝 (v, 0)) (𝓝 v) := by
    have : Continuous fun q : (ι → ℝ) × ℝ => q.1 + q.2 • c := by fun_prop
    simpa using this.tendsto (v, 0)
  filter_upwards [continuous_fst.continuousAt.eventually hpos, h2.eventually hpos] with q h1 h2
  have : min (share a (q.1 + q.2 • c)) θ = min (share a q.1) θ :=
    le_antisymm (key _ _ h1 fun i hi => by simp [hi]) (key _ _ h2 fun i hi => by simp [hi])
  simp only [subShare, this]
  module

end DefectTQFT.Linear
