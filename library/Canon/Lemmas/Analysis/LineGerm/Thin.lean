/-
Thin neighbourhoods of a line in the plane: small positive functions with small derivative.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.Analysis.SmoothWave
import Canon.Lemmas.Analysis.Staircase
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Thin neighbourhoods of the line `t = 0` in the plane

The plane is `ℝ × ℝ` with coordinates `(s, t)`.  A neighbourhood of the line `t = 0` need not
contain any strip `|t| < δ`, but it contains a region `|t| < m s` for a positive continuous
function `m`, and below every positive continuous function there is a positive smooth function
whose derivative is below it as well.  Such functions are the widths of the collars in which
germs of maps along the line are cut off.

## Main results

* `LineGerm.exists_continuous_pos_of_isOpen`: an open set containing the line contains a region
  `|t| < m s` with `m` continuous and positive.
* `LineGerm.exists_contDiff_pos_le`: below a positive continuous function `m` there is a smooth
  positive function `ε` with `|ε'| ≤ m`.
* `LineGerm.exists_contDiff_thin`: the two statements combined.
-/

open scoped ContDiff Topology
open Set

namespace LineGerm

/-- An open subset of the plane that contains the line `t = 0` contains the region `|t| < m s`
for some positive continuous function `m`. -/
theorem exists_continuous_pos_of_isOpen {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hline : ∀ s : ℝ, (s, (0 : ℝ)) ∈ O) :
    ∃ m : ℝ → ℝ, Continuous m ∧ (∀ s, 0 < m s) ∧ ∀ s t, |t| < m s → (s, t) ∈ O := by
  set C : Set (ℝ × ℝ) := Oᶜ ∪ {p | 1 ≤ |p.2|} with hC
  have hCc : IsClosed C :=
    hO.isClosed_compl.union (isClosed_le continuous_const continuous_snd.abs)
  have hCne : C.Nonempty := ⟨(0, 1), Or.inr (by simp)⟩
  refine ⟨fun s => Metric.infDist (s, (0 : ℝ)) C,
    (Metric.continuous_infDist_pt C).comp (by fun_prop), fun s => ?_, fun s t ht => ?_⟩
  · refine (hCc.notMem_iff_infDist_pos hCne).1 ?_
    rintro (h | h)
    · exact h (hline s)
    · simp at h
      exact h.not_gt zero_lt_one
  · by_contra hmem
    have hmemC : (s, t) ∈ C := Or.inl hmem
    have h1 := Metric.infDist_le_dist_of_mem (x := (s, (0 : ℝ))) hmemC
    have h2 : dist (s, (0 : ℝ)) (s, t) = |t| := by
      rw [Prod.dist_eq]
      simp [Real.dist_eq]
    rw [h2] at h1
    exact ht.not_ge h1

/-- Below every positive continuous function `m` on the line there is a positive smooth function
whose derivative is bounded by `m` as well. -/
theorem exists_contDiff_pos_le {m : ℝ → ℝ} (hm : Continuous m) (hpos : ∀ s, 0 < m s) :
    ∃ ε : ℝ → ℝ, ContDiff ℝ ∞ ε ∧ (∀ s, 0 < ε s) ∧ (∀ s, ε s ≤ m s) ∧
      ∀ s, |deriv ε s| ≤ m s := by
  -- the minimum of `m` over the window `[2q - 2, 2q + 4]`
  have hmin : ∀ q : ℤ, ∃ x ∈ Icc (2 * (q : ℝ) - 2) (2 * q + 4),
      ∀ y ∈ Icc (2 * (q : ℝ) - 2) (2 * q + 4), m x ≤ m y := fun q =>
    isCompact_Icc.exists_isMinOn ⟨2 * (q : ℝ), by constructor <;> linarith⟩ hm.continuousOn
  choose x hx hxmin using hmin
  set a : ℤ → ℝ := fun q => m (x q) / 4 with ha
  have hapos : ∀ q, 0 < a q := fun q => by
    simp only [ha]
    linarith [hpos (x q)]
  have hale : ∀ (q : ℤ) (τ : ℝ), 2 * (q : ℝ) - 2 ≤ τ → τ ≤ 2 * q + 4 → a q ≤ m τ / 4 := by
    intro q τ h1 h2
    simp only [ha]
    exact div_le_div_of_nonneg_right (hxmin q τ ⟨h1, h2⟩) (by norm_num)
  -- the value of the staircase on `(2q, 2q + 2]`
  have key : ∀ (q : ℤ) (τ : ℝ), 2 * (q : ℝ) < τ → τ ≤ 2 * q + 2 →
      0 < Real.stair a τ ∧ Real.stair a τ ≤ m τ / 4 ∧ |deriv (Real.stair a) τ| ≤ m τ / 2 := by
    intro q τ h1 h2
    have hq1 : a q ≤ m τ / 4 := hale q τ (by linarith) (h2.trans (add_le_add le_rfl (by norm_num)))
    have hq2 : a (q + 1) ≤ m τ / 4 :=
      hale (q + 1) τ (by push_cast; linarith) (by push_cast; linarith)
    set σ := Real.smoothTransition (τ - 2 * q - 1) with hσ
    have hσ0 : 0 ≤ σ := Real.smoothTransition.nonneg _
    have hσ1 : σ ≤ 1 := Real.smoothTransition.le_one _
    have hval : Real.stair a τ = (1 - σ) * a q + σ * a (q + 1) := by
      rw [Real.stair_eq a h1.le (h2.trans (add_le_add le_rfl (by norm_num)))]
      ring
    have hd := (Real.hasDerivAt_stair a h1 (show τ < 2 * (q : ℝ) + 3 from h2.trans_lt
        (add_lt_add_of_le_of_lt le_rfl (by norm_num)))).deriv
    have hd0 := Real.deriv_smoothTransition_nonneg (τ - 2 * q - 1)
    have hd2 := Real.deriv_smoothTransition_le_two (τ - 2 * q - 1)
    refine ⟨?_, ?_, ?_⟩
    · rw [hval]
      rcases hσ0.eq_or_lt with h | h
      · rw [← h]
        simpa using hapos q
      · have := mul_pos h (hapos (q + 1))
        have := mul_nonneg (sub_nonneg.2 hσ1) (hapos q).le
        linarith
    · rw [hval]
      nlinarith [mul_le_mul_of_nonneg_left hq1 (sub_nonneg.2 hσ1),
        mul_le_mul_of_nonneg_left hq2 hσ0]
    · rw [hd, abs_mul, abs_of_nonneg hd0]
      have h3 : |a (q + 1) - a q| ≤ m τ / 4 := by
        rw [abs_le]
        constructor <;> linarith [hapos q, hapos (q + 1)]
      calc |a (q + 1) - a q| * deriv Real.smoothTransition (τ - 2 * q - 1)
          ≤ m τ / 4 * 2 := mul_le_mul h3 hd2 hd0 (div_nonneg (hpos τ).le (by norm_num))
        _ = m τ / 2 := by ring
  have hq : ∀ τ : ℝ, ∃ q : ℤ, 2 * (q : ℝ) < τ ∧ τ ≤ 2 * q + 2 := by
    intro τ
    refine ⟨⌈τ / 2⌉ - 1, ?_, ?_⟩
    · have := Int.ceil_lt_add_one (τ / 2)
      push_cast
      linarith
    · have := Int.le_ceil (τ / 2)
      push_cast
      linarith
  refine ⟨Real.stair a, Real.contDiff_stair a, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · obtain ⟨q, h1, h2⟩ := hq s
    exact (key q s h1 h2).1
  · obtain ⟨q, h1, h2⟩ := hq s
    exact (key q s h1 h2).2.1.trans (div_le_self (hpos s).le (by norm_num))
  · obtain ⟨q, h1, h2⟩ := hq s
    exact (key q s h1 h2).2.2.trans (half_le_self (hpos s).le)

/-- Inside every open subset of the plane that contains the line `t = 0`, and below every
positive continuous function, there is a collar `|t| ≤ ε s` of the line whose width `ε` is a
positive smooth function with derivative bounded by the given function. -/
theorem exists_contDiff_thin {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hline : ∀ s : ℝ, (s, (0 : ℝ)) ∈ O) {m : ℝ → ℝ} (hm : Continuous m) (hpos : ∀ s, 0 < m s) :
    ∃ ε : ℝ → ℝ, ContDiff ℝ ∞ ε ∧ (∀ s, 0 < ε s) ∧ (∀ s, ε s ≤ m s) ∧
      (∀ s, |deriv ε s| ≤ m s) ∧ ∀ s t, |t| ≤ ε s → (s, t) ∈ O := by
  obtain ⟨m₀, hm₀, hm₀pos, hm₀O⟩ := exists_continuous_pos_of_isOpen hO hline
  obtain ⟨ε, hε, hεpos, hεle, hεd⟩ := exists_contDiff_pos_le
    (m := fun s => min (m s) (m₀ s / 2)) (hm.min (hm₀.div_const 2))
    fun s => lt_min (hpos s) (by linarith [hm₀pos s])
  refine ⟨ε, hε, hεpos, fun s => (hεle s).trans (min_le_left _ _),
    fun s => (hεd s).trans (min_le_left _ _), fun s t ht => hm₀O s t ?_⟩
  have := (hεle s).trans (min_le_right _ _)
  exact ht.trans_lt (this.trans_lt (half_lt_self (hm₀pos s)))

end LineGerm
