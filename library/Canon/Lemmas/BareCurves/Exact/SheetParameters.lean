/-
Parameters for which means over sheets are near the given function.
-/
import Canon.Lemmas.BareCurves.Exact.Chains
import Canon.Lemmas.BareCurves.Exact.Gap
import Canon.Lemmas.BareCurves.Exact.SheetMean
import Canon.Lemmas.BareCurves.Exact.Variance

/-!
# Parameters of means over sheets

For a given curve there are numbers for which the links between its points have a gap, and for which
the means over its sheets are near all functions that are nearly constant on the sheets.

## Main result

* `BareCurves.Sheets.exists_hasGap`
-/

open Filter Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.Sheets

variable {X : Type} [TopologicalSpace X] {L : Set X} {a κ ζ : X → ℝ}
  {μ : ℝ → ∀ v : BareMap L, Measure v.carrier} {t : ℝ} {u : BareMap L}

/-- Linked points lie on one sheet. -/
theorem mem_connectedComponentIn_of_link_ne_zero (ha : IsWeight a κ) {n : ℕ} {p z : u.carrier}
    (h : link a κ μ n t u p z ≠ 0) : z ∈ connectedComponentIn {x | a (u.toFun x) < 0} p := by
  induction n generalizing p z with
  | zero =>
    rw [link, kernel] at h
    split_ifs at h with hA
    · have h1 := ha.le _ (left_ne_zero_of_mul h)
      have h2 := mem_connectedComponentIn_of_closeness_ne_zero hA
        (h1.trans_lt (by norm_num)) (right_ne_zero_of_mul h)
      change z ∈ connectedComponentIn {x | (a ∘ u.toFun) x < 0} p
      rw [← connectedComponentIn_eq h2]
      exact mem_connectedComponentIn (h1.trans_lt (by norm_num))
    · exact (h rfl).elim
  | succ n ih =>
    obtain ⟨y, hy⟩ : ∃ y, link a κ μ n t u p y * link a κ μ n t u z y ≠ 0 := by
      by_contra! h1
      exact h (by simp [link, h1])
    have h1 := ih (left_ne_zero_of_mul hy)
    have h2 := ih (right_ne_zero_of_mul hy)
    rw [connectedComponentIn_eq h1, ← connectedComponentIn_eq h2]
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, h2⟩)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}

/-- **Parameters of the means** over the sheets of a curve: the links have a gap, and the means are
near functions that are nearly constant on the sheets off a set `Z`. -/
theorem exists_hasGap (ha : IsWeight a κ) (hκ : ∀ x, a x < -2 → 0 < κ x)
    (hwin : ∀ t (u : BareMap L) P, (nearly (σ t) (J t) u P).NeBot → IsWindow (a ∘ u.toFun))
    (hμ : HasLimits σ J μ) (hu : IsWindow (a ∘ u.toFun)) [(μ t u).IsOpenPosMeasure]
    (hζ : Continuous ζ) (hζ0 : ∀ x, 0 ≤ ζ x) (hζa : ∀ x, ζ x ≠ 0 → a x ≤ -4) :
    ∃ n, ∃ c > 0, HasGap a κ μ n (-3) (c / 8) c t u ∧
      ∀ (f : u.carrier → ℝ) (B η : ℝ) (Z : Set u.carrier), Continuous f → (∀ p, |f p| ≤ B) →
        MeasurableSet Z → (∀ p ∉ Z, ∀ z ∉ Z, ζ (u.toFun p) ≠ 0 → ζ (u.toFun z) ≠ 0 →
          z ∈ connectedComponentIn {x | a (u.toFun x) < 0} p → |f p - f z| ≤ η) →
        ∫ p, ζ (u.toFun p) * (sheetMean a κ ζ μ n c t u f p - f p) ^ 2 ∂μ t u ≤
          η ^ 2 * ∫ p, ζ (u.toFun p) ∂μ t u + 8 * B ^ 2 * ∫ p in Z, ζ (u.toFun p) ∂μ t u := by
  have := hμ.1 t u
  have hc (n : ℕ) := (isStable_link (L := L) ha hwin hμ n).continuous t u
  have hC : IsClosed {p : u.carrier | a (u.toFun p) ≤ -3} :=
    isClosed_le (ha.continuous_left.comp u.continuous_toFun) continuous_const
  obtain ⟨n, c, hc0, h1, h2, h3⟩ := exists_forall_eq_zero_or_le (μ := μ t u)
    (K := fun n => link a κ μ n t u) hc (link_nonneg ha 0 t u) (fun n p z => rfl) hC.isCompact
    fun p hp => by
      have h1 : a (u.toFun p) < -2 := by linarith [show a (u.toFun p) ≤ -3 from hp]
      rw [link, kernel, if_pos hu]
      exact mul_pos (hκ _ h1) (by
        have := closeness_self hu (q := p) (by simpa using h1.trans (by norm_num))
        rw [closeness] at this
        rw [this]
        exact one_pos)
  obtain ⟨c₀, hc₀, h4⟩ := exists_forall_integral_sq_le (μ := μ t u) (hc (n + 1)) hC hc0 h2 h1
    (fun p _ z _ => by simp only [link, mul_comm]) h3 (hζ.comp u.continuous_toFun)
    (fun p => hζ0 _) fun p hp => (hζa _ hp).trans (by norm_num : (-4 : ℝ) ≤ -3)
  refine ⟨n, min c₀ (c / 2), by positivity, fun p z hp hz h => ?_, fun f B η Z hf hB hZ h =>
    h4 _ ⟨by positivity, min_le_left _ _⟩ f B η Z hf hB hZ fun p hp z hz hζp hζz hpz =>
      h p hp z hz hζp hζz (mem_connectedComponentIn_of_link_ne_zero ha hpz)⟩
  obtain h5 | h5 := h2 p hp z hz
  · rw [h5] at h
    exact absurd h.1 (not_le.2 (by positivity))
  · have := h.2.trans (min_le_right _ _)
    linarith

end BareCurves.Sheets
