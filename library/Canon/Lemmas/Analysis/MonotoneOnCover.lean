/-
A function on an interval that is monotone on the members of a finite closed cover is monotone.
-/
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Monotonicity from a finite closed cover

A real function on an interval that is monotone on each member of a finite cover of the interval
by closed sets is monotone on the interval.  The members of the cover need not be intervals.

## Main results

* `monotoneOn_Icc_of_finite_closed_cover`: the statement above.
-/

/-- Around each point of the interval there is a radius within which the function lies below
its value at the point on the left and above it on the right: nearby points of the interval
lie in a member of the closed cover that also contains the point. -/
theorem exists_pos_forall_abs_sub_lt_of_finite_closed_cover {ι : Type*} [Finite ι] {a b : ℝ}
    {φ : ℝ → ℝ} (A : ι → Set ℝ) (hA : ∀ i, IsClosed (A i)) (hcov : Set.Icc a b ⊆ ⋃ i, A i)
    (hmono : ∀ i, MonotoneOn φ (A i ∩ Set.Icc a b)) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ∃ δ > 0, ∀ s ∈ Set.Icc a b, |s - t| < δ → (s ≤ t → φ s ≤ φ t) ∧ (t ≤ s → φ t ≤ φ s) := by
  have hev : ∀ᶠ s in nhds t, ∀ i, t ∉ A i → s ∉ A i := by
    rw [Filter.eventually_all]
    intro i
    by_cases hti : t ∈ A i
    · exact Filter.Eventually.of_forall fun s h => absurd hti h
    · exact ((hA i).isOpen_compl.eventually_mem hti).mono fun s hs _ => hs
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ, fun s hs hst => ?_⟩
  obtain ⟨i, hsi⟩ := Set.mem_iUnion.mp (hcov hs)
  have hti : t ∈ A i := by
    by_contra hti
    exact hball (by rwa [Real.dist_eq]) i hti hsi
  exact ⟨fun h => hmono i ⟨hsi, hs⟩ ⟨hti, ht⟩ h, fun h => hmono i ⟨hti, ht⟩ ⟨hsi, hs⟩ h⟩

/-- A real function on an interval that is monotone on each member of a finite cover of the
interval by closed sets is monotone on the interval. -/
theorem monotoneOn_Icc_of_finite_closed_cover {ι : Type*} [Finite ι] {a b : ℝ} {φ : ℝ → ℝ}
    (A : ι → Set ℝ) (hA : ∀ i, IsClosed (A i)) (hcov : Set.Icc a b ⊆ ⋃ i, A i)
    (hmono : ∀ i, MonotoneOn φ (A i ∩ Set.Icc a b)) : MonotoneOn φ (Set.Icc a b) := by
  intro x hx y hy hxy
  have hloc := fun {t : ℝ} (ht : t ∈ Set.Icc a b) =>
    exists_pos_forall_abs_sub_lt_of_finite_closed_cover A hA hcov hmono ht
  have hsub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1 hy.2
  set S : Set ℝ := {t | t ∈ Set.Icc x y ∧ ∀ s ∈ Set.Icc x t, φ x ≤ φ s}
  have hxS : x ∈ S := by
    refine ⟨⟨le_rfl, hxy⟩, fun s hs => ?_⟩
    rw [le_antisymm hs.2 hs.1]
  have hbdd : BddAbove S := ⟨y, fun t ht => ht.1.2⟩
  set τ := sSup S
  have hxτ : x ≤ τ := le_csSup hbdd hxS
  have hτy : τ ≤ y := csSup_le ⟨x, hxS⟩ fun t ht => ht.1.2
  have hτab : τ ∈ Set.Icc a b := hsub ⟨hxτ, hτy⟩
  -- the function is at least `φ x` strictly before `τ`
  have hF1 : ∀ s, x ≤ s → s < τ → φ x ≤ φ s := by
    intro s hxs hsτ
    obtain ⟨t, htS, hst⟩ := exists_lt_of_lt_csSup ⟨x, hxS⟩ hsτ
    exact htS.2 s ⟨hxs, hst.le⟩
  obtain ⟨δ, hδ, hδτ⟩ := hloc hτab
  -- and at `τ` itself
  have hF2 : φ x ≤ φ τ := by
    rcases hxτ.eq_or_lt with h | h
    · rw [← h]
    · have hs1 : x ≤ max x (τ - δ / 2) := le_max_left _ _
      have hs2 : max x (τ - δ / 2) < τ := max_lt h (by linarith)
      have hs3 : τ - δ / 2 ≤ max x (τ - δ / 2) := le_max_right _ _
      have hsab : max x (τ - δ / 2) ∈ Set.Icc a b := hsub ⟨hs1, hs2.le.trans hτy⟩
      have habs : |max x (τ - δ / 2) - τ| < δ := by
        rw [abs_lt]
        constructor <;> linarith
      exact (hF1 _ hs1 hs2).trans ((hδτ _ hsab habs).1 hs2.le)
  -- so `τ` is the right end point
  have hF3 : τ = y := by
    by_contra hne
    have hlt : τ < y := lt_of_le_of_ne hτy hne
    have ht1 : τ < min y (τ + δ / 2) := lt_min hlt (by linarith)
    have ht2 : min y (τ + δ / 2) ≤ y := min_le_left _ _
    have ht3 : min y (τ + δ / 2) ≤ τ + δ / 2 := min_le_right _ _
    have htS : min y (τ + δ / 2) ∈ S := by
      refine ⟨⟨hxτ.trans ht1.le, ht2⟩, fun s hs => ?_⟩
      rcases lt_or_ge s τ with hsτ | hsτ
      · exact hF1 s hs.1 hsτ
      · have hsab : s ∈ Set.Icc a b := hsub ⟨hs.1, hs.2.trans ht2⟩
        have habs : |s - τ| < δ := by
          rw [abs_lt]
          constructor <;> linarith [hs.2]
        exact hF2.trans ((hδτ s hsab habs).2 hsτ)
    exact absurd (le_csSup hbdd htS) (not_le.mpr ht1)
  rw [← hF3]
  exact hF2
