/-
A time far from finitely many small squares is joined to the edge by a segment that avoids them.
-/
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.IntermediateValue

/-!
# Free segments

Of `N + 1` segments of different slopes from a time of the strip to the edge `s = 0` each of `N`
squares of half side `δ` meets one only, unless the time is within `(4 N + 5) δ` of its centre.

## Main results

* `FloerAnalysis.Stab.exists_free_segment`: the segment.
-/

open Set Metric

namespace FloerAnalysis.Stab

/-- **A free segment to the edge.** -/
theorem exists_free_segment {ι : Type*} [Finite ι] {c : ι → ℝ × ℝ} {δ : ℝ} {N : ℕ}
    (hN : Nat.card ι ≤ N) {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hfar : ∀ i, (4 * N + 5) * δ < dist z (c i)) :
    ∃ L : Set (ℝ × ℝ), IsPreconnected L ∧ L ⊆ Icc (0 : ℝ) 1 ×ˢ univ ∧ z ∈ L ∧
      (∃ t : ℝ, (0, t) ∈ L) ∧ ∀ i, ∀ w ∈ L, δ < dist w (c i) := by
  classical
  set slope : Fin (N + 1) → ℝ := fun j => (j : ℕ) / (N + 1) with hslope
  have hs0 : ∀ j, 0 ≤ slope j ∧ slope j ≤ 1 := fun j => by
    refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
    exact_mod_cast j.isLt.le
  let line : Fin (N + 1) → ℝ → ℝ × ℝ := fun j s => (s, z.2 + slope j * (s - z.1))
  have hline : ∀ j, Continuous (line j) := fun j => by fun_prop
  by_contra hno
  have hblock : ∀ j, ∃ i, ∃ s ∈ Icc 0 z.1, dist (line j s) (c i) ≤ δ := by
    intro j
    by_contra h
    push Not at h
    refine hno ⟨line j '' Icc 0 z.1, isPreconnected_Icc.image _ (hline j).continuousOn, ?_,
      ⟨z.1, ⟨hz.1.1, le_rfl⟩, by simp [line]⟩, ⟨z.2 + slope j * (0 - z.1), 0, ⟨le_rfl, hz.1.1⟩,
        by simp [line]⟩, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨⟨hs.1, hs.2.trans hz.1.2⟩, mem_univ _⟩
    · rintro i _ ⟨s, hs, rfl⟩
      exact h i s hs
  choose i s hs hd using hblock
  have hinj : Function.Injective i := by
    intro j j' hij
    by_contra hne
    have hgap : 1 / (N + 1 : ℝ) ≤ |slope j - slope j'| := by
      have h1 : (1 : ℝ) ≤ |((j : ℕ) : ℝ) - (j' : ℕ)| := by
        have h0 : (1 : ℤ) ≤ |((j : ℕ) : ℤ) - (j' : ℕ)| :=
          Int.one_le_abs fun h => hne (Fin.ext (by omega))
        exact_mod_cast h0
      rw [hslope]
      dsimp only
      rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < N + 1)]
      gcongr
    have h2 : dist (line j (s j)) (line j' (s j')) ≤ 2 * δ :=
      (dist_triangle_right _ _ (c (i j))).trans (by linarith [hd j, hij ▸ hd j'])
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at h2
    obtain ⟨ha, hb⟩ := h2
    simp only [line] at ha hb
    have hcross : |(slope j - slope j') * (s j - z.1)| ≤ 4 * δ := by
      have : (slope j - slope j') * (s j - z.1) =
          (z.2 + slope j * (s j - z.1) - (z.2 + slope j' * (s j' - z.1))) -
            slope j' * (s j - s j') := by ring
      rw [this]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (hs0 j').1]
      nlinarith [mul_le_mul (hs0 j').2 ha (abs_nonneg _) zero_le_one]
    have hdx : |s j - z.1| ≤ 4 * (N + 1) * δ := by
      rw [abs_mul] at hcross
      have := (mul_le_mul_of_nonneg_right hgap (abs_nonneg (s j - z.1))).trans hcross
      rw [one_div, inv_mul_le_iff₀ (by positivity)] at this
      linarith
    have hdz : dist z (line j (s j)) ≤ 4 * (N + 1) * δ := by
      rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
      refine ⟨by rwa [abs_sub_comm], ?_⟩
      simp only [line]
      rw [show z.2 - (z.2 + slope j * (s j - z.1)) = -(slope j * (s j - z.1)) by ring, abs_neg,
        abs_mul, abs_of_nonneg (hs0 j).1]
      exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (hs0 j).2) hdx
    linarith [hfar (i j), dist_triangle z (line j (s j)) (c (i j)), hd j]
  have := Nat.card_le_card_of_injective i hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
  omega

end FloerAnalysis.Stab
