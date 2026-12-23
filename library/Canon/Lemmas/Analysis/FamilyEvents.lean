/-
The events of a generic family of periodic functions: the finite set of times with a flat
critical point and the finite set of times with two critical points on one level.
-/
import Canon.Lemmas.Analysis.FamilyFlatTimes
import Canon.Lemmas.Analysis.FamilyCriticalGap
import Canon.Lemmas.Analysis.FamilyLevelTimes
import Canon.Lemmas.Tangle.HeightEvents

/-!
# The events of a generic family of periodic functions

Let `h u`, for `0 ≤ u ≤ 1`, be a smooth family of `2π`-periodic functions of one real variable,
such as the heights of a family of knots.  A critical point `s` of `h u` is *flat* if the second
derivative of `h u` vanishes at `s` as well.  The family is generic if

* the functions `h 0` and `h 1` have no flat critical point;
* at a flat critical point the third derivative does not vanish and the derivative of `h v` at
  that parameter crosses zero with non-zero speed in the time `v`;
* a time has at most one flat critical point up to the period, and no other critical point of
  that time lies on its level;
* two critical points of one time on one level, which are not congruent modulo the period, move
  with different speeds.

## Main result

* `Analysis.exists_events_of_generic_height`: for a generic family there are a finite set `B` of
  times strictly between `0` and `1`, each with its flat critical parameter, off which every
  `h u` has only nondegenerate critical points, and a finite set `S` of times off which critical
  points of `h u` on one level are congruent modulo the period.

The set `B` is that of `Analysis.finite_flat_times`, the set `S` that of
`Analysis.finite_nonstrict_times`, whose gap is given by `Analysis.exists_gap_of_cubic`.
-/

open scoped ContDiff
open Set

namespace Analysis

variable {h : ℝ → ℝ → ℝ}

/-- **The events of a generic family of periodic functions.**  Let `h u`, `0 ≤ u ≤ 1`, be a
smooth family of periodic functions without flat critical points at the two ends and generic in
between: a flat critical point (first and second derivative zero) has non-zero third derivative
and is crossed with non-zero speed, it is the only flat critical point of its time up to the
period, and no other critical point of that time lies on its level; and two critical points of
one time on one level that are not congruent move with different speeds.  Then there are a
finite set `B` of times strictly between `0` and `1` with a flat critical parameter `σ e` for
every `e ∈ B`, having all these properties, off which every critical point of `h u` is
nondegenerate, and a finite set `S` of times off which critical points of `h u` on one level are
congruent modulo the period. -/
theorem exists_events_of_generic_height (hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => h p.1 p.2)
    (hper : ∀ u, Function.Periodic (h u) (2 * Real.pi))
    (h0 : ∀ s, deriv (h 0) s = 0 → deriv (deriv (h 0)) s ≠ 0)
    (h1 : ∀ s, deriv (h 1) s = 0 → deriv (deriv (h 1)) s ≠ 0)
    (hflat : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, deriv (h u) s = 0 → iteratedDeriv 2 (h u) s = 0 →
      iteratedDeriv 3 (h u) s ≠ 0 ∧ deriv (fun v => deriv (h v) s) u ≠ 0)
    (huniq : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s s', deriv (h u) s = 0 → iteratedDeriv 2 (h u) s = 0 →
      deriv (h u) s' = 0 → iteratedDeriv 2 (h u) s' = 0 →
      ∃ k : ℤ, s' - s = k * (2 * Real.pi))
    (hlevel : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s s', deriv (h u) s = 0 → iteratedDeriv 2 (h u) s = 0 →
      deriv (h u) s' = 0 → h u s' = h u s → ∃ k : ℤ, s' - s = k * (2 * Real.pi))
    (hpair : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s s', deriv (h u) s = 0 → deriv (h u) s' = 0 →
      h u s = h u s' → (¬ ∃ k : ℤ, s - s' = k * (2 * Real.pi)) →
      deriv (fun v => h v s) u ≠ deriv (fun v => h v s') u) :
    ∃ (B S : Finset ℝ) (σ : ℝ → ℝ),
      (∀ e ∈ B, 0 < e ∧ e < 1 ∧ deriv (h e) (σ e) = 0 ∧ iteratedDeriv 2 (h e) (σ e) = 0 ∧
        iteratedDeriv 3 (h e) (σ e) ≠ 0 ∧ deriv (fun u => deriv (h u) (σ e)) e ≠ 0 ∧
        (∀ s : ℝ, deriv (h e) s = 0 → iteratedDeriv 2 (h e) s = 0 →
          ∃ k : ℤ, s - σ e = k * (2 * Real.pi)) ∧
        (∀ s : ℝ, deriv (h e) s = 0 → h e s = h e (σ e) →
          ∃ k : ℤ, s - σ e = k * (2 * Real.pi))) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, u ∉ B → ∀ s, deriv (h u) s = 0 → deriv (deriv (h u)) s ≠ 0) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, u ∉ S → ∀ s s' : ℝ, deriv (h u) s = 0 → deriv (h u) s' = 0 →
        h u s = h u s' → ∃ k : ℤ, s - s' = k * (2 * Real.pi)) := by
  classical
  -- the second iterated derivative is the derivative of the derivative
  have h2 : ∀ u s, iteratedDeriv 2 (h u) s = deriv (deriv (h u)) s := fun u s =>
    congrFun (TangleB.iteratedDeriv_two_eq_deriv_deriv (h u)) s
  -- the times with a flat critical point are finitely many
  have hBfin := finite_flat_times hs hper hflat
  -- critical points of one time on one level keep a distance
  obtain ⟨r, hr, hgap⟩ :=
    exists_gap_of_cubic hs hper fun u hu s hd hd2 => (hflat u hu s hd hd2).1
  -- critical points of one time on one level that are not congruent are nondegenerate
  have hpair' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s s', deriv (h u) s = 0 → deriv (h u) s' = 0 →
      h u s = h u s' → (¬ ∃ k : ℤ, s - s' = k * (2 * Real.pi)) →
      deriv (deriv (h u)) s ≠ 0 ∧ deriv (deriv (h u)) s' ≠ 0 ∧
        deriv (fun v => h v s) u ≠ deriv (fun v => h v s') u := by
    intro u hu s s' hd hd' hlev hnc
    refine ⟨fun hdd => hnc ?_, fun hdd => hnc ?_, hpair u hu s s' hd hd' hlev hnc⟩
    · obtain ⟨k, hk⟩ := hlevel u hu s s' hd ((h2 u s).trans hdd) hd' hlev.symm
      exact ⟨-k, by push_cast; linarith⟩
    · exact hlevel u hu s' s hd' ((h2 u s').trans hdd) hd hlev
  -- the times with two critical points on one level are finitely many
  have hSfin := finite_nonstrict_times hs hper hr hgap hpair'
  -- the flat critical parameter of a time: a chosen one if there is any
  let σ : ℝ → ℝ := fun e =>
    if hex : ∃ s, deriv (h e) s = 0 ∧ iteratedDeriv 2 (h e) s = 0 then hex.choose else 0
  refine ⟨hBfin.toFinset, hSfin.toFinset, σ, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨heI, hex⟩ := hBfin.mem_toFinset.1 he
    have hσ : σ e = hex.choose := dif_pos hex
    obtain ⟨hd, hd2⟩ := hex.choose_spec
    rw [← hσ] at hd hd2
    have hne0 : e ≠ 0 := by
      rintro rfl
      exact h0 _ hd ((h2 0 _).symm.trans hd2)
    have hne1 : e ≠ 1 := by
      rintro rfl
      exact h1 _ hd ((h2 1 _).symm.trans hd2)
    exact ⟨lt_of_le_of_ne heI.1 (Ne.symm hne0), lt_of_le_of_ne heI.2 hne1, hd, hd2,
      (hflat e heI _ hd hd2).1, (hflat e heI _ hd hd2).2,
      fun s hds hds2 => huniq e heI (σ e) s hd hd2 hds hds2,
      fun s hds hlev => hlevel e heI (σ e) s hd hd2 hds hlev⟩
  · intro u hu huB s hd hdd
    exact huB (hBfin.mem_toFinset.2 ⟨hu, s, hd, (h2 u s).trans hdd⟩)
  · intro u hu huS s s' hd hd' hlev
    by_contra hnc
    exact huS (hSfin.mem_toFinset.2 ⟨hu, s, s', hd, hd', hlev, hnc⟩)

end Analysis
