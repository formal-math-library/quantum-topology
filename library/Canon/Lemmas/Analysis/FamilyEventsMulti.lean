/-
The events of a generic finite collection of families of periodic functions: the finite set of
times with a flat critical point and the finite set of times with two critical points on one
level.
-/
import Canon.Lemmas.Analysis.FamilyEvents
import Canon.Lemmas.Analysis.FamilyCrossLevelTimes

/-!
# The events of a generic collection of families of periodic functions

Let `h i u`, for `i` in a finite set and `0 ≤ u ≤ 1`, be smooth families of `2π`-periodic
functions of one real variable, such as the heights of the components of a family of links.  A
critical point `s` of `h i u` is *flat* if the second derivative of `h i u` vanishes at `s` as
well.  A critical point of the collection at the time `u` is a pair `(i, s)` of an index and a
critical point of `h i u`; two of them are the same when the indices agree and the parameters
are congruent modulo the period.  The collection is generic if

* the functions `h i 0` and `h i 1` have no flat critical point;
* at a flat critical point the third derivative does not vanish and the derivative of `h i v`
  at that parameter crosses zero with non-zero speed in the time `v`;
* a time has at most one flat critical point, and no other critical point of that time lies on
  its level;
* two different critical points of one time on one level move with different speeds.

## Main result

* `Analysis.exists_events_of_generic_heights`: for a generic collection there are a finite set
  `B` of times strictly between `0` and `1`, each with a flat critical point having all these
  properties, off which every `h i u` has only nondegenerate critical points, and a finite set
  `S` of times off which two critical points on one level are the same.

For one family this is `Analysis.exists_events_of_generic_height`.  The set `B` is the union of
the sets of `Analysis.finite_flat_times`; the set `S` is the union of the sets of
`Analysis.finite_nonstrict_times` for each family and of `Analysis.finite_cross_level_times` for
each pair of different families.
-/

open scoped ContDiff
open Set

namespace Analysis

variable {ι : Type*} {h : ι → ℝ → ℝ → ℝ}

/-- **The events of a generic collection of families of periodic functions.**  Let `h i u`,
`0 ≤ u ≤ 1`, be finitely many smooth families of periodic functions without flat critical points
at the two ends and generic in between: a flat critical point (first and second derivative zero)
has non-zero third derivative and is crossed with non-zero speed, it is the only flat critical
point of its time among all the families, and no other critical point of that time lies on its
level; and two different critical points of one time on one level move with different speeds.
Then there are a finite set `B` of times strictly between `0` and `1`, each with a flat critical
point having all these properties, off which every critical point of every `h i u` is
nondegenerate, and a finite set `S` of times off which two critical points on one level belong
to the same family and are congruent modulo the period. -/
theorem exists_events_of_generic_heights [Finite ι]
    (hs : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => h i p.1 p.2)
    (hper : ∀ i u, Function.Periodic (h i u) (2 * Real.pi))
    (h0 : ∀ i s, deriv (h i 0) s = 0 → deriv (deriv (h i 0)) s ≠ 0)
    (h1 : ∀ i s, deriv (h i 1) s = 0 → deriv (deriv (h i 1)) s ≠ 0)
    (hflat : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, deriv (h i u) s = 0 →
      iteratedDeriv 2 (h i u) s = 0 →
      iteratedDeriv 3 (h i u) s ≠ 0 ∧ deriv (fun v => deriv (h i v) s) u ≠ 0)
    (huniq : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s s', deriv (h i u) s = 0 →
      iteratedDeriv 2 (h i u) s = 0 → deriv (h j u) s' = 0 → iteratedDeriv 2 (h j u) s' = 0 →
      j = i ∧ ∃ n : ℤ, s' - s = n * (2 * Real.pi))
    (hlevel : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s s', deriv (h i u) s = 0 →
      iteratedDeriv 2 (h i u) s = 0 → deriv (h j u) s' = 0 → h j u s' = h i u s →
      j = i ∧ ∃ n : ℤ, s' - s = n * (2 * Real.pi))
    (hpair : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s s', deriv (h i u) s = 0 → deriv (h j u) s' = 0 →
      h i u s = h j u s' → (¬ (i = j ∧ ∃ n : ℤ, s - s' = n * (2 * Real.pi))) →
      deriv (fun v => h i v s) u ≠ deriv (fun v => h j v s') u) :
    ∃ B S : Finset ℝ,
      (∀ e ∈ B, 0 < e ∧ e < 1 ∧ ∃ (i₀ : ι) (s₀ : ℝ), deriv (h i₀ e) s₀ = 0 ∧
        iteratedDeriv 2 (h i₀ e) s₀ = 0 ∧ iteratedDeriv 3 (h i₀ e) s₀ ≠ 0 ∧
        deriv (fun u => deriv (h i₀ u) s₀) e ≠ 0 ∧
        (∀ i s, deriv (h i e) s = 0 → iteratedDeriv 2 (h i e) s = 0 →
          i = i₀ ∧ ∃ n : ℤ, s - s₀ = n * (2 * Real.pi)) ∧
        (∀ i s, deriv (h i e) s = 0 → h i e s = h i₀ e s₀ →
          i = i₀ ∧ ∃ n : ℤ, s - s₀ = n * (2 * Real.pi))) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, u ∉ B → ∀ i s, deriv (h i u) s = 0 →
        deriv (deriv (h i u)) s ≠ 0) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, u ∉ S → ∀ i j s s', deriv (h i u) s = 0 → deriv (h j u) s' = 0 →
        h i u s = h j u s' → i = j ∧ ∃ n : ℤ, s - s' = n * (2 * Real.pi)) := by
  classical
  -- the second iterated derivative is the derivative of the derivative
  have h2 : ∀ i u s, iteratedDeriv 2 (h i u) s = deriv (deriv (h i u)) s := fun i u s =>
    congrFun (TangleB.iteratedDeriv_two_eq_deriv_deriv (h i u)) s
  -- the times with a flat critical point are finitely many
  have hBfin : (⋃ i, {u | u ∈ Icc (0 : ℝ) 1 ∧
      ∃ s, deriv (h i u) s = 0 ∧ iteratedDeriv 2 (h i u) s = 0}).Finite :=
    finite_iUnion fun i => finite_flat_times (hs i) (hper i) fun u hu s => hflat u hu i s
  -- two critical points on one level are nondegenerate and move with different speeds
  have hpair' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s s', deriv (h i u) s = 0 → deriv (h j u) s' = 0 →
      h i u s = h j u s' → (¬ (i = j ∧ ∃ n : ℤ, s - s' = n * (2 * Real.pi))) →
      deriv (deriv (h i u)) s ≠ 0 ∧ deriv (deriv (h j u)) s' ≠ 0 ∧
        deriv (fun v => h i v s) u ≠ deriv (fun v => h j v s') u := by
    intro u hu i j s s' hd hd' hlev hnc
    refine ⟨fun hdd => hnc ?_, fun hdd => hnc ?_, hpair u hu i j s s' hd hd' hlev hnc⟩
    · obtain ⟨hji, n, hn⟩ := hlevel u hu i j s s' hd ((h2 i u s).trans hdd) hd' hlev.symm
      exact ⟨hji.symm, -n, by push_cast; linarith⟩
    · exact hlevel u hu j i s' s hd' ((h2 j u s').trans hdd) hd hlev
  -- the times with two critical points of one family on one level are finitely many
  have hSsame : ∀ i, {u | u ∈ Icc (0 : ℝ) 1 ∧ ∃ s s', deriv (h i u) s = 0 ∧
      deriv (h i u) s' = 0 ∧ h i u s = h i u s' ∧
      ¬ ∃ n : ℤ, s - s' = n * (2 * Real.pi)}.Finite := by
    intro i
    obtain ⟨r, hr, hgap⟩ :=
      exists_gap_of_cubic (hs i) (hper i) fun u hu s hd hd2 => (hflat u hu i s hd hd2).1
    exact finite_nonstrict_times (hs i) (hper i) hr hgap fun u hu s s' hd hd' hlev hnc =>
      hpair' u hu i i s s' hd hd' hlev fun hcon => hnc hcon.2
  -- the times with critical points of two different families on one level are finitely many
  have hScross : ∀ i j, i ≠ j → {u | u ∈ Icc (0 : ℝ) 1 ∧ ∃ s s', deriv (h i u) s = 0 ∧
      deriv (h j u) s' = 0 ∧ h i u s = h j u s'}.Finite := fun i j hij =>
    finite_cross_level_times (hs i) (hs j) (hper i) (hper j) fun u hu s s' hd hd' hlev =>
      hpair' u hu i j s s' hd hd' hlev fun hcon => hij hcon.1
  have hSfin : ((⋃ i, {u | u ∈ Icc (0 : ℝ) 1 ∧ ∃ s s', deriv (h i u) s = 0 ∧
      deriv (h i u) s' = 0 ∧ h i u s = h i u s' ∧
      ¬ ∃ n : ℤ, s - s' = n * (2 * Real.pi)}) ∪
      ⋃ p : {p : ι × ι // p.1 ≠ p.2}, {u | u ∈ Icc (0 : ℝ) 1 ∧ ∃ s s',
        deriv (h p.1.1 u) s = 0 ∧ deriv (h p.1.2 u) s' = 0 ∧
        h p.1.1 u s = h p.1.2 u s'}).Finite :=
    (finite_iUnion hSsame).union (finite_iUnion fun p => hScross p.1.1 p.1.2 p.2)
  refine ⟨hBfin.toFinset, hSfin.toFinset, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i₀, heI, s₀, hd, hd2⟩ := mem_iUnion.1 (hBfin.mem_toFinset.1 he)
    have hne0 : e ≠ 0 := by
      rintro rfl
      exact h0 _ _ hd ((h2 i₀ 0 _).symm.trans hd2)
    have hne1 : e ≠ 1 := by
      rintro rfl
      exact h1 _ _ hd ((h2 i₀ 1 _).symm.trans hd2)
    exact ⟨lt_of_le_of_ne heI.1 (Ne.symm hne0), lt_of_le_of_ne heI.2 hne1, i₀, s₀, hd, hd2,
      (hflat e heI i₀ s₀ hd hd2).1, (hflat e heI i₀ s₀ hd hd2).2,
      fun i s hds hds2 => huniq e heI i₀ i s₀ s hd hd2 hds hds2,
      fun i s hds hlev => hlevel e heI i₀ i s₀ s hd hd2 hds hlev⟩
  · intro u hu huB i s hd hdd
    exact huB (hBfin.mem_toFinset.2 (mem_iUnion.2 ⟨i, hu, s, hd, (h2 i u s).trans hdd⟩))
  · intro u hu huS i j s s' hd hd' hlev
    by_contra hnc
    refine huS (hSfin.mem_toFinset.2 ?_)
    by_cases hij : i = j
    · subst hij
      exact Or.inl (mem_iUnion.2 ⟨i, hu, s, s', hd, hd', hlev, fun hcon => hnc ⟨rfl, hcon⟩⟩)
    · exact Or.inr (mem_iUnion.2 ⟨⟨(i, j), hij⟩, hu, s, s', hd, hd', hlev⟩)

end Analysis
