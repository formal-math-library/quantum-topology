/-
The points in the sectors at the puncture, and the index of the zero class.
-/
import Canon.BorderedFloer.HolomorphicCurves
import Canon.Lemmas.BorderedFloer.DomainFiniteness

/-!
# Sector points

The points in which the Euler measure reads the sectors at the puncture are off the curves, so it
vanishes with the multiplicities there, and a class without multiplicities has the index of its
chords alone.

## Main results

* `BorderedFloer.AnalyticBorderedDiagram.sectorPoint_notMem`: they are off the curves.
* `BorderedFloer.AnalyticBorderedDiagram.embeddedIndex_eq_of_eq_zero`: the index of a zero class.
-/

open Set HeegaardFloer
open scoped Real

namespace BorderedFloer.AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The direction of a sector is that of no end of an arc. -/
theorem sectorPoint_notMem (j : Fin (4 * k + 1)) :
    H.sectorPoint j ∉ H.alphaSet ∪ H.betaSet := by
  obtain ⟨hanti, hIoo⟩ := H.angle_spec
  set U : ℝ := if h : (j : ℕ) = 0 then 0 else H.angle ⟨j - 1, by omega⟩ with hU
  set L : ℝ := if h : (j : ℕ) = 4 * k then -(2 * π) else H.angle ⟨j, by omega⟩ with hL
  have hUL : L < U := by
    rw [hU, hL]
    split_ifs with h1 h2
    · exact neg_lt_zero.2 (by positivity)
    · exact (hIoo _).1
    · exact (hIoo _).2
    · exact hanti (show (⟨j - 1, by omega⟩ : Fin (4 * k)) < ⟨j, by omega⟩ by
        simp only [Fin.mk_lt_mk]
        omega)
  have hU0 : U ≤ 0 := by
    rw [hU]
    split_ifs with h
    · exact le_rfl
    · exact (hIoo _).2.le
  have hL0 : -(2 * π) ≤ L := by
    rw [hL]
    split_ifs with h
    · exact le_rfl
    · exact (hIoo _).1.le
  refine (DomainFiniteness.sector_spec H (A := {(U + L) / 2}) isPreconnected_singleton
    (singleton_subset_iff.2 ⟨by linarith, by linarith⟩) fun q hq => ?_).2
    ⟨(1 / 2, (U + L) / 2), ⟨⟨by norm_num, by norm_num⟩, rfl⟩, ?_⟩
  · rw [mem_singleton_iff] at hq
    by_cases h : (j : ℕ) ≤ q
    · have hj : (j : ℕ) ≠ 4 * k := by have := q.2; omega
      have : H.angle q ≤ L := by
        rw [hL, dif_neg hj]
        exact hanti.antitone (show (⟨j, by omega⟩ : Fin (4 * k)) ≤ q from h)
      linarith
    · have hj : (j : ℕ) ≠ 0 := by omega
      have : U ≤ H.angle q := by
        rw [hU, dif_neg hj]
        exact hanti.antitone (by
          show (q : ℕ) ≤ (j : ℕ) - 1
          omega)
      linarith
  · simp only [sectorPoint, ← hU, ← hL]
    norm_num

/-- The middle of a quarter of the unit disc is in the disc and on neither axis. -/
theorem quarterMiddle_spec (j : ZMod 4) :
    ((1 + Complex.I) / 2 * Complex.I ^ j.val).im ≠ 0 ∧
      ((1 + Complex.I) / 2 * Complex.I ^ j.val).re ≠ 0 ∧
      (1 + Complex.I) / 2 * Complex.I ^ j.val ∈ Metric.ball (0 : ℂ) 1 := by
  refine ⟨?_, ?_, ?_⟩
  · fin_cases j <;> norm_num [ZMod.val, pow_succ]
  · fin_cases j <;> norm_num [ZMod.val, pow_succ]
  · rw [mem_ball_zero_iff, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one, norm_div,
      div_lt_one (by norm_num), Complex.norm_def]
    norm_num [Complex.normSq_apply]

/-- A class that vanishes off the curves has the index of its chords alone. -/
theorem embeddedIndex_eq_of_eq_zero {n : H.Surface → ℤ}
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet, n a = 0) (x y : H.Generator)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    H.embeddedIndex x y n ρs = ρs.length + (twiceIotaSequence ρs : ℚ) / 2 := by
  have hoff : ∀ a ∈ FloerAnalysis.offCurves (fun _ : Fin 1 => H.alphaSet)
      (fun _ : Fin 1 => H.betaSet), n a = 0 := fun a ha => hn a (by
    simpa [FloerAnalysis.offCurves, FloerAnalysis.curveUnion] using ha)
  have he : FloerAnalysis.eulerMeasure (fun _ : Fin 1 => H.alphaSet)
      (fun _ : Fin 1 => H.betaSet) n = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun R => ?_
    classical
    rw [finsum_eq_if]
    split_ifs with hR
    · obtain ⟨a, ha, rfl⟩ := hR
      have hne : (connectedComponentIn (FloerAnalysis.offCurves (fun _ : Fin 1 => H.alphaSet)
          fun _ : Fin 1 => H.betaSet) a).Nonempty := ⟨a, mem_connectedComponentIn ha⟩
      rw [FloerAnalysis.regionValue, dif_pos hne,
        hoff _ (connectedComponentIn_subset _ _ hne.some_mem)]
      simp
    · rfl
  have hp : ∀ p, FloerAnalysis.pointMeasureAt (fun _ : Fin 1 => H.alphaSet)
      (fun _ : Fin 1 => H.betaSet) n p = 0 := fun p => by
    rw [FloerAnalysis.pointMeasureAt]
    split_ifs with h
    · have hc := Classical.choose_spec h
      rw [Finset.sum_eq_zero fun j _ => ?_, zero_div]
      refine Int.cast_eq_zero.2 (hoff _ ?_)
      obtain ⟨him, hre, hball⟩ := quarterMiddle_spec j
      rw [FloerAnalysis.offCurves, mem_compl_iff, mem_union, not_or]
      exact ⟨fun ha => him ((hc.2.2 _ hball).1.1 ha), fun hb => hre ((hc.2.2 _ hball).2.1 hb)⟩
    · rfl
  simp [embeddedIndex, eulerMeasure, he, hp, hn _ (H.sectorPoint_notMem _)]

end BorderedFloer.AnalyticBorderedDiagram
