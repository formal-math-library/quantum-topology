/-
Every plane diagram is the vertical projection of a link as close to the plane as one likes.
-/
import Canon.Lemmas.Diagram.PlaneLift
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Links of a plane diagram near the plane

A plane diagram is the vertical projection of links that lie as close to the plane as one likes:
the heights of a link above the diagram can be multiplied by a small positive constant.

## Main results

* `Diagram.PlaneDiagram.exists_isProjectionOf_abs_lt`: for every `ε > 0` a plane diagram is the
  vertical projection of a link all of whose points have a height of absolute value less
  than `ε`.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-- **A plane diagram is the vertical projection of a link near the plane**: for every `ε > 0`
there is a link of which the diagram is the vertical projection and whose points all have a
height of absolute value less than `ε`. -/
theorem exists_isProjectionOf_abs_lt (D : PlaneDiagram n) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      D.IsProjectionOf L ∧ ∀ i t, |L i t 2| < ε := by
  obtain ⟨h, h1, h2, h3⟩ := D.exists_height
  have hb : ∀ i, ∃ M : ℝ, ∀ t, |h i t| ≤ M := by
    intro i
    obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1
      (Function.Periodic.isBounded_of_continuous (h2 i) (by positivity) (h1 i).continuous)
    refine ⟨M, fun t => ?_⟩
    have := hM (Set.mem_range_self t)
    rwa [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
  choose M hM using hb
  have hM0 : ∀ i, 0 ≤ M i := fun i => (abs_nonneg _).trans (hM i 0)
  set B : ℝ := ∑ i, M i with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => hM0 i
  have hMB : ∀ i, M i ≤ B := fun i =>
    Finset.single_le_sum (f := M) (fun j _ => hM0 j) (Finset.mem_univ i)
  set c : ℝ := ε / (B + 1) with hc
  have hc0 : 0 < c := div_pos hε (by linarith)
  obtain ⟨L, hL, hh⟩ := D.exists_isProjectionOf_of_height (fun i t => c * h i t)
    (fun i => contDiff_const.mul (h1 i))
    (fun i t => by
      show c * h i (t + 2 * Real.pi) = c * h i t
      rw [h2 i t])
    (by
      intro i j s t hst hne
      have hne' : ¬ SameParam j i t s := by
        rintro ⟨rfl, k, hk⟩
        exact hne ⟨rfl, -k, by push_cast; linarith⟩
      by_cases ho : D.IsOver i s
      · have ho' : ¬ D.IsOver j t := (D.isOver_xor hst hne).1 ho
        rw [(h3 i s ⟨j, t, hst, hne⟩).1 ho, (h3 j t ⟨i, s, hst.symm, hne'⟩).2 ho']
        simp [ho, hc0]
      · have ho' : D.IsOver j t := by
          by_contra hcon
          exact ho ((D.isOver_xor hst hne).2 hcon)
        rw [(h3 i s ⟨j, t, hst, hne⟩).2 ho, (h3 j t ⟨i, s, hst.symm, hne'⟩).1 ho']
        simp [ho, hc0.le])
  refine ⟨L, hL, fun i t => ?_⟩
  rw [hh i t, abs_mul, abs_of_pos hc0]
  calc c * |h i t| ≤ c * B := mul_le_mul_of_nonneg_left ((hM i t).trans (hMB i)) hc0.le
    _ < c * (B + 1) := mul_lt_mul_of_pos_left (by linarith) hc0
    _ = ε := by
      rw [hc]
      field_simp

end PlaneDiagram

end Diagram
