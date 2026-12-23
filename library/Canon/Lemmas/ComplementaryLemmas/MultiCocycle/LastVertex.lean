import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Order.Interval.Finset.Fin

/-!
# The vertices at which the weights of a point of a simplex sum up to a given number

The weights of a point of a simplex from a vertex on have a sum, which decreases from `1` as the
vertex moves on. The last vertex at which it still lies in a given upper set of numbers is natural:
a monotone map of vertices sends it to the one of the image of the point.

## Main definitions and results

* `ComplementaryLemmas.upperWeight`: the sum of the weights from a vertex on.
* `ComplementaryLemmas.lastVertex`: the last vertex, with `ComplementaryLemmas.le_lastVertex_iff` and
  `ComplementaryLemmas.lastVertex_map`.
-/

open Finset

noncomputable section

namespace ComplementaryLemmas

variable {k m : ℕ}

/-- The sum of the weights of a point from a vertex on. -/
def upperWeight (t : stdSimplex ℝ (Fin (k + 1))) (j : Fin (k + 1)) : ℝ :=
  ∑ i ∈ univ.filter (j ≤ ·), t i

theorem upperWeight_zero (t : stdSimplex ℝ (Fin (k + 1))) : upperWeight t 0 = 1 := by
  simp [upperWeight]

theorem upperWeight_antitone (t : stdSimplex ℝ (Fin (k + 1))) : Antitone (upperWeight t) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg
    (monotone_filter_right _ fun _ _ => h.trans) fun i _ _ => stdSimplex.zero_le t i

theorem upperWeight_nonneg (t : stdSimplex ℝ (Fin (k + 1))) (j : Fin (k + 1)) :
    0 ≤ upperWeight t j :=
  sum_nonneg fun i _ => stdSimplex.zero_le t i

theorem continuous_upperWeight (j : Fin (k + 1)) :
    Continuous fun t : stdSimplex ℝ (Fin (k + 1)) => upperWeight t j :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_subtype_val

/-- The sum of the weights of the image of a point. -/
theorem upperWeight_map (θ : Fin (m + 1) → Fin (k + 1)) (s : stdSimplex ℝ (Fin (m + 1)))
    (j : Fin (k + 1)) :
    upperWeight (stdSimplex.map θ s) j = ∑ i ∈ univ.filter (j ≤ θ ·), s i := by
  classical
  simp only [upperWeight, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  rw [← sum_fiberwise_of_maps_to (t := univ.filter (j ≤ ·)) (g := θ)
    fun i hi => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2⟩]
  refine sum_congr rfl fun a ha => sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [mem_filter, mem_univ, true_and] at ha ⊢
  exact ⟨fun h => ⟨h ▸ ha, h⟩, fun h => h.2⟩

open Classical in
/-- The last vertex from which on the weights have a sum in a given set. -/
def lastVertex (S : Set ℝ) (t : stdSimplex ℝ (Fin (k + 1))) : Fin (k + 1) :=
  (univ.filter fun j => upperWeight t j ∈ S).sup id

variable {S : Set ℝ}

theorem le_lastVertex_iff (hS : IsUpperSet S) (h1 : 1 ∈ S) (t : stdSimplex ℝ (Fin (k + 1)))
    (j : Fin (k + 1)) : j ≤ lastVertex S t ↔ upperWeight t j ∈ S := by
  classical
  refine ⟨fun h => ?_, fun h => le_sup (f := id) (mem_filter.2 ⟨mem_univ _, h⟩)⟩
  obtain ⟨i, hi, e⟩ := exists_mem_eq_sup (univ.filter fun j => upperWeight t j ∈ S)
    ⟨0, mem_filter.2 ⟨mem_univ _, upperWeight_zero t ▸ h1⟩⟩ id
  exact hS (upperWeight_antitone t (h.trans_eq e)) (mem_filter.1 hi).2

/-- A monotone map of vertices preserves the last vertex. -/
theorem lastVertex_map (hS : IsUpperSet S) (h1 : 1 ∈ S) (h0 : 0 ∉ S)
    {θ : Fin (m + 1) → Fin (k + 1)} (hθ : Monotone θ) (s : stdSimplex ℝ (Fin (m + 1))) :
    lastVertex S (stdSimplex.map θ s) = θ (lastVertex S s) := by
  refine eq_of_forall_le_iff fun j => ?_
  rw [le_lastVertex_iff hS h1, upperWeight_map]
  constructor
  · intro h
    have hne : (univ.filter (j ≤ θ ·)).Nonempty := nonempty_iff_ne_empty.2 fun he =>
      h0 (by rwa [he, sum_empty] at h)
    obtain ⟨i, hi, hmin⟩ := exists_min_image _ id hne
    refine (mem_filter.1 hi).2.trans (hθ ((le_lastVertex_iff hS h1 s i).2 (hS ?_ h)))
    exact sum_le_sum_of_subset_of_nonneg (fun l hl => mem_filter.2 ⟨mem_univ _, hmin l hl⟩)
      fun l _ _ => stdSimplex.zero_le s l
  · intro h
    refine hS (sum_le_sum_of_subset_of_nonneg (fun l hl => ?_)
      fun l _ _ => stdSimplex.zero_le s l) ((le_lastVertex_iff hS h1 s _).1 le_rfl)
    exact mem_filter.2 ⟨mem_univ _, h.trans (hθ (mem_filter.1 hl).2)⟩

end ComplementaryLemmas
