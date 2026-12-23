import Canon.Lemmas.Braid.Homological.Leray.Sheets
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fintype.Fin
import Mathlib.Topology.Instances.Discrete

/-!
# Half planes, vertical strips and chambers

For real punctures `p j` in increasing order, the plane without the real axis consists of two
open half planes, and the plane without the vertical lines through the punctures consists of
`n + 1` open vertical strips; the strip with index `k` has exactly `k` punctures on its left.
This file contains the elementary facts about these convex sets that the computation of the
homology of the Lawrence–Krammer cover uses.

## Main definitions and results

* `Braid.Leray.halfPlane ε`, `Braid.Leray.strip p k`: the half planes and the strips.
* `Braid.Leray.stripIdx p z`: the number of punctures to the left of `z`.
* `Braid.Leray.mem_strip_iff`: a point off the vertical lines lies in the strip of its index.
* `Braid.Leray.exists_closedBall_subset`: every chamber contains a closed disc that lies in the
  unit disc.
-/

namespace Braid

namespace Leray

open Complex Topology

variable {n : ℕ} (p : Fin n → ℝ)

/-- The open upper (`true`) or lower (`false`) half plane. -/
def halfPlane (ε : Bool) : Set ℂ :=
  {z | if ε then 0 < z.im else z.im < 0}

/-- The open vertical strip with the punctures of index below `k` on its left and the others on
its right. -/
def strip (k : Fin (n + 1)) : Set ℂ :=
  {z | ∀ j : Fin n, ((j : ℕ) < k → p j < z.re) ∧ ((k : ℕ) ≤ j → z.re < p j)}

/-- The number of punctures to the left of the point `z`, as an index of a strip. -/
noncomputable def stripIdx (z : ℂ) : Fin (n + 1) :=
  ⟨(Finset.univ.filter fun j => p j < z.re).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (Fintype.card_fin n).le)⟩

/-- The two half planes are convex. -/
theorem convex_halfPlane (ε : Bool) : Convex ℝ (halfPlane ε) := by
  cases ε
  · exact convex_halfSpace_im_lt 0
  · exact convex_halfSpace_im_gt 0

/-- The vertical strips are convex. -/
theorem convex_strip (k : Fin (n + 1)) : Convex ℝ (strip p k) := by
  have h : strip p k = ⋂ j : Fin n,
      if (j : ℕ) < k then {z : ℂ | p j < z.re} else {z : ℂ | z.re < p j} := by
    ext z
    simp only [strip, Set.mem_ofPred_eq, Set.mem_iInter]
    refine forall_congr' fun j => ?_
    by_cases hj : (j : ℕ) < k
    · simp [hj, not_le.2 hj]
    · simp [hj, not_lt.1 hj]
  rw [h]
  refine convex_iInter fun j => ?_
  split_ifs
  · exact convex_halfSpace_re_gt _
  · exact convex_halfSpace_re_lt _

variable {p}

/-- A point of a strip does not lie on a vertical line through a puncture. -/
theorem re_ne_of_mem_strip {z : ℂ} {k : Fin (n + 1)} (hz : z ∈ strip p k) (j : Fin n) :
    z.re ≠ p j := by
  rcases lt_or_ge (j : ℕ) k with h | h
  · exact ((hz j).1 h).ne'
  · exact ((hz j).2 h).ne

/-- The punctures to the left of a point of the strip `k` are those of index below `k`. -/
theorem lt_re_iff_of_mem_strip {z : ℂ} {k : Fin (n + 1)} (hz : z ∈ strip p k) (j : Fin n) :
    p j < z.re ↔ (j : ℕ) < k := by
  refine ⟨fun h => ?_, (hz j).1⟩
  by_contra hj
  exact lt_asymm h ((hz j).2 (not_lt.1 hj))

/-- A point of the strip `k` has index `k`. -/
theorem stripIdx_of_mem_strip {z : ℂ} {k : Fin (n + 1)} (hz : z ∈ strip p k) :
    stripIdx p z = k := by
  apply Fin.ext
  show (Finset.univ.filter fun j => p j < z.re).card = k
  have h : (Finset.univ.filter fun j : Fin n => p j < z.re) =
      Finset.univ.filter fun j : Fin n => (j : ℕ) < (k : ℕ) :=
    Finset.filter_congr fun j _ => lt_re_iff_of_mem_strip hz j
  rw [h, Fin.card_filter_val_lt]
  exact min_eq_right (Nat.lt_succ_iff.1 k.2)

/-- The number of punctures that are not to the left of a point of the strip `k`. -/
theorem card_filter_not_lt {z : ℂ} {k : Fin (n + 1)} (hz : z ∈ strip p k) :
    (Finset.univ.filter fun j => ¬ p j < z.re).card = n - k := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun j => p j < z.re)
  have h2 : (Finset.univ.filter fun j => p j < z.re).card = k :=
    congrArg Fin.val (stripIdx_of_mem_strip hz)
  rw [h2, Finset.card_univ, Fintype.card_fin] at h1
  omega

/-- For punctures in increasing order, a point off the vertical lines through the punctures
lies in the strip `k` exactly when it has `k` punctures on its left. -/
theorem mem_strip_iff (hp : StrictMono p) {z : ℂ} (hz : ∀ j, z.re ≠ p j) {k : Fin (n + 1)} :
    z ∈ strip p k ↔ stripIdx p z = k := by
  refine ⟨stripIdx_of_mem_strip, ?_⟩
  rintro rfl
  set L : Finset (Fin n) := Finset.univ.filter fun j => p j < z.re with hL
  have hmem : ∀ j : Fin n, j ∈ L ↔ p j < z.re := fun j => by simp [hL]
  have key : ∀ j : Fin n, p j < z.re ↔ (j : ℕ) < L.card := by
    intro j
    constructor
    · intro hj
      have hsub : (Finset.univ.filter fun i : Fin n => (i : ℕ) < (j : ℕ) + 1) ⊆ L := by
        intro i hi
        rw [Finset.mem_filter] at hi
        have hij : i ≤ j := Nat.lt_succ_iff.1 hi.2
        exact (hmem i).2 ((hp.monotone hij).trans_lt hj)
      have hc := Finset.card_le_card hsub
      rw [Fin.card_filter_val_lt, min_eq_right (Nat.succ_le_of_lt j.2)] at hc
      exact hc
    · intro hj
      by_contra hnot
      have hsub : L ⊆ Finset.univ.filter fun i : Fin n => (i : ℕ) < (j : ℕ) := by
        intro i hi
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hij
        exact hnot ((hp.monotone (not_lt.1 hij)).trans_lt ((hmem i).1 hi))
      have hc := Finset.card_le_card hsub
      rw [Fin.card_filter_val_lt, min_eq_right j.2.le] at hc
      exact absurd hj (not_lt.2 hc)
  intro j
  refine ⟨fun h => (key j).2 h, fun h => ?_⟩
  rcases lt_or_gt_of_ne (hz j) with h' | h'
  · exact h'
  · exact absurd ((key j).1 h') (not_lt.2 h)

/-- The strip `k` lies between two numbers `L < R` of the interval `[-1, 1]`. -/
theorem exists_strip_bounds (hp : StrictMono p) (hp1 : ∀ j, |p j| < 1) (k : Fin (n + 1)) :
    ∃ L R : ℝ, -1 ≤ L ∧ L < R ∧ R ≤ 1 ∧ (∀ j : Fin n, (j : ℕ) < k → p j ≤ L) ∧
      ∀ j : Fin n, (k : ℕ) ≤ j → R ≤ p j := by
  have hlo : ∀ j, -1 < p j := fun j => (abs_lt.1 (hp1 j)).1
  have hhi : ∀ j, p j < 1 := fun j => (abs_lt.1 (hp1 j)).2
  by_cases h0 : (k : ℕ) = 0
  · by_cases hn : (k : ℕ) < n
    · refine ⟨-1, p ⟨k, hn⟩, le_rfl, hlo _, (hhi _).le, fun j hj => ?_, fun j hj => ?_⟩
      · omega
      · exact hp.monotone (show (⟨k, hn⟩ : Fin n) ≤ j from hj)
    · refine ⟨-1, 1, le_rfl, by norm_num, le_rfl, fun j hj => ?_, fun j hj => ?_⟩
      · omega
      · exact absurd (hj.trans_lt j.2) hn
  · have hk1 : (k : ℕ) - 1 < n := by have := k.2; omega
    by_cases hn : (k : ℕ) < n
    · refine ⟨p ⟨(k : ℕ) - 1, hk1⟩, p ⟨k, hn⟩, (hlo _).le, hp (show (⟨(k : ℕ) - 1, hk1⟩ : Fin n) <
        ⟨k, hn⟩ from by show (k : ℕ) - 1 < k; omega), (hhi _).le, fun j hj => ?_, fun j hj => ?_⟩
      · exact hp.monotone (show j ≤ (⟨(k : ℕ) - 1, hk1⟩ : Fin n) from by
          show (j : ℕ) ≤ (k : ℕ) - 1; omega)
      · exact hp.monotone (show (⟨k, hn⟩ : Fin n) ≤ j from hj)
    · refine ⟨p ⟨(k : ℕ) - 1, hk1⟩, 1, (hlo _).le, hhi _, le_rfl, fun j hj => ?_, fun j hj => ?_⟩
      · exact hp.monotone (show j ≤ (⟨(k : ℕ) - 1, hk1⟩ : Fin n) from by
          show (j : ℕ) ≤ (k : ℕ) - 1; omega)
      · exact absurd (hj.trans_lt j.2) hn

/-- Every chamber contains a closed disc of positive radius that lies in the closed unit
disc. -/
theorem exists_closedBall_subset (hp : StrictMono p) (hp1 : ∀ j, |p j| < 1) (ε : Bool)
    (k : Fin (n + 1)) : ∃ (m : ℂ) (r : ℝ), 0 < r ∧
      Metric.closedBall m r ⊆ halfPlane ε ∩ strip p k ∩ Metric.closedBall 0 1 := by
  obtain ⟨L, R, hL, hLR, hR, hleft, hright⟩ := exists_strip_bounds hp hp1 k
  set d : ℝ := (R - L) / 2 with hd
  have hdpos : 0 < d := by rw [hd]; linarith
  set c : ℝ := (L + R) / 2 with hc
  set y : ℝ := if ε then d / 2 else -(d / 2) with hy
  have hyabs : |y| = d / 2 := by
    rw [hy]
    split_ifs
    · exact abs_of_pos (by linarith)
    · rw [abs_neg]; exact abs_of_pos (by linarith)
  refine ⟨⟨c, y⟩, d / 4, by linarith, fun z hz => ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hre : |z.re - c| ≤ d / 4 := by
    have h := abs_re_le_norm (z - ⟨c, y⟩)
    rw [sub_re] at h
    exact h.trans hz
  have him : |z.im - y| ≤ d / 4 := by
    have h := abs_im_le_norm (z - ⟨c, y⟩)
    rw [sub_im] at h
    exact h.trans hz
  obtain ⟨hre1, hre2⟩ := abs_le.1 hre
  obtain ⟨him1, him2⟩ := abs_le.1 him
  refine ⟨⟨?_, fun j => ⟨fun hj => ?_, fun hj => ?_⟩⟩, ?_⟩
  · show if ε then 0 < z.im else z.im < 0
    cases ε
    · have : y = -(d / 2) := by simp [hy]
      simp only [Bool.false_eq_true, if_false]
      linarith
    · have : y = d / 2 := by simp [hy]
      simp only [if_true]
      linarith
  · have := hleft j hj
    rw [hd, hc] at *
    linarith
  · have := hright j hj
    rw [hd, hc] at *
    linarith
  · rw [mem_closedBall_zero_iff]
    have h1 : ‖(⟨c, y⟩ : ℂ)‖ ≤ |c| + |y| := norm_le_abs_re_add_abs_im _
    have h2 : |c| ≤ 1 - d := by
      rw [abs_le, hc, hd]
      constructor <;> linarith
    have h3 : ‖z‖ ≤ ‖z - ⟨c, y⟩‖ + ‖(⟨c, y⟩ : ℂ)‖ := by
      have := norm_add_le (z - ⟨c, y⟩) ⟨c, y⟩
      rwa [sub_add_cancel] at this
    linarith

end Leray

end Braid
