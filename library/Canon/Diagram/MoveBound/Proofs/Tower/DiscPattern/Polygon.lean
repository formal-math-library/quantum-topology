/-
Closed polygons parametrized by the circle.
-/
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Ring.Periodic

/-!
# Closed polygons

A periodic sequence of points whose consecutive segments lie in a set gives a loop in the set that
runs along the segments with equal times.

## Main results

* `LowDimensionalTopology.Tower.exists_polygonLoop`.
-/

open Set Real

noncomputable section

namespace LowDimensionalTopology.Tower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Times that differ by full turns give one point of the circle. -/
theorem circleExp_turn_congr {n : ℕ} (hn : 0 < n) (i : ℕ) (t : ℝ) :
    Circle.exp (2 * π * ((i + t) / n)) = Circle.exp (2 * π * (((i % n : ℕ) + t) / n)) := by
  refine Circle.exp_eq_exp.2 ⟨((i / n : ℕ) : ℤ), ?_⟩
  have h0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have h1 : (i : ℝ) = (i % n : ℕ) + n * (i / n : ℕ) := by exact_mod_cast (Nat.mod_add_div i n).symm
  rw [h1, Int.cast_natCast]
  field_simp
  ring

/-- **The loop along a closed polygon.** -/
theorem exists_polygonLoop {R : Set E} {n : ℕ} (hn : 0 < n) {A : ℕ → E}
    (hA : ∀ i, A (i + n) = A i) (hseg : ∀ i, segment ℝ (A i) (A (i + 1)) ⊆ R) :
    ∃ g : C(Circle, R), ∀ i : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
      (g (Circle.exp (2 * π * ((i + t) / n))) : E) = (1 - t) • A i + t • A (i + 1) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have : Fact ((0 : ℝ) < n) := ⟨Nat.cast_pos.2 hn⟩
  let F : ℝ → E := fun s =>
    A 0 + ∑ j ∈ Finset.range n, max 0 (min 1 (s - j)) • (A (j + 1) - A j)
  have hF : ∀ i < n, ∀ t ∈ Icc (0 : ℝ) 1, F (i + t) = (1 - t) • A i + t • A (i + 1) := by
    intro i hi t ht
    have hj : ∀ j ∈ Finset.range n, max 0 (min 1 ((i : ℝ) + t - j)) • (A (j + 1) - A j) =
        (if j < i then A (j + 1) - A j else 0) + if j = i then t • (A (j + 1) - A j) else 0 := by
      intro j _
      rcases lt_trichotomy j i with h | rfl | h
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
        rw [if_pos h, if_neg h.ne, min_eq_left (by linarith [ht.1]), max_eq_right zero_le_one,
          one_smul, add_zero]
      · rw [if_neg (lt_irrefl _), if_pos rfl, add_sub_cancel_left, min_eq_right ht.2,
          max_eq_right ht.1, zero_add]
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        rw [if_neg h.not_gt, if_neg h.ne', min_eq_right (by linarith [ht.2]),
          max_eq_left (by linarith [ht.2]), zero_smul, add_zero]
    have hfil : (Finset.range n).filter (· < i) = Finset.range i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    simp only [F]
    rw [Finset.sum_congr rfl hj, Finset.sum_add_distrib, ← Finset.sum_filter, hfil,
      Finset.sum_range_sub A i, Finset.sum_ite_eq', if_pos (Finset.mem_range.2 hi)]
    module
  have hF0 : F 0 = A 0 := by simpa using hF 0 hn 0 ⟨le_rfl, zero_le_one⟩
  have hFn : F 0 = F n := by
    have h1 := hF (n - 1) (by omega) 1 ⟨zero_le_one, le_rfl⟩
    rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel, Nat.sub_add_cancel hn, sub_self, zero_smul,
      one_smul, zero_add, ← zero_add n, hA 0, zero_add] at h1
    exact hF0.trans h1.symm
  have hFc : ContinuousOn F (Icc 0 n) := (Continuous.add continuous_const
    (continuous_finsetSum _ fun j _ => (continuous_const.max
      (continuous_const.min (continuous_id.sub continuous_const))).smul
        continuous_const)).continuousOn
  let L := AddCircle.liftIco (n : ℝ) 0 F
  let φ := AddCircle.homeomorphCircle hn0
  have hmem : ∀ q, L q ∈ R := by
    intro q
    obtain ⟨h0, h1⟩ := (AddCircle.equivIco (n : ℝ) 0 q).2
    replace h1 := h1.trans_le (zero_add _).le
    show F (AddCircle.equivIco (n : ℝ) 0 q : ℝ) ∈ R
    set s := (AddCircle.equivIco (n : ℝ) 0 q : ℝ)
    have ht : s - ⌊s⌋₊ ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [Nat.floor_le h0], by linarith [Nat.lt_floor_add_one s]⟩
    rw [← add_sub_cancel (⌊s⌋₊ : ℝ) s, hF _ ((Nat.floor_lt h0).2 h1) _ ht]
    exact hseg _ ⟨_, _, by linarith [ht.2], ht.1, sub_add_cancel _ _, rfl⟩
  refine ⟨⟨fun c => ⟨L (φ.symm c), hmem _⟩,
    ((AddCircle.liftIco_zero_continuous hFn hFc).comp φ.symm.continuous).subtype_mk _⟩,
    fun i t ht => ?_⟩
  show L (φ.symm (Circle.exp (2 * π * ((i + t) / n)))) = _
  rw [circleExp_turn_congr hn, show φ.symm (Circle.exp (2 * π * (((i % n : ℕ) + t) / n))) =
      (((i % n : ℕ) + t : ℝ) : AddCircle (n : ℝ)) from φ.symm_apply_eq.2 (by
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
    congr 1
    ring)]
  have hm := Nat.mod_lt i hn
  have hi : A (i % n) = A i ∧ A (i % n + 1) = A (i + 1) :=
    ⟨Function.Periodic.map_mod_nat (f := A) hA i,
      Function.Periodic.map_mod_nat (f := fun i => A (i + 1)) (fun i => by
        show A (i + n + 1) = A (i + 1)
        rw [add_right_comm, hA]) i⟩
  rw [← hi.2, ← hi.1, ← hF _ hm t ht]
  have hle : ((i % n : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hm
  rcases eq_or_lt_of_le (show ((i % n : ℕ) : ℝ) + t ≤ n by linarith [ht.2]) with he | hlt
  · rw [he, AddCircle.coe_period, ← AddCircle.coe_zero (p := (n : ℝ))]
    exact (AddCircle.liftIco_zero_coe_apply ⟨le_rfl, Nat.cast_pos.2 hn⟩).trans hFn
  · exact AddCircle.liftIco_zero_coe_apply ⟨add_nonneg (Nat.cast_nonneg _) ht.1, hlt⟩

end LowDimensionalTopology.Tower
