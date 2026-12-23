/-
From barycentric to cubical coordinates.
-/
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Cubical coordinates

The map that takes a point with the barycentric coordinates `b` to the numbers
`∑ w, min (b v) (b w)` takes the faces of a simplex to unions of faces of a cube.  It is linear on
the barycentric subdivision, where it takes the barycentre of a face to the vertex of the cube that
marks the face.

## Main definitions

* `KirbySiebenmann.cubical b`: the cubical coordinates.

## Main results

* `KirbySiebenmann.cubical_injOn`, `KirbySiebenmann.exists_cubical_eq`: the map is a bijection.
-/

open Finset

namespace KirbySiebenmann

variable {V : Type*} [Fintype V]

/-- The cubical coordinates of a point with given barycentric coordinates. -/
def cubical (b : V → ℝ) (v : V) : ℝ := ∑ w, min (b v) (b w)

variable {b b' y : V → ℝ} {v : V}

/-- Points are determined by their cubical coordinates. -/
theorem cubical_injOn : Set.InjOn (cubical (V := V)) {b | 0 ≤ b} := by
  classical
  have key : ∀ b b' : V → ℝ, ∀ v, b v < b' v →
      (∀ w, b w ≠ b' w → b v ≤ b w ∧ b v ≤ b' w) → cubical b v < cubical b' v := by
    intro b b' v hv h
    refine sum_lt_sum (fun w _ => ?_) ⟨v, mem_univ v, by simpa⟩
    by_cases hw : b w = b' w
    · exact hw ▸ min_le_min_right _ hv.le
    · exact (min_le_left _ _).trans (le_min hv.le (h w hw).2)
  intro b _ b' _ h
  by_contra hne
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.1 hne
  obtain ⟨v, hv, hmin⟩ := exists_min_image (univ.filter fun v => b v ≠ b' v)
    (fun v => min (b v) (b' v)) ⟨v₀, by simpa using hv₀⟩
  have hv : b v ≠ b' v := by simpa using hv
  have hmin : ∀ w, b w ≠ b' w → min (b v) (b' v) ≤ b w ∧ min (b v) (b' v) ≤ b' w := fun w hw =>
    le_min_iff.1 (hmin w (by simpa using hw))
  rcases lt_or_gt_of_ne hv with hlt | hlt
  · rw [min_eq_left hlt.le] at hmin
    exact (key b b' v hlt hmin).ne (congrFun h v)
  · rw [min_eq_right hlt.le] at hmin
    exact (key b' b v hlt fun w hw => (hmin w hw.symm).symm).ne (congrFun h v).symm

/-- Every point of the orthant has these cubical coordinates for some barycentric ones, with the
same zeros. -/
theorem exists_cubical_eq (hy : 0 ≤ y) :
    ∃ b : V → ℝ, 0 ≤ b ∧ cubical b = y ∧ ∀ v, b v = 0 ↔ y v = 0 := by
  classical
  induction h : (univ.filter fun v => y v ≠ 0).card using Nat.strong_induction_on
    generalizing y with
  | _ n ih =>
  by_cases hne : (univ.filter fun v => y v ≠ 0).Nonempty
  · set S := univ.filter fun v => y v ≠ 0 with hS
    have hmem : ∀ v, v ∈ S ↔ y v ≠ 0 := by simp [hS]
    obtain ⟨u, hu, hmin⟩ := exists_min_image S y hne
    have hu0 : 0 < y u := (hy u).lt_of_ne ((hmem u).1 hu).symm
    have hc : (0 : ℝ) < S.card := by exact_mod_cast card_pos.2 hne
    let y' : V → ℝ := fun v => if v ∈ S then y v - y u else 0
    have hy' : 0 ≤ y' := fun v => by
      by_cases hv : v ∈ S
      · simpa [y', hv] using hmin v hv
      · simp [y', hv]
    have hcard : (univ.filter fun v => y' v ≠ 0).card < n := by
      rw [← h]
      refine card_lt_card ((ssubset_iff_of_subset fun v hv => ?_).2 ⟨u, hu, by simp [y', hu]⟩)
      by_contra hvS
      simp [y', hvS] at hv
    obtain ⟨b, hb, hby, hb0⟩ := ih _ hcard hy' rfl
    have hbS : ∀ v ∉ S, b v = 0 := fun v hv => (hb0 v).2 (by simp [y', hv])
    refine ⟨fun v => if v ∈ S then b v + y u / S.card else 0, fun v => ?_, funext fun v => ?_,
      fun v => ?_⟩
    · dsimp only
      split_ifs
      exacts [add_nonneg (hb v) (div_nonneg hu0.le hc.le), le_rfl]
    · by_cases hv : v ∈ S
      · have h1 : ∀ w, min (b v + y u / S.card) (if w ∈ S then b w + y u / S.card else 0) =
            min (b v) (b w) + if w ∈ S then y u / S.card else 0 := fun w => by
          by_cases hw : w ∈ S
          · simp [hw, min_add_add_right]
          · have h0 : (0 : ℝ) ≤ b v := hb v
            rw [if_neg hw, if_neg hw, hbS w hw, min_eq_right h0, add_zero]
            exact min_eq_right (add_nonneg h0 (div_nonneg hu0.le hc.le))
        have h2 := congrFun hby v
        simp only [cubical, y', if_pos hv] at h2 ⊢
        rw [sum_congr rfl fun w _ => h1 w, sum_add_distrib, h2, sum_ite_mem, univ_inter, sum_const,
          nsmul_eq_mul, mul_div_cancel₀ _ hc.ne']
        exact sub_add_cancel _ _
      · have h1 : ∀ w, min (0 : ℝ) (if w ∈ S then b w + y u / S.card else 0) = 0 := fun w => by
          split_ifs
          exacts [min_eq_left (add_nonneg (hb w) (div_nonneg hu0.le hc.le)), min_self 0]
        have h2 : y v = 0 := not_not.1 fun h => hv ((hmem v).2 h)
        simp only [cubical, if_neg hv, h1, sum_const_zero, h2]
    · dsimp only
      by_cases hv : v ∈ S
      · rw [if_pos hv]
        exact iff_of_false (add_pos_of_nonneg_of_pos (hb v) (div_pos hu0 hc)).ne' ((hmem v).1 hv)
      · rw [if_neg hv]
        exact iff_of_true rfl (not_not.1 fun h => hv ((hmem v).2 h))
  · have h0 : y = 0 := funext fun v => not_not.1 fun hv => hne ⟨v, by simpa using hv⟩
    exact ⟨0, le_rfl, by simp [h0, cubical, funext_iff], by simp [h0]⟩

/-- The largest cubical coordinate is the sum of the barycentric ones. -/
theorem cubical_eq_sum (h : ∀ w, b w ≤ b v) : cubical b v = ∑ w, b w :=
  sum_congr rfl fun w _ => min_eq_right (h w)

theorem cubical_le_sum : cubical b v ≤ ∑ w, b w := sum_le_sum fun _ _ => min_le_right _ _

end KirbySiebenmann
