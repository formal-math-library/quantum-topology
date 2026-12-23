/-
Quaternions that carry the imaginary units along a homotopy.
-/
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.Quaternion
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Carrying imaginary units along a homotopy

For two quaternions `a` and `b` with square `-1` that are not opposite, `(1 - b a) / 2` is not zero
and carries `a` to `b`.  Along a homotopy of such quaternions over a paracompact space the products
of these, at times so close that no two consecutive units are opposite, carry the first field to
the last one, and they are `1` where the homotopy stands still.

## Main results

* `FloerAnalysis.exists_transporter_of_homotopy`: the field of quaternions.
-/

open scoped Topology Quaternion
open Set Filter

noncomputable section

namespace FloerAnalysis

variable {Y : Type*} [TopologicalSpace Y] {U : ℝ × Y → ℍ[ℝ]}

/-- There are times so close that the units at them are not opposite, locally uniformly. -/
private theorem exists_step [NormalSpace Y] [ParacompactSpace Y] (hU : Continuous U)
    (hU2 : ∀ p, U p * U p = -1) : ∃ δ : C(Y, ℝ), ∀ y, 0 < δ y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ r, |r - s| ≤ δ y → 1 - U (r, y) * U (s, y) ≠ 0 := by
  refine exists_continuous_forall_mem_convex_of_local_const
    (t := fun y => {d : ℝ | 0 < d ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ r, |r - s| ≤ d →
      1 - U (r, y) * U (s, y) ≠ 0}) (fun y => ?_) fun y => ?_
  · refine OrdConnected.convex ⟨fun a ha b hb c hc => ⟨ha.1.trans_le hc.1, fun s hs r hr =>
      hb.2 s hs r (hr.trans hc.2)⟩⟩
  · have ho : IsOpen {p : (ℝ × ℝ) × Y | 1 - U (p.1.2, p.2) * U (p.1.1, p.2) ≠ 0} :=
      isOpen_ne.preimage (by fun_prop)
    obtain ⟨A, B, hA, hB, hKA, hyB, hAB⟩ := generalized_tube_lemma
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image (f := fun s => (s, s)) (by fun_prop))
      (isCompact_singleton (x := y)) ho (by
        rintro ⟨_, z⟩ ⟨⟨s, -, rfl⟩, -⟩
        show (1 : ℍ[ℝ]) - U (s, z) * U (s, z) ≠ 0
        rw [hU2, sub_neg_eq_add, ← two_smul ℝ (1 : ℍ[ℝ])]
        exact smul_ne_zero two_ne_zero one_ne_zero)
    obtain ⟨d, hd, hdA⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
      (f := fun s => (s, s)) (by fun_prop)).exists_thickening_subset_open hA hKA
    refine ⟨d / 2, ?_⟩
    filter_upwards [hB.mem_nhds (hyB rfl)] with z hz
    refine ⟨half_pos hd, fun s hs r hr => hAB (mk_mem_prod (hdA ?_) hz : ((s, r), z) ∈ A ×ˢ B)⟩
    refine Metric.mem_thickening_iff.2 ⟨(s, s), mem_image_of_mem _ hs, ?_⟩
    rw [Prod.dist_eq, dist_self, Real.dist_eq]
    exact max_lt hd (hr.trans_lt (half_lt_self hd))

/-- **Carrying imaginary units along a homotopy.** There is a continuous field of quaternions
without zeros that carries the units at the time `0` to those at the time `1` and is `1` where the
units do not move. -/
theorem exists_transporter_of_homotopy [NormalSpace Y] [ParacompactSpace Y] (hU : Continuous U)
    (hU2 : ∀ p, U p * U p = -1) : ∃ f : Y → ℍ[ℝ], Continuous f ∧ (∀ y, f y ≠ 0) ∧
      (∀ y, f y * U (0, y) = U (1, y) * f y) ∧ ∀ y, (∀ t, U (t, y) = U (0, y)) → f y = 1 := by
  obtain ⟨δ, hδ⟩ := exists_step hU hU2
  set s : ℕ → Y → ℝ := fun k y => min 1 (k * δ y) with hs
  have hsc : ∀ k, Continuous (s k) := fun k => by fun_prop
  have hsI : ∀ k y, s k y ∈ Icc (0 : ℝ) 1 := fun k y =>
    ⟨le_min zero_le_one (mul_nonneg k.cast_nonneg (hδ y).1.le), min_le_left _ _⟩
  have hsd : ∀ k y, |s (k + 1) y - s k y| ≤ δ y := fun k y => by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, ← sub_mul, Nat.cast_add_one, add_sub_cancel_left, one_mul,
      abs_of_pos (hδ y).1]
    exact max_le (hδ y).1.le le_rfl
  set q : ℕ → Y → ℍ[ℝ] := fun k y =>
    (2 : ℝ)⁻¹ • (1 - U (s (k + 1) y, y) * U (s k y, y)) with hq
  have hq1 : ∀ k y, U (s (k + 1) y, y) = U (s k y, y) → q k y = 1 := fun k y h => by
    simp only [hq]
    rw [h, hU2, sub_neg_eq_add, ← two_smul ℝ (1 : ℍ[ℝ]), smul_smul, inv_mul_cancel₀ two_ne_zero,
      one_smul]
  let f : ℕ → Y → ℍ[ℝ] := fun n => n.rec (fun _ => 1) fun k g y => q k y * g y
  have hf : ∀ k y, f (k + 1) y = q k y * f k y := fun _ _ => rfl
  have hqc : ∀ k, Continuous (q k) := fun k => by fun_prop
  have hfc : ∀ k, Continuous (f k) := fun k => by
    induction k with
    | zero => exact continuous_const
    | succ k ih => exact (hqc k).mul ih
  have hf0 : ∀ k y, f k y ≠ 0 := fun k y => by
    induction k with
    | zero => exact one_ne_zero
    | succ k ih =>
      exact mul_ne_zero (smul_ne_zero (inv_ne_zero two_ne_zero)
        ((hδ y).2 _ (hsI k y) _ (hsd k y))) ih
  have hfU : ∀ k y, f k y * U (0, y) = U (s k y, y) * f k y := fun k y => by
    induction k with
    | zero =>
      show 1 * U (0, y) = U (min 1 ((0 : ℕ) * δ y), y) * 1
      rw [one_mul, mul_one, Nat.cast_zero, zero_mul, min_eq_right zero_le_one]
    | succ k ih =>
      have h : q k y * U (s k y, y) = U (s (k + 1) y, y) * q k y := by
        simp only [hq, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, mul_assoc, hU2]
        rw [← mul_assoc (U (s (k + 1) y, y)), hU2]
        simp [add_comm]
      rw [hf, mul_assoc, ih, ← mul_assoc, h, mul_assoc]
  have hstat : ∀ (n k : ℕ) y, 1 ≤ n * δ y → f (n + k) y = f n y := fun n k y h => by
    induction k with
    | zero => rfl
    | succ k ih =>
      have h1 : ∀ m : ℕ, n ≤ m → s m y = 1 := fun m hm => min_eq_left
        (h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hm) (hδ y).1.le))
      rw [← add_assoc, hf, hq1, one_mul, ih]
      rw [h1 _ (by omega), h1 _ (by omega)]
  have hceil : ∀ y, 1 ≤ ⌈(δ y)⁻¹⌉₊ * δ y := fun y =>
    (inv_le_iff_one_le_mul₀ (hδ y).1).1 (Nat.le_ceil _)
  have heq : ∀ (n : ℕ) y, 1 ≤ n * δ y → f ⌈(δ y)⁻¹⌉₊ y = f n y := fun n y h => by
    rw [← hstat _ n y (hceil y), add_comm, hstat n _ y h]
  refine ⟨fun y => f ⌈(δ y)⁻¹⌉₊ y, continuous_iff_continuousAt.2 fun y => ?_, fun y => hf0 _ y,
    fun y => ?_, fun y h => ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_gt (δ y)⁻¹
    refine (hfc n).continuousAt.congr ?_
    filter_upwards [(continuous_const.mul δ.continuous).continuousAt.eventually
      (lt_mem_nhds ((inv_lt_iff_one_lt_mul₀ (hδ y).1).1 hn))] with z hz
    exact (heq n z hz.le).symm
  · rw [hfU]
    simp only [hs]
    rw [min_eq_left (hceil y)]
  · have h1 : ∀ k, f k y = 1 := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [hf, ih, mul_one, hq1 _ _ (by rw [h, h (s k y)])]
    exact h1 _

end FloerAnalysis
