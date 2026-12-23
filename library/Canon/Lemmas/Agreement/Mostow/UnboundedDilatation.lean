/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Agreement.Mostow.QuasiConformal
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A map of the line with finite and unbounded dilatation

The increasing piecewise linear map `x ↦ x + ∑ k · k! · (x - k)⁺`, the sum over the natural
numbers, has slope `(k + 1)!` between `k` and `k + 1`. Its linear dilatation is finite at every
point and at least `k + 1` at `k`, so it is not quasi-conformal: finite dilatation at each point
does not give quasi-conformality.

## Main results

* `RefAgreement.Mostow.exists_finite_linearDilatation_not_isQuasiConformal`
-/

open scoped ENNReal Topology
open Filter Finset

namespace RefAgreement.Mostow

/-- The finite sum that the map is below the integer `N`. -/
noncomputable def cornerSum (N : ℕ) (x : ℝ) : ℝ :=
  x + ∑ k ∈ range N, (k * k.factorial : ℝ) * max 0 (x - k)

/-- Further terms do not count. -/
theorem cornerSum_eq {N M : ℕ} {x : ℝ} (hN : x ≤ N) (hM : N ≤ M) :
    cornerSum M x = cornerSum N x := by
  unfold cornerSum
  rw [← sum_range_add_sum_Ico _ hM, add_right_inj]
  refine add_eq_left.2 (sum_eq_zero fun k hk => ?_)
  rw [max_eq_left, mul_zero]
  exact sub_nonpos.2 (hN.trans (Nat.cast_le.2 (mem_Ico.1 hk).1))

/-- The map. -/
noncomputable def cornerMap (x : ℝ) : ℝ :=
  cornerSum ⌈x⌉₊ x

/-- The map below an integer. -/
theorem cornerMap_eq {N : ℕ} {x : ℝ} (h : x ≤ N) : cornerMap x = cornerSum N x :=
  (cornerSum_eq (Nat.le_ceil x) (Nat.ceil_le.2 h)).symm

/-- Its increments are at least those of the identity. -/
theorem sub_le_cornerSum_sub (N : ℕ) {x y : ℝ} (h : x ≤ y) :
    y - x ≤ cornerSum N y - cornerSum N x := by
  have := sum_le_sum fun k (_ : k ∈ range N) => mul_le_mul_of_nonneg_left
    (max_le_max (le_refl (0 : ℝ)) (sub_le_sub_right h (k : ℝ)))
    (by positivity : (0 : ℝ) ≤ k * k.factorial)
  simp only [cornerSum]
  linarith

/-- Below an integer its increments are at most a multiple of those of the identity. -/
theorem cornerSum_sub_le (N : ℕ) {x y : ℝ} (h : x ≤ y) : cornerSum N y - cornerSum N x ≤
    (1 + ∑ k ∈ range N, (k * k.factorial : ℝ)) * (y - x) := by
  have h' : ∀ k ∈ range N, (k * k.factorial : ℝ) * max 0 (y - k) -
      (k * k.factorial : ℝ) * max 0 (x - k) ≤ (k * k.factorial : ℝ) * (y - x) := fun k _ => by
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases max_cases 0 (y - (k : ℝ)) with ⟨e, he⟩ | ⟨e, he⟩ <;>
      rcases max_cases 0 (x - (k : ℝ)) with ⟨e', he'⟩ | ⟨e', he'⟩ <;> rw [e, e'] <;> linarith
  have := sum_le_sum h'
  rw [sum_sub_distrib, ← sum_mul] at this
  simp only [cornerSum]
  linarith

/-- The map increases. -/
theorem strictMono_cornerMap : StrictMono cornerMap := fun x y h => by
  rw [cornerMap_eq (h.le.trans (Nat.le_ceil y)), cornerMap]
  linarith [sub_le_cornerSum_sub ⌈y⌉₊ h.le]

/-- The map is continuous. -/
theorem continuous_cornerMap : Continuous cornerMap := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt p
  refine (show Continuous (cornerSum N) by unfold cornerSum; fun_prop).continuousAt.congr ?_
  filter_upwards [eventually_lt_nhds hN] with x hx
  exact (cornerMap_eq hx.le).symm

/-- The map is onto. -/
theorem surjective_cornerMap : Function.Surjective cornerMap := by
  have h0 : ∀ x ≤ (0 : ℝ), cornerMap x = x := fun x hx => by
    rw [cornerMap_eq (N := 0) (by simpa using hx)]
    simp [cornerSum]
  refine continuous_cornerMap.surjective (tendsto_atTop_mono' _ ?_ tendsto_id)
    (tendsto_id.congr' ?_)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have h := sub_le_cornerSum_sub ⌈x⌉₊ hx
    rw [← cornerMap_eq (Nat.cast_nonneg _), h0 0 le_rfl, sub_zero, sub_zero] at h
    exact h
  · filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    exact (h0 x hx).symm

/-- The sphere of a positive radius on the line. -/
theorem sphere_eq_pair {p t : ℝ} (ht : 0 ≤ t) : Metric.sphere p t = {p - t, p + t} := by
  ext q
  simp only [Metric.mem_sphere, Real.dist_eq, abs_eq ht, Set.mem_insert_iff,
    Set.mem_singleton_iff, sub_eq_iff_eq_add', ← sub_eq_add_neg, or_comm]

/-- The slopes sum to factorials. -/
theorem one_add_sum_mul_factorial (n : ℕ) :
    1 + ∑ k ∈ range n, (k * k.factorial : ℝ) = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc, ih, Nat.factorial_succ]
    push_cast
    ring

/-- Below an integer the map is affine between consecutive integers. -/
theorem cornerSum_add (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    cornerSum (n + 1) (n + t) - cornerSum (n + 1) n = (n + 1).factorial * t := by
  rw [← one_add_sum_mul_factorial]
  simp only [cornerSum]
  rw [add_sub_add_comm, ← sum_sub_distrib, add_sub_cancel_left, add_mul, one_mul, sum_mul,
    add_right_inj]
  refine sum_congr rfl fun k hk => ?_
  have hk' : (k : ℝ) ≤ n := Nat.cast_le.2 (Nat.lt_succ_iff.1 (mem_range.1 hk))
  rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

/-- **Finite dilatation at every point is less than quasi-conformality**: a homeomorphism of the
line whose linear dilatation is finite everywhere and unbounded. -/
theorem exists_finite_linearDilatation_not_isQuasiConformal :
    ∃ f : ℝ ≃ₜ ℝ, (∀ p, linearDilatation f p ≠ ⊤) ∧ ¬ IsQuasiConformal f := by
  let f : ℝ ≃ₜ ℝ :=
    (StrictMono.orderIsoOfSurjective _ strictMono_cornerMap surjective_cornerMap).toHomeomorph
  have hdisp : ∀ x y : ℝ, x ≤ y → ∀ N : ℕ, y ≤ N →
      edist (f x) (f y) = ENNReal.ofReal (cornerSum N y - cornerSum N x) := fun x y h N hN => by
    change edist (cornerMap x) (cornerMap y) = _
    rw [cornerMap_eq hN, cornerMap_eq (h.trans hN), edist_dist, Real.dist_eq, abs_sub_comm,
      abs_of_nonneg]
    linarith [sub_le_cornerSum_sub N h]
  refine ⟨f, fun p => ?_, ?_⟩
  · set N := ⌈p⌉₊ + 1
    set B : ℝ := 1 + ∑ k ∈ range N, (k * k.factorial : ℝ)
    have hB : 1 ≤ B := le_add_of_nonneg_right (sum_nonneg fun k _ => by positivity)
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B)) (limsup_le_of_le (h := ?_))
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ⟨ht, ht1⟩
    have hp : p + t ≤ N := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith [Nat.le_ceil p]
    have hlo : ∀ x y : ℝ, x ≤ y → y ≤ N → y - x = t →
        ENNReal.ofReal t ≤ edist (f x) (f y) ∧ edist (f x) (f y) ≤ ENNReal.ofReal (B * t) := by
      intro x y h hy hxy
      rw [hdisp x y h N hy, ← hxy]
      exact ⟨ENNReal.ofReal_le_ofReal (sub_le_cornerSum_sub N h),
        ENNReal.ofReal_le_ofReal (cornerSum_sub_le N h)⟩
    have h₁ := hlo (p - t) p (by linarith) (by linarith) (by ring)
    have h₂ := hlo p (p + t) (by linarith) hp (by ring)
    rw [edist_comm (f (p - t))] at h₁
    rw [sphere_eq_pair ht.le, iSup_pair, iInf_pair]
    refine (ENNReal.div_le_div (sup_le h₁.2 h₂.2) (le_inf h₁.1 h₂.1)).trans ?_
    rw [← ENNReal.ofReal_div_of_pos ht, mul_div_assoc, div_self ht.ne', mul_one]
  · rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max C 0)
    have hle : ((n + 1 : ℕ) : ℝ≥0∞) ≤ linearDilatation f n := by
      refine le_limsup_of_frequently_le (Eventually.frequently ?_)
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ⟨ht, ht1⟩
      rw [sphere_eq_pair ht.le, iSup_pair, iInf_pair]
      refine le_trans ?_ (ENNReal.div_le_div le_sup_right inf_le_left)
      rw [edist_comm (f n) (f (n - t)),
        hdisp n (n + t) (by linarith) (n + 1) (by push_cast; linarith),
        cornerSum_add n ht.le, hdisp (n - t) n (by linarith) n le_rfl]
      have hu := cornerSum_sub_le n (show (n : ℝ) - t ≤ n by linarith)
      rw [one_add_sum_mul_factorial, sub_sub_cancel] at hu
      refine le_trans ?_ (ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal hu) _)
      rw [← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_natCast,
        Nat.factorial_succ, Nat.cast_mul, mul_assoc, mul_div_assoc,
        div_self (by positivity), mul_one]
    have h1 := hle.trans (hC n)
    rw [ENNReal.natCast_le_ofReal (Nat.succ_ne_zero n), Nat.cast_succ] at h1
    linarith [le_max_left C 0]

end RefAgreement.Mostow
