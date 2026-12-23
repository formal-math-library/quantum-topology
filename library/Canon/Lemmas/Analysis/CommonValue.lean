/-
A common value of two functions with the same limit at the end of an interval.
-/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Algebra.Ring.Real

/-!
# A common value of two functions with the same limit

Two continuous real functions on intervals `(0, δ)` and `(0, δ')` whose values stay on one side
of a number `ℓ` and tend to `ℓ` at `0` take a common value: by the intermediate value theorem
each of them takes every value between `ℓ` and any one of its values.

## Main results

* `exists_eq_of_tendsto_nhdsGT_zero`: the case of positive functions that tend to `0`.
* `exists_eq_of_tendsto_nhdsGT_one`: the case of functions below `1` that tend to `1`.
-/

open Set Filter
open scoped Topology

/-- Two positive continuous functions on `(0, δ)` and `(0, δ')` that tend to `0` at `0` take a
common value. -/
theorem exists_eq_of_tendsto_nhdsGT_zero {κ κ' : ℝ → ℝ} {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ')
    (hκ : ContinuousOn κ (Ioo 0 δ)) (hκ' : ContinuousOn κ' (Ioo 0 δ'))
    (hpos : ∀ u ∈ Ioo (0 : ℝ) δ, 0 < κ u) (hpos' : ∀ u ∈ Ioo (0 : ℝ) δ', 0 < κ' u)
    (ht : Tendsto κ (𝓝[>] 0) (𝓝 0)) (ht' : Tendsto κ' (𝓝[>] 0) (𝓝 0)) :
    ∃ u ∈ Ioo (0 : ℝ) δ, ∃ u' ∈ Ioo (0 : ℝ) δ', κ u = κ' u' := by
  -- a positive number below the value at the midpoint is a value
  have key : ∀ {f : ℝ → ℝ} {a : ℝ}, 0 < a → ContinuousOn f (Ioo 0 a) →
      Tendsto f (𝓝[>] 0) (𝓝 0) → ∀ x, 0 < x → x ≤ f (a / 2) → ∃ u ∈ Ioo (0 : ℝ) a, f u = x := by
    intro f a ha hf hft x hx hxle
    have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), f u < x ∧ u ∈ Ioo (0 : ℝ) (a / 2) :=
      (hft.eventually (gt_mem_nhds hx)).and (Ioo_mem_nhdsGT (half_pos ha))
    obtain ⟨u₁, hu₁x, hu₁⟩ := hev.exists
    have hsub : Icc u₁ (a / 2) ⊆ Ioo 0 a := fun t ht =>
      ⟨lt_of_lt_of_le hu₁.1 ht.1, lt_of_le_of_lt ht.2 (half_lt_self ha)⟩
    obtain ⟨u, hu, hux⟩ := intermediate_value_Icc hu₁.2.le (hf.mono hsub) ⟨hu₁x.le, hxle⟩
    exact ⟨u, hsub hu, hux⟩
  have hmid : δ / 2 ∈ Ioo (0 : ℝ) δ := ⟨half_pos hδ, half_lt_self hδ⟩
  have hmid' : δ' / 2 ∈ Ioo (0 : ℝ) δ' := ⟨half_pos hδ', half_lt_self hδ'⟩
  rcases le_total (κ (δ / 2)) (κ' (δ' / 2)) with h | h
  · obtain ⟨u', hu', hx⟩ := key hδ' hκ' ht' (κ (δ / 2)) (hpos _ hmid) h
    exact ⟨δ / 2, hmid, u', hu', hx.symm⟩
  · obtain ⟨u, hu, hx⟩ := key hδ hκ ht (κ' (δ' / 2)) (hpos' _ hmid') h
    exact ⟨u, hu, δ' / 2, hmid', hx⟩

/-- Two continuous functions on `(0, δ)` and `(0, δ')` with values below `1` that tend to `1` at
`0` take a common value. -/
theorem exists_eq_of_tendsto_nhdsGT_one {k k' : ℝ → ℝ} {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ')
    (hk : ContinuousOn k (Ioo 0 δ)) (hk' : ContinuousOn k' (Ioo 0 δ'))
    (hlt : ∀ u ∈ Ioo (0 : ℝ) δ, k u < 1) (hlt' : ∀ u ∈ Ioo (0 : ℝ) δ', k' u < 1)
    (ht : Tendsto k (𝓝[>] 0) (𝓝 1)) (ht' : Tendsto k' (𝓝[>] 0) (𝓝 1)) :
    ∃ u ∈ Ioo (0 : ℝ) δ, ∃ u' ∈ Ioo (0 : ℝ) δ', k u = k' u' := by
  have h0 : ∀ {f : ℝ → ℝ}, Tendsto f (𝓝[>] 0) (𝓝 1) →
      Tendsto (fun u => 1 - f u) (𝓝[>] 0) (𝓝 0) := by
    intro f hf
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hf
    rwa [sub_self] at h
  obtain ⟨u, hu, u', hu', h⟩ := exists_eq_of_tendsto_nhdsGT_zero hδ hδ'
    (continuousOn_const.sub hk) (continuousOn_const.sub hk')
    (fun u hu => sub_pos.2 (hlt u hu)) (fun u hu => sub_pos.2 (hlt' u hu)) (h0 ht) (h0 ht')
  have h' : 1 - k u = 1 - k' u' := h
  exact ⟨u, hu, u', hu', by linarith⟩
