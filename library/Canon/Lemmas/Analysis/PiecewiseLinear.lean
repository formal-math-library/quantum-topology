/-
Piecewise linear maps of a segment that carry one increasing list of nodes to another.
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Piecewise linear interpolation between two lists of nodes

For nodes `x 0, …, x n` and values `y 0, …, y n` the map `PiecewiseLinear.interp n x y` is affine
between neighbouring nodes, takes the value `y j` at `x j` and is constant outside the nodes.  For
increasing nodes and values it is inverse, between the outermost nodes, to the map with nodes
and values exchanged, and it depends continuously on the nodes and values.

## Main results

* `PiecewiseLinear.interp_node`, `PiecewiseLinear.interp_mem`: the values.
* `PiecewiseLinear.interp_interp`: the inverse.
* `PiecewiseLinear.interp_lt_interp`: increasing nodes and values give an increasing map.
* `PiecewiseLinear.continuousAt_interp`: continuity in all the variables.
-/

noncomputable section

open Set Finset

namespace PiecewiseLinear

/-- The position of `θ` in the segment from `a` to `b`, cut off to `[0, 1]`. -/
def ratio (a b θ : ℝ) : ℝ := max 0 (min 1 ((θ - a) / (b - a)))

/-- The map with values `y j` at the nodes `x j`, `j ≤ n`, affine between them. -/
def interp (n : ℕ) (x y : ℕ → ℝ) (θ : ℝ) : ℝ :=
  y 0 + ∑ i ∈ range n, (y (i + 1) - y i) * ratio (x i) (x (i + 1)) θ

variable {n : ℕ} {x y : ℕ → ℝ}

theorem ratio_nonneg (a b θ : ℝ) : 0 ≤ ratio a b θ := le_max_left _ _

theorem ratio_le_one (a b θ : ℝ) : ratio a b θ ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem ratio_of_le {a b θ : ℝ} (hab : a < b) (h : θ ≤ a) : ratio a b θ = 0 :=
  max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by linarith)))

theorem ratio_of_ge {a b θ : ℝ} (hab : a < b) (h : b ≤ θ) : ratio a b θ = 1 := by
  rw [ratio, min_eq_left ((one_le_div (sub_pos.2 hab)).2 (by linarith)), max_eq_right zero_le_one]

theorem ratio_of_mem {a b θ : ℝ} (hab : a < b) (h : θ ∈ Set.Icc a b) :
    ratio a b θ = (θ - a) / (b - a) := by
  have h1 : (θ - a) / (b - a) ≤ 1 := (div_le_one (sub_pos.2 hab)).2 (by linarith [h.2])
  rw [ratio, min_eq_right h1, max_eq_right (div_nonneg (by linarith [h.1]) (by linarith))]

theorem ratio_monotone {a b : ℝ} (hab : a ≤ b) : Monotone (ratio a b) := fun θ θ' h =>
  max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith) (by linarith)))

/-- Between two neighbouring nodes the map is affine. -/
theorem interp_of_mem (hx : StrictMonoOn x (Set.Iic n)) {j : ℕ} (hj : j < n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (x j) (x (j + 1))) :
    interp n x y θ = y j + (y (j + 1) - y j) * ((θ - x j) / (x (j + 1) - x j)) := by
  have hlt : ∀ i, i < n → x i < x (i + 1) := fun i hi =>
    hx (Set.mem_Iic.2 hi.le) (Set.mem_Iic.2 hi) i.lt_succ_self
  have hle : ∀ i k, i ≤ k → k ≤ n → x i ≤ x k := fun i k h hk =>
    hx.monotoneOn (Set.mem_Iic.2 (h.trans hk)) (Set.mem_Iic.2 hk) h
  rw [interp, ← sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hj), sum_range_succ,
    sum_eq_zero (s := Finset.Ico (j + 1) n), add_zero,
    sum_congr rfl (g := fun i => y (i + 1) - y i) (s₁ := range j) (fun i hi => ?_),
    sum_range_sub, ratio_of_mem (hlt j hj) hθ]
  · ring
  · rw [Finset.mem_range] at hi
    rw [ratio_of_ge (hlt i (hi.trans hj)) ((hle (i + 1) j hi hj.le).trans hθ.1), mul_one]
  · intro i hi
    rw [Finset.mem_Ico] at hi
    rw [ratio_of_le (hlt i hi.2) (hθ.2.trans (hle (j + 1) i hi.1 hi.2.le)), mul_zero]

/-- A point between the outermost nodes lies between two neighbouring ones. -/
theorem exists_segment (hn : 0 < n) {θ : ℝ} (h : θ ∈ Set.Icc (x 0) (x n)) :
    ∃ j < n, θ ∈ Set.Icc (x j) (x (j + 1)) := by
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m ih =>
    rcases le_or_gt (x m) θ with hm | hm
    · exact ⟨m, m.lt_succ_self, hm, h.2⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm0
      · exact absurd h.1 (not_le.2 hm)
      · obtain ⟨j, hj, hjθ⟩ := ih hm0 ⟨h.1, hm.le⟩
        exact ⟨j, hj.trans m.lt_succ_self, hjθ⟩

/-- The value at a node. -/
theorem interp_node (hx : StrictMonoOn x (Set.Iic n)) {j : ℕ} (hj : j ≤ n) :
    interp n x y (x j) = y j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : j = 0 := by omega
    simp [interp]
  rcases hj.lt_or_eq with h | rfl
  · rw [interp_of_mem hx h ⟨le_rfl, (hx (Set.mem_Iic.2 h.le) (Set.mem_Iic.2 h)
      j.lt_succ_self).le⟩, sub_self, zero_div, mul_zero, add_zero]
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have h := hx (Set.mem_Iic.2 k.le_succ) (Set.mem_Iic.2 le_rfl) k.lt_succ_self
    rw [interp_of_mem hx k.lt_succ_self ⟨h.le, le_rfl⟩, div_self (sub_pos.2 h).ne']
    ring

/-- Monotone values give a monotone map. -/
theorem interp_monotone (hx : StrictMonoOn x (Set.Iic n)) (hy : MonotoneOn y (Set.Iic n)) :
    Monotone (interp n x y) := fun θ θ' h => by
  refine add_le_add le_rfl (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ ?_)
  · rw [Finset.mem_range] at hi
    exact ratio_monotone (hx (Set.mem_Iic.2 hi.le) (Set.mem_Iic.2 hi) i.lt_succ_self).le h
  · rw [Finset.mem_range] at hi
    exact sub_nonneg.2 (hy (Set.mem_Iic.2 hi.le) (Set.mem_Iic.2 hi) i.le_succ)

/-- The values lie between the outermost values. -/
theorem interp_mem (hy : MonotoneOn y (Set.Iic n)) (θ : ℝ) :
    interp n x y θ ∈ Set.Icc (y 0) (y n) := by
  have h : ∀ i ∈ range n, 0 ≤ y (i + 1) - y i := fun i hi => by
    rw [Finset.mem_range] at hi
    exact sub_nonneg.2 (hy (Set.mem_Iic.2 hi.le) (Set.mem_Iic.2 hi) i.le_succ)
  refine ⟨le_add_of_nonneg_right (sum_nonneg fun i hi =>
    mul_nonneg (h i hi) (ratio_nonneg _ _ _)), ?_⟩
  calc interp n x y θ ≤ y 0 + ∑ i ∈ range n, (y (i + 1) - y i) :=
        add_le_add le_rfl (sum_le_sum fun i hi => mul_le_of_le_one_right (h i hi)
          (ratio_le_one _ _ _))
    _ = y n := by rw [sum_range_sub]; ring

/-- Between the outermost nodes, exchanging nodes and values gives the inverse map. -/
theorem interp_interp (hx : StrictMonoOn x (Set.Iic n)) (hy : StrictMonoOn y (Set.Iic n))
    {θ : ℝ} (hθ : θ ∈ Set.Icc (x 0) (x n)) : interp n y x (interp n x y θ) = θ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [interp] using le_antisymm hθ.1 hθ.2
  obtain ⟨j, hj, hjθ⟩ := exists_segment hn hθ
  have hdx : 0 < x (j + 1) - x j :=
    sub_pos.2 (hx (Set.mem_Iic.2 hj.le) (Set.mem_Iic.2 hj) j.lt_succ_self)
  have hdy : 0 < y (j + 1) - y j :=
    sub_pos.2 (hy (Set.mem_Iic.2 hj.le) (Set.mem_Iic.2 hj) j.lt_succ_self)
  set t := (θ - x j) / (x (j + 1) - x j) with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith [hjθ.1]) hdx.le
  have ht1 : t ≤ 1 := (div_le_one hdx).2 (by linarith [hjθ.2])
  rw [interp_of_mem (y := y) hx hj hjθ, ← ht, interp_of_mem (y := x) hy hj
    ⟨le_add_of_nonneg_right (mul_nonneg hdy.le ht0), by nlinarith⟩]
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hdy.ne', ht, mul_div_cancel₀ _ hdx.ne']
  ring

/-- Increasing nodes and values give a map increasing between the outermost nodes. -/
theorem interp_lt_interp (hx : StrictMonoOn x (Set.Iic n)) (hy : StrictMonoOn y (Set.Iic n))
    {θ θ' : ℝ} (hθ : θ ∈ Set.Icc (x 0) (x n)) (hθ' : θ' ∈ Set.Icc (x 0) (x n)) (h : θ < θ') :
    interp n x y θ < interp n x y θ' :=
  (interp_monotone hx hy.monotoneOn h.le).lt_of_ne fun e => h.ne (by
    rw [← interp_interp hx hy hθ, e, interp_interp hx hy hθ'])

/-- The same nodes and values give the identity between the outermost nodes. -/
theorem interp_self (hx : StrictMonoOn x (Set.Iic n)) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (x 0) (x n)) : interp n x x θ = θ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [interp] using le_antisymm hθ.1 hθ.2
  obtain ⟨j, hj, hjθ⟩ := exists_segment hn hθ
  have hdx : 0 < x (j + 1) - x j :=
    sub_pos.2 (hx (Set.mem_Iic.2 hj.le) (Set.mem_Iic.2 hj) j.lt_succ_self)
  rw [interp_of_mem hx hj hjθ, mul_div_cancel₀ _ hdx.ne']
  ring

/-- The map is continuous in its nodes, its values and its variable together. -/
theorem continuousAt_interp {T : Type*} [TopologicalSpace T] {X Y : T → ℕ → ℝ} {θ : T → ℝ}
    {t : T} (hX : ∀ i ≤ n, ContinuousAt (fun s => X s i) t)
    (hY : ∀ i ≤ n, ContinuousAt (fun s => Y s i) t) (hθ : ContinuousAt θ t)
    (hne : ∀ i < n, X t i ≠ X t (i + 1)) :
    ContinuousAt (fun s => interp n (X s) (Y s) (θ s)) t := by
  refine (hY 0 (Nat.zero_le _)).add (tendsto_finsetSum _ fun i hi => ?_)
  rw [Finset.mem_range] at hi
  exact ((hY (i + 1) hi).sub (hY i hi.le)).mul (continuousAt_const.max (continuousAt_const.min
    ((hθ.sub (hX i hi.le)).div ((hX (i + 1) hi).sub (hX i hi.le))
      (sub_ne_zero.2 (hne i hi).symm))))

end PiecewiseLinear

end
