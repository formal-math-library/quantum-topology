/-
Two-chains on a toroidal grid with given corners, and the Maslov and Alexander functions.
-/
import Canon.Grid.Complex
import Canon.Lemmas.Grid.Arc
import Canon.Lemmas.Grid.GradingRect
import Mathlib.Tactic.FieldSimp

/-!
# Two-chains on the grid and the gradings

A two-chain `D` gives an integer to each cell of the toroidal grid.  Its corner difference at a
point of intersection of two circles is the alternating sum over the four cells around the point,
and its cell sum there is their plain sum.  The chains that can underlie a Whitney disk from a
state `x` to a state `y` are those whose corner differences are `1` on the points of `x` alone,
`-1` on those of `y` alone and `0` elsewhere.

For every such chain the difference of the Maslov functions of the two states is a quarter of the
cell sums at their points, less twice the multiplicities at the `O`s, and the difference of the
Alexander functions is the multiplicity at the `X`s less that at the `O`s of the component.  The
proof takes the chain `#(x ∩ quadrant) - #(y ∩ quadrant)` of the fundamental square and adds a
chain without corners, which is a sum of a function of the column and a function of the row; no
juxtaposition of rectangles and no linking number is used.

## Main results

* `FloerAnalysis.Grid.exists_cornerDiff_eq`: every two states are joined by a chain.
* `FloerAnalysis.Grid.exists_add_of_cornerDiff_eq_zero`: the chains without corners.
* `FloerAnalysis.Grid.maslov_sub_maslov`, `FloerAnalysis.Grid.alexander_sub_alexander`.
* `FloerAnalysis.Grid.eq_zero_of_cornerDiff_eq_zero`: a non-negative chain without corners that
  vanishes at every `O` is zero, so the grid is admissible for the `O`s.
-/

namespace FloerAnalysis.Grid

open _root_.Grid

variable {n : ℕ}

/-- The circle before the circle `i`, cyclically. -/
def prevCircle (i : Fin n) : Fin n := (finRotate n).symm i

/-- The number of the circle before `i`. -/
theorem coe_prevCircle (i : Fin n) :
    (prevCircle i : ℕ) = if (i : ℕ) = 0 then n - 1 else (i : ℕ) - 1 := by
  have h := coe_finRotate_eq (prevCircle i)
  have h' : finRotate n (prevCircle i) = i := (finRotate n).apply_symm_apply i
  rw [h'] at h
  split_ifs at h ⊢ <;> omega

/-- A function on the circles that takes the same value at every circle and at the one before it
is constant. -/
theorem eq_of_eq_prevCircle {α : Type*} {f : Fin n → α} (h : ∀ i, f i = f (prevCircle i))
    (i k : Fin n) : f i = f k := by
  suffices ∀ (m : ℕ) (i : Fin n), (i : ℕ) = m → f i = f ⟨0, i.pos⟩ by
    rw [this _ i rfl, this _ k rfl]
  intro m
  induction m with
  | zero => exact fun i hi => congrArg f (Fin.ext hi)
  | succ m ih =>
    intro i hi
    rw [h i]
    exact ih _ (by rw [coe_prevCircle]; split_ifs <;> omega)

/-- A function on the circles that takes the same value at every circle of an arc, its first one
apart, and at the one before it is constant on the arc. -/
theorem eq_left_of_inArc {α : Type*} {f : Fin n → α} {a b : Fin n}
    (h : ∀ i, i ≠ a → InArc a b i → f i = f (prevCircle i)) {i : Fin n} (hi : InArc a b i) :
    f i = f a := by
  suffices ∀ (m : ℕ) (i : Fin n),
      (if (a : ℕ) ≤ i then (i : ℕ) - a else (i : ℕ) + n - a) = m → InArc a b i → f i = f a from
    this _ i rfl hi
  intro m
  induction m with
  | zero =>
    intro i hi _
    refine congrArg f (Fin.ext ?_)
    split_ifs at hi <;> omega
  | succ m ih =>
    intro i hi harc
    have hne : i ≠ a := by
      rintro rfl
      simp at hi
    rw [h i hne harc]
    have hp := coe_prevCircle i
    have hne' : (i : ℕ) ≠ a := fun e => hne (Fin.ext e)
    refine ih _ ?_ ?_
    · split_ifs at hi hp ⊢ <;> omega
    · simp only [InArc, Fin.le_def, Fin.lt_def] at harc ⊢
      split_ifs at hp <;> omega

/-- The alternating sum of a chain over the four cells around the point `(i, j)`. -/
def cornerDiff (D : Fin n × Fin n → ℤ) (i j : Fin n) : ℤ :=
  D (i, j) - D (prevCircle i, j) - D (i, prevCircle j) + D (prevCircle i, prevCircle j)

/-- The sum of a chain over the four cells around the point `(i, j)`. -/
def cellSum (D : Fin n × Fin n → ℤ) (i j : Fin n) : ℤ :=
  D (i, j) + D (prevCircle i, j) + D (i, prevCircle j) + D (prevCircle i, prevCircle j)

/-- The sum of the cell sums at the points of a state: four times the point measure. -/
def pointSum (D : Fin n × Fin n → ℤ) (x : Equiv.Perm (Fin n)) : ℤ := ∑ i, cellSum D i (x i)

/-- The corners required between two states: `1` at the points of `x`, less `1` at those of
`y`. -/
def stateDiff (x y : Equiv.Perm (Fin n)) (i j : Fin n) : ℤ :=
  (if x i = j then 1 else 0) - (if y i = j then 1 else 0)

/-- The corner difference is linear. -/
theorem cornerDiff_sub (D E : Fin n × Fin n → ℤ) (i j : Fin n) :
    cornerDiff (D - E) i j = cornerDiff D i j - cornerDiff E i j := by
  simp only [cornerDiff, Pi.sub_apply]
  ring

/-- A chain without corners is a function of the column plus a function of the row. -/
theorem exists_add_of_cornerDiff_eq_zero {D : Fin n × Fin n → ℤ}
    (h : ∀ i j, cornerDiff D i j = 0) :
    ∃ g k : Fin n → ℤ, ∀ i j, D (i, j) = g i + k j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, 0, fun i => i.elim0⟩
  refine ⟨fun i => D (i, ⟨0, hn⟩) - D (⟨0, hn⟩, ⟨0, hn⟩), fun j => D (⟨0, hn⟩, j),
    fun i j => ?_⟩
  have hv : ∀ i j, D (i, j) - D (i, prevCircle j) =
      D (⟨0, hn⟩, j) - D (⟨0, hn⟩, prevCircle j) := fun i j =>
    eq_of_eq_prevCircle (f := fun i => D (i, j) - D (i, prevCircle j)) (fun k => by
      have := h k j
      simp only [cornerDiff] at this
      linarith) i _
  have hc := eq_of_eq_prevCircle (f := fun j => D (i, j) - D (⟨0, hn⟩, j))
    (fun k => by linarith [hv i k]) j ⟨0, hn⟩
  simp only at hc ⊢
  linarith

/-! ### The chain of two quadrant counts -/

/-- The chain counting the points of `x`, less those of `y`, weakly below and to the left of a
cell in the fundamental square. -/
def quadrantChain (x y : Equiv.Perm (Fin n)) (p : Fin n × Fin n) : ℤ :=
  ∑ k, ((if k ≤ p.1 ∧ x k ≤ p.2 then 1 else 0) - (if k ≤ p.1 ∧ y k ≤ p.2 then 1 else 0))

/-- Weakly left of the column before `i` is strictly left of `i`, also across the edge of the
fundamental square, for the difference of two states. -/
theorem sum_le_prevCircle (x y : Equiv.Perm (Fin n)) (i : Fin n) (P : Fin n → Prop)
    [DecidablePred P] :
    ∑ k, ((if k ≤ prevCircle i ∧ P (x k) then 1 else 0 : ℤ) -
        (if k ≤ prevCircle i ∧ P (y k) then 1 else 0)) =
      ∑ k, ((if k < i ∧ P (x k) then 1 else 0 : ℤ) - (if k < i ∧ P (y k) then 1 else 0)) := by
  have hp := coe_prevCircle i
  by_cases h0 : (i : ℕ) = 0
  · rw [if_pos h0] at hp
    have h1 : ∀ k : Fin n, k ≤ prevCircle i := fun k => by simp only [Fin.le_def]; omega
    have h2 : ∀ k : Fin n, ¬ k < i := fun k => by simp only [Fin.lt_def]; omega
    simp only [h1, h2, true_and, false_and, if_false, sub_self, Finset.sum_const_zero]
    rw [Finset.sum_sub_distrib, Equiv.sum_comp x fun v => (if P v then 1 else 0 : ℤ),
      Equiv.sum_comp y fun v => (if P v then 1 else 0 : ℤ), sub_self]
  · rw [if_neg h0] at hp
    have h1 : ∀ k : Fin n, (k ≤ prevCircle i ↔ k < i) := fun k => by
      simp only [Fin.le_def, Fin.lt_def]; omega
    simp only [h1]

/-- Weakly below the row before `j` is strictly below `j`, also across the edge of the
fundamental square, for the difference of two states. -/
theorem sum_apply_le_prevCircle (x y : Equiv.Perm (Fin n)) (j : Fin n) (P : Fin n → Prop)
    [DecidablePred P] :
    ∑ k, ((if P k ∧ x k ≤ prevCircle j then 1 else 0 : ℤ) -
        (if P k ∧ y k ≤ prevCircle j then 1 else 0)) =
      ∑ k, ((if P k ∧ x k < j then 1 else 0 : ℤ) - (if P k ∧ y k < j then 1 else 0)) := by
  have hp := coe_prevCircle j
  by_cases h0 : (j : ℕ) = 0
  · rw [if_pos h0] at hp
    have h1 : ∀ v : Fin n, v ≤ prevCircle j := fun v => by simp only [Fin.le_def]; omega
    have h2 : ∀ v : Fin n, ¬ v < j := fun v => by simp only [Fin.lt_def]; omega
    simp [h1, h2]
  · rw [if_neg h0] at hp
    have h1 : ∀ v : Fin n, (v ≤ prevCircle j ↔ v < j) := fun v => by
      simp only [Fin.le_def, Fin.lt_def]; omega
    simp only [h1]

/-- The four cells around a point, for the quadrant chain: the four combinations of strict and
weak inequalities. -/
theorem quadrantChain_around (x y : Equiv.Perm (Fin n)) (i j : Fin n) :
    quadrantChain x y (prevCircle i, j) =
        ∑ k, ((if k < i ∧ x k ≤ j then 1 else 0) - (if k < i ∧ y k ≤ j then 1 else 0)) ∧
      quadrantChain x y (i, prevCircle j) =
        ∑ k, ((if k ≤ i ∧ x k < j then 1 else 0) - (if k ≤ i ∧ y k < j then 1 else 0)) ∧
      quadrantChain x y (prevCircle i, prevCircle j) =
        ∑ k, ((if k < i ∧ x k < j then 1 else 0) - (if k < i ∧ y k < j then 1 else 0)) :=
  ⟨sum_le_prevCircle x y i (· ≤ j), sum_apply_le_prevCircle x y j (· ≤ i),
    (sum_le_prevCircle x y i (· ≤ prevCircle j)).trans (sum_apply_le_prevCircle x y j (· < i))⟩

/-- The quadrant chain has the corners required between its two states. -/
theorem cornerDiff_quadrantChain (x y : Equiv.Perm (Fin n)) (i j : Fin n) :
    cornerDiff (quadrantChain x y) i j = stateDiff x y i j := by
  obtain ⟨h1, h2, h3⟩ := quadrantChain_around x y i j
  rw [cornerDiff, h1, h2, h3, quadrantChain, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, stateDiff, Fintype.sum_eq_single i]
  · simp only [le_refl, lt_irrefl, true_and, false_and, if_false, sub_zero, add_zero]
    split_ifs <;> omega
  · intro k hk
    have : k ≤ i ↔ k < i := ⟨fun h => lt_of_le_of_ne h hk, le_of_lt⟩
    simp only [this]
    by_cases hki : k < i <;> simp [hki]

/-- Every two states are joined by a chain. -/
theorem exists_cornerDiff_eq (x y : Equiv.Perm (Fin n)) :
    ∃ D : Fin n × Fin n → ℤ, ∀ i j, cornerDiff D i j = stateDiff x y i j :=
  ⟨quadrantChain x y, cornerDiff_quadrantChain x y⟩

/-- The weight of a point `(k, a)` in the cell sum of the quadrant chain at `(i, b)`. -/
def cellWeight (k a i b : Fin n) : ℤ :=
  (if k ≤ i ∧ a ≤ b then 1 else 0) + (if k < i ∧ a ≤ b then 1 else 0) +
    (if k ≤ i ∧ a < b then 1 else 0) + (if k < i ∧ a < b then 1 else 0)

/-- The cell sums of the quadrant chain. -/
theorem cellSum_quadrantChain (x y : Equiv.Perm (Fin n)) (i j : Fin n) :
    cellSum (quadrantChain x y) i j =
      ∑ k, cellWeight k (x k) i j - ∑ k, cellWeight k (y k) i j := by
  obtain ⟨h1, h2, h3⟩ := quadrantChain_around x y i j
  rw [cellSum, h1, h2, h3, quadrantChain, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by unfold cellWeight; ring

/-- The weights of a state at its own points count the ordered pairs four times and each point
once. -/
theorem sum_cellWeight_self (x : Equiv.Perm (Fin n)) :
    ∑ i, ∑ k, cellWeight k (x k) i (x i) =
      4 * (pairCount (statePointsB x) (statePointsB x) : ℤ) + n := by
  have h : ∀ i k, cellWeight k (x k) i (x i) =
      4 * (if k < i ∧ x k < x i then 1 else 0) + (if k = i then 1 else 0) := by
    intro i k
    unfold cellWeight
    rcases eq_or_ne k i with rfl | hne
    · simp
    · have e1 : k ≤ i ↔ k < i := ⟨fun h => lt_of_le_of_ne h hne, le_of_lt⟩
      have e2 : x k ≤ x i ↔ x k < x i :=
        ⟨fun h => lt_of_le_of_ne h fun e => hne (x.injective e), le_of_lt⟩
      simp only [e1, e2, if_neg hne]
      split_ifs <;> omega
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i k => (if k < i ∧ x k < x i then 1 else 0 : ℤ)),
    pairCount_statePoints_statePoints]
  simp

/-- The mutual weights of two states are symmetric. -/
theorem sum_cellWeight_comm (x y : Equiv.Perm (Fin n)) :
    ∑ i, ∑ k, cellWeight k (x k) i (y i) = ∑ i, ∑ k, cellWeight k (y k) i (x i) := by
  let s : Fin n → Fin n → ℤ := fun a b => (if a < b then 1 else 0) - (if b < a then 1 else 0)
  have hs : ∑ a, ∑ b, s a b = 0 := by
    simp only [s, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    exact Finset.sum_comm
  rw [Finset.sum_comm (f := fun i k => cellWeight k (y k) i (x i)), ← sub_eq_zero,
    ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  have h : ∀ k a i b, cellWeight k a i b - cellWeight i b k a = 2 * (s k i + s a b) := by
    intro k a i b
    simp only [cellWeight, s]
    rcases lt_trichotomy k i with h1 | h1 | h1 <;> rcases lt_trichotomy a b with h2 | h2 | h2 <;>
      simp [h1, h2, h1.le, h2.le, h1.not_gt, h2.not_gt] <;> omega
  simp only [h, ← Finset.mul_sum, Finset.sum_add_distrib]
  have h1 : ∑ i, ∑ k, s k i = 0 := by rw [Finset.sum_comm]; exact hs
  have h2 : ∑ i, ∑ k, s (x k) (y i) = 0 := by
    rw [Finset.sum_congr rfl fun i _ => Equiv.sum_comp x fun a => s a (y i),
      Equiv.sum_comp y fun b => ∑ a, s a b, Finset.sum_comm]
    exact hs
  rw [h1, h2]
  rfl

/-- The point sums of the quadrant chain give the difference of the pair counts. -/
theorem pointSum_quadrantChain (x y : Equiv.Perm (Fin n)) :
    pointSum (quadrantChain x y) x + pointSum (quadrantChain x y) y =
      4 * (pairCount (statePointsB x) (statePointsB x) : ℤ) -
        4 * (pairCount (statePointsB y) (statePointsB y) : ℤ) := by
  have hx := sum_cellWeight_self x
  have hy := sum_cellWeight_self y
  have hc := sum_cellWeight_comm x y
  simp only [pointSum, cellSum_quadrantChain, Finset.sum_sub_distrib]
  linarith

/-- The symmetrised count of a state against a set of decorations changes by twice the quadrant
chain at the decorations. -/
theorem symPairCount_sub (x y σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
    symPairCount (statePointsB x) (markPoints σ s) -
        symPairCount (statePointsB y) (markPoints σ s) =
      2 * ∑ i ∈ s, quadrantChain x y (i, σ i) := by
  have h : ∀ x : Equiv.Perm (Fin n), symPairCount (statePointsB x) (markPoints σ s) =
      ∑ i ∈ s, ∑ k, (2 * (if k ≤ i ∧ x k ≤ σ i then 1 else 0) +
        (1 - (if k ≤ i then 1 else 0)) - (if x k ≤ σ i then 1 else 0) : ℤ) := by
    intro x
    rw [symPairCount, pairCount_statePoints_markPoints, pairCount_markPoints_statePoints,
      Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Fin.le_def, Fin.lt_def]
    split_ifs <;> omega
  rw [h, h, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [quadrantChain, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Equiv.sum_comp x fun v => (if v ≤ σ i then 1 else 0 : ℤ),
    Equiv.sum_comp y fun v => (if v ≤ σ i then 1 else 0 : ℤ)]
  ring

/-! ### The gradings -/

/-- The point sum of a function of the column plus a function of the row. -/
theorem pointSum_add_fun (g k : Fin n → ℤ) (x : Equiv.Perm (Fin n)) :
    pointSum (fun p => g p.1 + k p.2) x = 4 * ∑ i, g i + 4 * ∑ j, k j := by
  have hg : ∑ i, g (prevCircle i) = ∑ i, g i := Equiv.sum_comp (finRotate n).symm g
  have hk : ∑ i, k (x i) = ∑ j, k j := Equiv.sum_comp x k
  have hk' : ∑ i, k (prevCircle (x i)) = ∑ j, k j :=
    (Equiv.sum_comp x fun v => k (prevCircle v)).trans (Equiv.sum_comp (finRotate n).symm k)
  simp only [pointSum, cellSum, Finset.sum_add_distrib, hg, hk, hk']
  ring

/-- The point sum is additive. -/
theorem pointSum_add (D E : Fin n × Fin n → ℤ) (x : Equiv.Perm (Fin n)) :
    pointSum (D + E) x = pointSum D x + pointSum E x := by
  rw [pointSum, pointSum, pointSum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [cellSum, Pi.add_apply]; ring

/-- Every chain with the corners between two states is the quadrant chain plus a function of
the column and a function of the row. -/
theorem exists_eq_quadrantChain_add {D : Fin n × Fin n → ℤ} {x y : Equiv.Perm (Fin n)}
    (h : ∀ i j, cornerDiff D i j = stateDiff x y i j) :
    ∃ g k : Fin n → ℤ, D = quadrantChain x y + fun p => g p.1 + k p.2 := by
  obtain ⟨g, k, hgk⟩ := exists_add_of_cornerDiff_eq_zero (D := D - quadrantChain x y)
    fun i j => by rw [cornerDiff_sub, h, cornerDiff_quadrantChain, sub_self]
  refine ⟨g, k, funext fun p => ?_⟩
  have := hgk p.1 p.2
  simp only [Pi.sub_apply, Prod.mk.eta] at this
  simp only [Pi.add_apply]
  linarith

/-- **The relative Maslov grading on a grid.**  For a chain with the corners from `x` to `y`,
`M(x) - M(y) = P_x + P_y - 2 ∑ n_O`, with `P` a quarter of the point sum. -/
theorem maslov_sub_maslov (G : Diagram n) {D : Fin n × Fin n → ℤ} {x y : Equiv.Perm (Fin n)}
    (h : ∀ i j, cornerDiff D i j = stateDiff x y i j) :
    4 * (G.maslov x - G.maslov y) =
      pointSum D x + pointSum D y - 8 * ∑ i, D (i, G.O i) := by
  obtain ⟨g, k, rfl⟩ := exists_eq_quadrantChain_add h
  have h1 := symPairCount_sub x y G.O Finset.univ
  have h2 := pointSum_quadrantChain x y
  have hk : ∑ i, k (G.O i) = ∑ j, k j := Equiv.sum_comp G.O k
  simp only [pointSum_add, pointSum_add_fun, Pi.add_apply, Finset.sum_add_distrib, hk,
    Diagram.maslov]
  linarith

/-- **The relative Alexander grading on a grid.**  For a chain with the corners from `x` to `y`,
`A_c(x) - A_c(y)` is the sum over the columns of the component `c` of `n_X - n_O`. -/
theorem alexander_sub_alexander (G : Diagram n) {D : Fin n × Fin n → ℤ}
    {x y : Equiv.Perm (Fin n)} (h : ∀ i j, cornerDiff D i j = stateDiff x y i j)
    (c : G.Component) :
    G.alexander x c - G.alexander y c =
      ((∑ i ∈ G.columns c, (D (i, G.X i) - D (i, G.O i)) : ℤ) : ℚ) := by
  obtain ⟨g, k, rfl⟩ := exists_eq_quadrantChain_add h
  have hX := symPairCount_sub x y G.X (G.columns c)
  have hO := symPairCount_sub x y G.O (G.columns c)
  have hk := G.sum_columns_O_eq_sum_columns_X c k
  have hD : ∑ i ∈ G.columns c,
      ((quadrantChain x y + fun p : Fin n × Fin n => g p.1 + k p.2) (i, G.X i) -
        (quadrantChain x y + fun p : Fin n × Fin n => g p.1 + k p.2) (i, G.O i)) =
      ∑ i ∈ G.columns c, quadrantChain x y (i, G.X i) -
        ∑ i ∈ G.columns c, quadrantChain x y (i, G.O i) := by
    simp only [Pi.add_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib, hk]
    ring
  rw [hD]
  unfold Diagram.alexander
  rw [Rat.mkRat_eq_div, Rat.mkRat_eq_div, ← sub_div, div_eq_iff (by norm_num)]
  have key : ∀ p q p' q' e e' : ℤ,
      (2 * (p - q) - e - e' - 2 * ((G.numO c : ℤ) - 1))
        - (2 * (p' - q') - e - e' - 2 * ((G.numO c : ℤ) - 1)) =
      2 * ((p - p') - (q - q')) := fun _ _ _ _ _ _ => by ring
  rw [← Int.cast_sub, key, hX, hO]
  push_cast
  ring

/-- **A grid is admissible for its `O`s**, for a knot and for a link: a non-negative chain
without corners that vanishes at every `O` is zero. -/
theorem eq_zero_of_cornerDiff_eq_zero (G : Diagram n) {D : Fin n × Fin n → ℤ}
    (h : ∀ i j, cornerDiff D i j = 0) (hO : ∀ i, D (i, G.O i) = 0) (hpos : ∀ p, 0 ≤ D p) :
    D = 0 := by
  obtain ⟨g, k, hgk⟩ := exists_add_of_cornerDiff_eq_zero h
  have hk : ∀ i, k (G.O i) = -g i := fun i => by linarith [hgk i (G.O i), hO i]
  have hle : ∀ i i', g i' ≤ g i := fun i i' => by
    linarith [hgk i (G.O i'), hk i', hpos (i, G.O i')]
  refine funext fun ⟨i, j⟩ => ?_
  obtain ⟨i', rfl⟩ := G.O.surjective j
  rw [hgk, hk, le_antisymm (hle i' i) (hle i i'), add_neg_cancel]
  rfl

end FloerAnalysis.Grid
