/-
The degrees of the choices at the blocks of a turned grid and the grading of its family.
-/
import Canon.Lemmas.Dowlin.BlockGridWeights
import Canon.Lemmas.Dowlin.BlockNormalisation
import Canon.Lemmas.Dowlin.Family.Grading
import Canon.Lemmas.Dowlin.InvertibleTwo
import Canon.Lemmas.Dowlin.MergeBlocks

/-!
# Gradings of turned grids with blocks

For degrees `d` of the cells of a grid with blocks and a choice of a diagonal at every block,
`Dowlin.BlockGrid.turnDegree` keeps `d` outside the blocks and puts degree one on the chosen
diagonals.  A turned grid with homogeneous weights is graded turned
(`Dowlin.BlockGrid.IsGradedTurned`) when twice a function of the choices and the states is, up to
a constant, the grading of these degrees.  Then the family of the grid is graded
(`Dowlin.BlockGrid.IsGradedTurned.isGraded_family`), and deleting a block keeps all this, the
constant dropping by the count of the marks comparable with the block
(`Dowlin.BlockGrid.IsGradedTurned.delete`), so that eight times the constant less the
normalisation of the degrees rises by eight (`Dowlin.BlockGrid.IsGradedTurned.offset_delete`).
-/

open Finset Function Grid MvPolynomial

attribute [local instance] MvPolynomial.invertibleTwo

namespace Dowlin

namespace BlockGrid

section Degree

variable {A : Type*} [CommRing A] {n k : ℕ} (G : BlockGrid A n k) (d : Fin n × Fin n → ℕ)

/-- The cell lies in some block. -/
def InBlock (p : Fin n × Fin n) : Prop :=
  ∃ t, p.1 ∈ pointCols (G.point t) ∧ p.2 ∈ pointRows (G.point t)

instance : DecidablePred G.InBlock := fun _ => by unfold InBlock; infer_instance

/-- The cells of the chosen diagonal of a block, in the order of `choiceValues`. -/
def diagonalPair (t : Fin k) (b : Bool) : (Fin n × Fin n) × (Fin n × Fin n) :=
  bif b then ((predCircle (G.point t).1, (G.point t).2), ((G.point t).1, predCircle (G.point t).2))
  else (G.point t, (predCircle (G.point t).1, predCircle (G.point t).2))

/-- The degrees outside the blocks and one mark at each cell of the chosen diagonals. -/
def turnDegree (c : Fin k → Bool) (p : Fin n × Fin n) : ℕ :=
  (if G.InBlock p then 0 else d p) +
    ∑ t, ((if p = (G.diagonalPair t (c t)).1 then 1 else 0) +
      if p = (G.diagonalPair t (c t)).2 then 1 else 0)

/-- The cells of a diagonal lie in their block. -/
theorem diagonalPair_mem (t : Fin k) (b : Bool) :
    ((G.diagonalPair t b).1.1 ∈ pointCols (G.point t) ∧
        (G.diagonalPair t b).1.2 ∈ pointRows (G.point t)) ∧
      ((G.diagonalPair t b).2.1 ∈ pointCols (G.point t) ∧
        (G.diagonalPair t b).2.2 ∈ pointRows (G.point t)) := by
  cases b <;> simp [diagonalPair, pointCols, pointRows]

/-- In a column and a row of a block no diagonal of another block is met. -/
theorem ne_diagonalPair {p : Fin n × Fin n} {j t : Fin k} (ht : t ≠ j)
    (hp : p.1 ∈ pointCols (G.point j) ∨ p.2 ∈ pointRows (G.point j)) (b : Bool) :
    p ≠ (G.diagonalPair t b).1 ∧ p ≠ (G.diagonalPair t b).2 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := G.diagonalPair_mem t b
  constructor <;> rintro rfl <;> rcases hp with hp | hp
  · exact disjoint_left.1 (G.cols_disjoint t j ht) h1 hp
  · exact disjoint_left.1 (G.rows_disjoint t j ht) h2 hp
  · exact disjoint_left.1 (G.cols_disjoint t j ht) h3 hp
  · exact disjoint_left.1 (G.rows_disjoint t j ht) h4 hp

/-- Outside the blocks the degrees are the given ones. -/
theorem turnDegree_of_notInBlock {p : Fin n × Fin n} (hp : ¬G.InBlock p) (c : Fin k → Bool) :
    G.turnDegree d c p = d p := by
  rw [turnDegree, if_neg hp, Finset.sum_eq_zero, add_zero]
  intro t _
  obtain ⟨h1, h2⟩ := G.diagonalPair_mem t (c t)
  have n1 : p ≠ (G.diagonalPair t (c t)).1 := fun e => hp ⟨t, e ▸ h1⟩
  have n2 : p ≠ (G.diagonalPair t (c t)).2 := fun e => hp ⟨t, e ▸ h2⟩
  rw [if_neg n1, if_neg n2, add_zero]

/-- In a block the degrees are the indicator of the chosen diagonal. -/
theorem turnDegree_of_mem {p : Fin n × Fin n} {j : Fin k} (h1 : p.1 ∈ pointCols (G.point j))
    (h2 : p.2 ∈ pointRows (G.point j)) (c : Fin k → Bool) :
    G.turnDegree d c p = (if p = (G.diagonalPair j (c j)).1 then 1 else 0) +
      if p = (G.diagonalPair j (c j)).2 then 1 else 0 := by
  rw [turnDegree, if_pos ⟨j, h1, h2⟩, zero_add, Finset.sum_eq_single j]
  · intro t _ ht
    obtain ⟨e1, e2⟩ := G.ne_diagonalPair ht (Or.inl h1) (c t)
    rw [if_neg e1, if_neg e2, add_zero]
  · simp

/-- A total over the degrees of a choice. -/
theorem sum_turnDegree (c : Fin k → Bool) (F : Fin n × Fin n → ℤ) :
    ∑ p, (G.turnDegree d c p : ℤ) * F p =
      ∑ p, (if G.InBlock p then 0 else (d p : ℤ)) * F p +
        ∑ t, (F (G.diagonalPair t (c t)).1 + F (G.diagonalPair t (c t)).2) := by
  simp only [turnDegree, Nat.cast_add, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    add_mul, sum_mul, ite_mul, one_mul, zero_mul, sum_add_distrib]
  rw [sum_comm (s := (univ : Finset (Fin n × Fin n))),
    sum_comm (s := (univ : Finset (Fin n × Fin n)))]
  simp

/-- A total that does not tell the two diagonals apart does not see the choice. -/
theorem sum_turnDegree_congr (c c' : Fin k → Bool) (F : Fin n × Fin n → ℤ)
    (h : ∀ t, F (G.diagonalPair t false).1 + F (G.diagonalPair t false).2 =
      F (G.diagonalPair t true).1 + F (G.diagonalPair t true).2) :
    ∑ p, (G.turnDegree d c p : ℤ) * F p = ∑ p, (G.turnDegree d c' p : ℤ) * F p := by
  rw [sum_turnDegree, sum_turnDegree]
  refine congrArg (_ + ·) (sum_congr rfl fun t _ => ?_)
  cases c t <;> cases c' t <;> first | rfl | exact h t | exact (h t).symm

/-- The total of a row does not depend on the choice. -/
theorem sum_turnDegree_row (c c' : Fin k → Bool) (y : Fin n) :
    ∑ x, G.turnDegree d c (x, y) = ∑ x, G.turnDegree d c' (x, y) := by
  have h := G.sum_turnDegree_congr d c c' (fun p => if p.2 = y then 1 else 0) fun t => by
    simp only [diagonalPair, cond_false, cond_true]
    split_ifs <;> rfl
  simp only [mul_ite, mul_one, mul_zero, Fintype.sum_prod_type, sum_ite_eq', mem_univ,
    if_true] at h
  exact_mod_cast h

/-- The total of a column does not depend on the choice. -/
theorem sum_turnDegree_col (c c' : Fin k → Bool) (x : Fin n) :
    ∑ y, G.turnDegree d c (x, y) = ∑ y, G.turnDegree d c' (x, y) := by
  have h := G.sum_turnDegree_congr d c c' (fun p => if p.1 = x then 1 else 0) fun t => by
    rcases eq_or_ne (G.point t).1 x with e | e <;>
      by_cases e' : predCircle (G.point t).1 = x <;> simp [diagonalPair, e, e', add_comm]
  simp only [mul_ite, mul_one, mul_zero, Fintype.sum_prod_type_right, sum_ite_eq', mem_univ,
    if_true] at h
  exact_mod_cast h

end Degree

section Block

variable {A : Type*} [CommRing A] {n k : ℕ} (G : BlockGrid A (n + 1) k)
  (d : Fin (n + 1) × Fin (n + 1) → ℕ) {a b : Fin n} {j : Fin k}
  (hj : G.point j = (a.succ, b.succ))

include hj

/-- The block at an inner point, in coordinates. -/
theorem mem_lines_iff (p : Fin (n + 1) × Fin (n + 1)) :
    (p.1 ∈ pointCols (G.point j) ∧ p.2 ∈ pointRows (G.point j)) ↔
      ((p.1 = a.castSucc ∨ p.1 = a.succ) ∧ (p.2 = b.castSucc ∨ p.2 = b.succ)) := by
  simp only [hj, pointCols, pointRows, predCircle_succ, mem_insert, mem_singleton]
  tauto

/-- The degrees with the choice at one block set are diagonal degrees at that block. -/
theorem turnDegree_update (c : Fin k → Bool) (v : Bool) :
    G.turnDegree d (update c j v) = diagonalDegree a b (G.turnDegree d c) v := by
  funext p
  have hcell : (diagonalCell a b v false = (G.diagonalPair j v).1 ∧
      diagonalCell a b v true = (G.diagonalPair j v).2) ∨
        (diagonalCell a b v false = (G.diagonalPair j v).2 ∧
          diagonalCell a b v true = (G.diagonalPair j v).1) := by
    cases v <;> simp [diagonalCell, diagonalPair, hj, predCircle_succ]
  by_cases hp : p.1 ∈ pointCols (G.point j) ∧ p.2 ∈ pointRows (G.point j)
  · rw [G.turnDegree_of_mem d hp.1 hp.2, update_self, diagonalDegree, offBlockDegree,
      if_pos ((G.mem_lines_iff hj p).1 hp), zero_add]
    rcases hcell with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    exact add_comm _ _
  · obtain ⟨h1, h2⟩ := G.diagonalPair_mem j v
    have n1 : p ≠ (G.diagonalPair j v).1 := fun e => hp (e ▸ h1)
    have n2 : p ≠ (G.diagonalPair j v).2 := fun e => hp (e ▸ h2)
    obtain ⟨m1, m2⟩ := G.diagonalPair_mem j (c j)
    have n3 : p ≠ (G.diagonalPair j (c j)).1 := fun e => hp (e ▸ m1)
    have n4 : p ≠ (G.diagonalPair j (c j)).2 := fun e => hp (e ▸ m2)
    rw [diagonalDegree, offBlockDegree, if_neg (mt (G.mem_lines_iff hj p).2 hp)]
    have : G.turnDegree d (update c j v) p = G.turnDegree d c p := by
      refine congrArg ((if G.InBlock p then 0 else d p) + ·) (sum_congr rfl fun t _ => ?_)
      rcases eq_or_ne t j with rfl | ht
      · rw [update_self, if_neg n1, if_neg n2, if_neg n3, if_neg n4]
      · rw [update_of_ne ht]
    rw [this]
    rcases hcell with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp [e1, e2, n1, n2]

/-- The count of the other marks comparable with a block does not see the choices. -/
theorem offBlockCount_turnDegree (hG : G.IsInterior) (c c' : Fin k → Bool) :
    offBlockCount a b (G.turnDegree d c) = offBlockCount a b (G.turnDegree d c') := by
  have key : ∀ c, offBlockCount a b (G.turnDegree d c) = ∑ p, (G.turnDegree d c p : ℤ) *
      if p.1 ∈ pointCols (G.point j) ∧ p.2 ∈ pointRows (G.point j) then 0
      else pointIndex (a.succ, b.succ) p := fun c => by
    refine sum_congr rfl fun p _ => ?_
    rw [offBlockDegree, ← if_congr (G.mem_lines_iff hj p) rfl rfl]
    split_ifs <;> simp
  rw [key, key]
  refine G.sum_turnDegree_congr d c c' _ fun t => ?_
  rcases eq_or_ne t j with rfl | ht
  · simp [diagonalPair, pointCols, pointRows]
  · have hc := G.cols_disjoint t j ht
    have hr := G.rows_disjoint t j ht
    have hout : ∀ p : Fin (n + 1) × Fin (n + 1), p.1 ∈ pointCols (G.point t) →
        ¬(p.1 ∈ pointCols (G.point j) ∧ p.2 ∈ pointRows (G.point j)) :=
      fun p h h' => disjoint_left.1 hc h h'.1
    rw [if_neg (hout _ (G.diagonalPair_mem t false).1.1),
      if_neg (hout _ (G.diagonalPair_mem t false).2.1),
      if_neg (hout _ (G.diagonalPair_mem t true).1.1),
      if_neg (hout _ (G.diagonalPair_mem t true).2.1)]
    obtain ⟨t1, t2⟩ := hG t
    have p1 := val_predCircle t1.ne'
    have p2 := val_predCircle t2.ne'
    simp only [hj, pointRows, pointCols, disjoint_insert_left, disjoint_singleton_left,
      mem_insert, mem_singleton, predCircle_succ, Fin.ext_iff, Fin.val_succ,
      Fin.val_castSucc] at hc hr
    simp only [diagonalPair, cond_false, cond_true, pointIndex, Fin.le_def, Fin.lt_def,
      Fin.val_succ]
    split_ifs <;> omega

end Block

/-- **The two choices at a block**: the grading of the degrees of the choice `true` is higher by
two exactly at the states through the point of the block. -/
theorem markGrading_turnDegree_update {A : Type*} [CommRing A] {n k : ℕ} (G : BlockGrid A n k)
    (d : Fin n × Fin n → ℕ) (hG : G.IsInterior) (c : Fin k → Bool) (t : Fin k)
    (x : Equiv.Perm (Fin n)) :
    markGrading (G.turnDegree d (update c t true)) x =
      markGrading (G.turnDegree d (update c t false)) x +
        2 * if x (G.point t).1 = (G.point t).2 then 1 else 0 := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := G.two_le; omega⟩
  obtain ⟨h1, h2⟩ := hG t
  obtain ⟨a, ha⟩ := Fin.exists_succ_eq.2 (fun e => h1.ne' (by rw [e]; rfl) :
    (G.point t).1 ≠ 0)
  obtain ⟨b, hb⟩ := Fin.exists_succ_eq.2 (fun e => h2.ne' (by rw [e]; rfl) :
    (G.point t).2 ≠ 0)
  have hj : G.point t = (a.succ, b.succ) := by rw [ha, hb]
  rw [G.turnDegree_update d hj, G.turnDegree_update d hj, markGrading_diagonalDegree_true, hj]
  split_ifs <;> ring

section Delete

variable {A : Type*} [CommRing A] {n k : ℕ} {G : BlockGrid A (n + 1) (k + 1)} {a b : Fin n}
  {j : Fin (k + 1)} (hj : G.point j = (a.succ, b.succ)) (hG : G.IsInterior) (hn : 2 ≤ n)

include hj hG

/-- A cell that merges into a block comes from that block. -/
theorem mem_of_merge_mem {p : Fin (n + 1) × Fin (n + 1)} {i : Fin k}
    (h1 : a.predAbove p.1 ∈ pointCols (mergePoint a b (G.point (j.succAbove i))))
    (h2 : b.predAbove p.2 ∈ pointRows (mergePoint a b (G.point (j.succAbove i)))) :
    p.1 ∈ pointCols (G.point (j.succAbove i)) ∧ p.2 ∈ pointRows (G.point (j.succAbove i)) := by
  have hA := apart hj hG i
  have hc := hA.col
  have hr := hA.row
  have p1 := val_predCircle (i := (G.point (j.succAbove i)).1) (by omega)
  have p2 := val_predCircle (i := (G.point (j.succAbove i)).2) (by omega)
  simp only [mergePoint, pointCols, pointRows, predCircle_predAbove hA.col,
    predCircle_predAbove hA.row, mem_insert, mem_singleton] at h1 h2 ⊢
  exact ⟨h1.imp (eq_of_predAbove_eq_away (by omega)) (eq_of_predAbove_eq_away (by omega)),
    h2.imp (eq_of_predAbove_eq_away (by omega)) (eq_of_predAbove_eq_away (by omega))⟩

/-- Another block merges into the block of the deleted grid. -/
theorem merge_mem_of_mem {p : Fin (n + 1) × Fin (n + 1)} {i : Fin k}
    (h1 : p.1 ∈ pointCols (G.point (j.succAbove i)))
    (h2 : p.2 ∈ pointRows (G.point (j.succAbove i))) :
    a.predAbove p.1 ∈ pointCols (mergePoint a b (G.point (j.succAbove i))) ∧
      b.predAbove p.2 ∈ pointRows (mergePoint a b (G.point (j.succAbove i))) := by
  have hA := apart hj hG i
  simp only [mergePoint, pointCols, pointRows, predCircle_predAbove hA.col,
    predCircle_predAbove hA.row, mem_insert, mem_singleton] at h1 h2 ⊢
  exact ⟨h1.imp (congrArg _) (congrArg _), h2.imp (congrArg _) (congrArg _)⟩

/-- A cell outside the blocks of the deleted grid comes from cells outside the other blocks. -/
theorem notInBlock_of_delete {p : Fin (n + 1) × Fin (n + 1)}
    (hq : ¬(G.delete hj hG hn).InBlock (a.predAbove p.1, b.predAbove p.2)) (hp : G.InBlock p) :
    p.1 ∈ pointCols (G.point j) ∧ p.2 ∈ pointRows (G.point j) := by
  obtain ⟨t, ht⟩ := hp
  rcases eq_or_ne t j with rfl | hne
  · exact ht
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
    exact absurd ⟨i, merge_mem_of_mem hj hG ht.1 ht.2⟩ hq

variable (d : Fin (n + 1) × Fin (n + 1) → ℕ)

/-- **Deleting commutes with the degrees of the choices.** -/
theorem mergeDegree_turnDegree (c : Fin (k + 1) → Bool) :
    mergeDegree a b (G.turnDegree d c) =
      (G.delete hj hG hn).turnDegree (mergeDegree a b d) (c ∘ j.succAbove) := by
  funext q
  simp only [mergeDegree, turnDegree]
  have hsum : ∀ p : Fin (n + 1) × Fin (n + 1),
      (if (p.1 = a.castSucc ∨ p.1 = a.succ) ∧ (p.2 = b.castSucc ∨ p.2 = b.succ) then 0
        else (if G.InBlock p then 0 else d p) + ∑ t,
          ((if p = (G.diagonalPair t (c t)).1 then 1 else 0) +
            if p = (G.diagonalPair t (c t)).2 then 1 else 0)) =
      (if G.InBlock p then 0 else d p) + ∑ i,
        ((if p = (G.diagonalPair (j.succAbove i) (c (j.succAbove i))).1 then 1 else 0) +
          if p = (G.diagonalPair (j.succAbove i) (c (j.succAbove i))).2 then 1 else 0) := by
    intro p
    rw [← if_congr (G.mem_lines_iff hj p) rfl rfl, Fin.sum_univ_succAbove _ j]
    by_cases hp : p.1 ∈ pointCols (G.point j) ∧ p.2 ∈ pointRows (G.point j)
    · have hB : G.InBlock p := ⟨j, hp⟩
      rw [if_pos hp, if_pos hB, zero_add, eq_comm]
      refine sum_eq_zero fun i _ => ?_
      obtain ⟨e1, e2⟩ := G.ne_diagonalPair (Fin.succAbove_ne j i) (Or.inl hp.1) (c (j.succAbove i))
      rw [if_neg e1, if_neg e2, add_zero]
    · obtain ⟨h1, h2⟩ := G.diagonalPair_mem j (c j)
      have n1 : p ≠ (G.diagonalPair j (c j)).1 := fun e => hp (e ▸ h1)
      have n2 : p ≠ (G.diagonalPair j (c j)).2 := fun e => hp (e ▸ h2)
      rw [if_neg hp, if_neg n1, if_neg n2, add_zero, zero_add]
  rw [sum_congr rfl fun p _ => hsum p, sum_add_distrib, sum_comm]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun i _ => ?_)
  · by_cases hq : (G.delete hj hG hn).InBlock q
    · rw [if_pos hq]
      refine sum_eq_zero fun p hp => ?_
      obtain rfl := (mem_filter.1 hp).2
      obtain ⟨i, hi⟩ := hq
      rw [if_pos ⟨j.succAbove i, mem_of_merge_mem hj hG hi.1 hi.2⟩]
    · rw [if_neg hq]
      refine sum_congr rfl fun p hp => ?_
      obtain rfl := (mem_filter.1 hp).2
      rw [← if_congr (G.mem_lines_iff hj p) rfl rfl]
      by_cases hB : G.InBlock p
      · rw [if_pos hB, if_pos (notInBlock_of_delete hj hG hn hq hB)]
      · rw [if_neg hB, if_neg fun h => hB ⟨j, h⟩]
  · have hA := apart hj hG i
    have hpair : ∀ v, (G.delete hj hG hn).diagonalPair i v =
        ((a.predAbove (G.diagonalPair (j.succAbove i) v).1.1,
            b.predAbove (G.diagonalPair (j.succAbove i) v).1.2),
          (a.predAbove (G.diagonalPair (j.succAbove i) v).2.1,
            b.predAbove (G.diagonalPair (j.succAbove i) v).2.2)) := fun v => by
      cases v <;> simp [diagonalPair, BlockGrid.delete, mergePoint,
        predCircle_predAbove hA.col, predCircle_predAbove hA.row]
    rw [comp_apply, hpair, sum_add_distrib]
    simp [eq_comm]

end Delete

section Grading

variable {σ : Type} {n k : ℕ}

/-- A turned grid with homogeneous weights, the diagonals `o` carrying its degrees, and twice
`g` the grading of the degrees of a choice up to the constant `e`. -/
structure IsGradedTurned (G : BlockGrid (MvPolynomial σ ℚ) n k) (o : Fin k → Bool)
    (d : Fin n × Fin n → ℕ) (g : (Fin k → Bool) → Equiv.Perm (Fin n) → ℤ) (e : ℤ) : Prop where
  /-- The grid is turned. -/
  turned : G.IsTurned d
  /-- The oriented choice has the given degrees. -/
  orient : G.turnDegree d o = d
  /-- The weights outside the blocks are homogeneous. -/
  homogeneous : ∀ p, ¬G.InBlock p → (G.weight p).IsHomogeneous (d p)
  /-- The grading of a choice. -/
  grading : ∀ c x, 2 * g c x = markGrading (G.turnDegree d c) x + e

namespace IsGradedTurned

variable {G : BlockGrid (MvPolynomial σ ℚ) n k} {o : Fin k → Bool} {d : Fin n × Fin n → ℕ}
  {g : (Fin k → Bool) → Equiv.Perm (Fin n) → ℤ} {e : ℤ} (h : G.IsGradedTurned o d g e)

include h

/-- The rows of every choice have degree two. -/
theorem row_sum (c : Fin k → Bool) (y : Fin n) : ∑ x, G.turnDegree d c (x, y) = 2 := by
  rw [G.sum_turnDegree_row d c o, h.orient]
  exact h.turned.crossingless.row_sum y

/-- The columns of every choice have degree two. -/
theorem col_sum (c : Fin k → Bool) (x : Fin n) : ∑ y, G.turnDegree d c (x, y) = 2 := by
  rw [G.sum_turnDegree_col d c o, h.orient]
  exact h.turned.crossingless.col_sum x

/-- The grading drops across a rectangle by one, less the degree inside it. -/
theorem grading_tgt (c : Fin k → Bool) (r : EmptyRectB n) :
    g c r.tgt = g c r.src - 1 +
      cellDegree (fun p => (G.turnDegree d c p : ℤ)) r.rect.chain := by
  have h1 := markGrading_tgt (G.turnDegree d c) (h.row_sum c) (h.col_sum c) r
  have h2 := h.grading c r.tgt
  have h3 := h.grading c r.src
  linarith

/-- The grading rises by one from `false` to `true` exactly at the states through the point. -/
theorem grading_update (c : Fin k → Bool) (t : Fin k) (x : Equiv.Perm (Fin n)) :
    g (update c t true) x =
      g (update c t false) x + if x (G.point t).1 = (G.point t).2 then 1 else 0 := by
  have hm := G.markGrading_turnDegree_update d h.turned.interior c t x
  have g1 := h.grading (update c t true) x
  have g2 := h.grading (update c t false) x
  split_ifs at hm ⊢ <;> linarith

/-- The product along a row of a block is linear. -/
theorem isHomogeneous_row (t : Fin k) {y : Fin n} (hy : y ∈ pointRows (G.point t)) :
    (∏ x, G.weight (x, y)).IsHomogeneous 1 := by
  let f : Fin n → ℕ := fun x => if x ∈ pointCols (G.point t) then 0 else d (x, y)
  have hf : ∑ x, f x = 1 := by
    have h2 := h.turned.crossingless.row_sum y
    have ht := h.turned.turn t
    have hne : (G.point t).1 ≠ predCircle (G.point t).1 := (predCircle_ne G.two_le _).symm
    have hin : ∑ x ∈ pointCols (G.point t), d (x, y) = 1 := by
      rw [pointCols, sum_pair hne, add_comm]
      simp only [pointRows, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      exacts [ht.upper, ht.lower]
    rw [← sum_filter_add_sum_filter_not univ (· ∈ pointCols (G.point t))] at h2
    simp only [filter_univ_mem, hin] at h2
    simp only [f, sum_ite, sum_const_zero, zero_add]
    omega
  rw [← hf]
  refine IsHomogeneous.prod _ _ _ fun x _ => ?_
  simp only [f]
  split_ifs with hx
  · rw [G.weight_eq_one (x := (x, y)) t hx hy]
    exact isHomogeneous_one σ ℚ
  · refine h.homogeneous _ fun ⟨s, hs1, hs2⟩ => ?_
    rcases eq_or_ne s t with rfl | hst
    · exact hx hs1
    · exact disjoint_left.1 (G.rows_disjoint s t hst) hs2 hy

/-- The product along a column of a block is linear. -/
theorem isHomogeneous_col (t : Fin k) {x : Fin n} (hx : x ∈ pointCols (G.point t)) :
    (∏ y, G.weight (x, y)).IsHomogeneous 1 := by
  let f : Fin n → ℕ := fun y => if y ∈ pointRows (G.point t) then 0 else d (x, y)
  have hf : ∑ y, f y = 1 := by
    have h2 := h.turned.crossingless.col_sum x
    have ht := h.turned.turn t
    have hne : (G.point t).2 ≠ predCircle (G.point t).2 := (predCircle_ne G.two_le _).symm
    have hin : ∑ y ∈ pointRows (G.point t), d (x, y) = 1 := by
      rw [pointRows, sum_pair hne, add_comm]
      simp only [pointCols, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      exacts [ht.right, ht.left]
    rw [← sum_filter_add_sum_filter_not univ (· ∈ pointRows (G.point t))] at h2
    simp only [filter_univ_mem, hin] at h2
    simp only [f, sum_ite, sum_const_zero, zero_add]
    omega
  rw [← hf]
  refine IsHomogeneous.prod _ _ _ fun y _ => ?_
  simp only [f]
  split_ifs with hy
  · rw [G.weight_eq_one (x := (x, y)) t hx hy]
    exact isHomogeneous_one σ ℚ
  · refine h.homogeneous _ fun ⟨s, hs1, hs2⟩ => ?_
    rcases eq_or_ne s t with rfl | hst
    · exact hy hs2
    · exact disjoint_left.1 (G.cols_disjoint s t hst) hs1 hx

/-- The four lines of a block are linear. -/
theorem isHomogeneous_lines (t : Fin k) :
    (G.upperRow t).IsHomogeneous 1 ∧ (G.lowerRow t).IsHomogeneous 1 ∧
      (G.leftCol t).IsHomogeneous 1 ∧ (G.rightCol t).IsHomogeneous 1 :=
  ⟨h.isHomogeneous_row t (by simp [pointRows]), h.isHomogeneous_row t (by simp [pointRows]),
    h.isHomogeneous_col t (by simp [pointCols]), h.isHomogeneous_col t (by simp [pointCols])⟩

/-- The middle of a block is linear. -/
theorem isHomogeneous_mid (t : Fin k) : (G.mid t).IsHomogeneous 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h.isHomogeneous_lines t
  rw [BlockGrid.mid, invOf_two_eq_C]
  simpa using (isHomogeneous_C σ _).mul (((h1.add h2).add h3).add h4)

/-- The slopes of a block are linear. -/
theorem isHomogeneous_slope (t : Fin k) (v : Bool) : (G.slope t v).IsHomogeneous 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h.isHomogeneous_lines t
  cases v
  · exact ((h1.sub h2).add h3).sub h4
  · exact ((h1.sub h2).sub h3).add h4

/-- The weights of the family have the degrees of the choice. -/
theorem isTotalDegree_familyWeight (c : Fin k → Bool) (p : Fin n × Fin n) :
    IsTotalDegree (G.turnDegree d c p : ℤ) (G.familyWeight c p) := by
  by_cases hp : G.InBlock p
  · obtain ⟨t, h1, h2⟩ := hp
    rw [G.turnDegree_of_mem d h1 h2, BlockGrid.familyWeight, G.weightAt_of_mem _ _ t (Or.inl h1),
      G.weight_eq_one t h1 h2, map_one, one_mul]
    have hm : IsTotalDegree 1 (C (G.mid t) : MvPolynomial (Fin k) (MvPolynomial σ ℚ)) :=
      (IsTotalDegree.C_of_isHomogeneous (h.isHomogeneous_mid t)).of_eq Nat.cast_one
    have hc := predCircle_ne G.two_le (G.point t).1
    have hr := predCircle_ne G.two_le (G.point t).2
    obtain ⟨p1, p2⟩ := p
    simp only [pointCols, pointRows, mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> cases c t <;>
      simp [diagonalPair, cornerWeight, choiceValues, Prod.ext_iff, hc, hr, hc.symm, hr.symm] <;>
      first
        | with_reducible exact IsTotalDegree.one
        | with_reducible exact hm.add (IsTotalDegree.X t)
        | with_reducible exact hm.sub (IsTotalDegree.X t)
  · rw [G.turnDegree_of_notInBlock d hp, BlockGrid.familyWeight, BlockGrid.weightAt, Pi.mul_apply,
      Finset.prod_apply, comp_apply, prod_eq_one fun t _ => cornerWeight_eq_one _
        (not_and_or.1 fun ht => hp ⟨t, ht⟩), mul_one]
    exact IsTotalDegree.C_of_isHomogeneous (h.homogeneous p hp)

/-- **The family is graded.** -/
theorem isGraded_family (S : SignAssignment n) : (G.family S).IsGraded g where
  mat c x y := by
    show IsTotalDegree _ (weightedMatrix S (G.familyWeight c) x y)
    rw [weightedMatrix, rectMatrix_apply]
    refine IsTotalDegree.sum fun r hr => ?_
    split_ifs with hy
    · obtain rfl := (mem_filter.1 hr).2
      subst hy
      have hd : g c r.tgt - g c r.src + 1 =
          ∑ p, (r.rect.chain p).toNat * (G.turnDegree d c p : ℤ) := by
        rw [h.grading_tgt c r, cellDegree]
        simp only [Int.toNat_of_nonneg (r.rect.chain_nonneg _), mul_comm (r.rect.chain _)]
        ring
      have hw := IsTotalDegree.prod (univ : Finset (Fin n × Fin n))
        (f := fun p => G.familyWeight c p ^ (r.rect.chain p).toNat) fun p _ =>
          (h.isTotalDegree_familyWeight c p).pow _
      rw [hd]
      rcases Int.units_eq_one_or (S.sign r) with hs | hs <;> rw [hs]
      · simpa [cellWeight] using hw
      · simpa [cellWeight] using hw.neg
    · exact IsTotalDegree.zero
  gauge c t x := by
    show IsTotalDegree _ (C (if x (G.point t).1 = (G.point t).2 then G.mid t else 1))
    rw [h.grading_update c t x, add_sub_cancel_left]
    split_ifs
    · exact (IsTotalDegree.C_of_isHomogeneous (h.isHomogeneous_mid t)).of_eq Nat.cast_one
    · rw [map_one]
      exact IsTotalDegree.one
  slope t v := (IsTotalDegree.C_of_isHomogeneous (h.isHomogeneous_slope t v)).of_eq Nat.cast_one

end IsGradedTurned

/-- The grading of the grid with the block `j` at `(a.succ, b.succ)` deleted, read on the states
through the point. -/
def deleteGrading {n k : ℕ} (g : (Fin (k + 1) → Bool) → Equiv.Perm (Fin (n + 1)) → ℤ) (a b : Fin n)
    (j : Fin (k + 1)) (c : Fin k → Bool) (y : Equiv.Perm (Fin n)) : ℤ :=
  g (j.insertNth false c) (insertPoint a.succ b.succ y) + 1

namespace IsGradedTurned

variable {n k : ℕ} {G : BlockGrid (MvPolynomial σ ℚ) (n + 1) (k + 1)} {o : Fin (k + 1) → Bool}
  {d : Fin (n + 1) × Fin (n + 1) → ℕ}
  {g : (Fin (k + 1) → Bool) → Equiv.Perm (Fin (n + 1)) → ℤ} {e : ℤ}
  (h : G.IsGradedTurned o d g e) {a b : Fin n} {j : Fin (k + 1)}
  (hj : G.point j = (a.succ, b.succ))

include h hj

/-- On the states through the point the grading of either choice at the block is that of the
merged degrees, less the count of the marks comparable with the point. -/
theorem grading_insertPoint (hn : 2 ≤ n) (c : Fin k → Bool) (v : Bool)
    (y : Equiv.Perm (Fin n)) :
    2 * g (j.insertNth v c) (insertPoint a.succ b.succ y) =
      markGrading ((G.delete hj h.turned.interior hn).turnDegree (mergeDegree a b d) c) y +
        (e - offBlockCount a b d) - if v then 0 else 2 := by
  rw [h.grading]
  have hu : (j.insertNth v c : Fin (k + 1) → Bool) = update (j.insertNth v c) j v := by
    rw [eq_comm, update_eq_self_iff, Fin.insertNth_apply_same]
  rw [hu, G.turnDegree_update d hj, markGrading_insertPoint_diagonalDegree,
    G.offBlockCount_turnDegree d hj h.turned.interior _ o, h.orient,
    mergeDegree_turnDegree hj h.turned.interior hn, Fin.insertNth_comp_succAbove]
  ring

/-- The two choices at the block give one grading on the states through its point. -/
theorem deleteGrading_eq (hn : 2 ≤ n) (c : Fin k → Bool) (y : Equiv.Perm (Fin n)) :
    deleteGrading g a b j c y = g (j.insertNth true c) (insertPoint a.succ b.succ y) := by
  have h0 := h.grading_insertPoint hj hn c false y
  have h1 := h.grading_insertPoint hj hn c true y
  simp only [Bool.false_eq_true, if_false, if_true] at h0 h1
  unfold deleteGrading
  linarith

/-- **Deleting a block keeps a grid graded turned.** -/
theorem delete (hn : 2 ≤ n) :
    (G.delete hj h.turned.interior hn).IsGradedTurned (o ∘ j.succAbove) (mergeDegree a b d)
      (deleteGrading g a b j) (e - offBlockCount a b d) where
  turned := h.turned.delete hj hn
  orient := by rw [← mergeDegree_turnDegree hj h.turned.interior hn, h.orient]
  homogeneous q hq := by
    show (update (mergeWeight a b G.weight) (a, b) (-2) q).IsHomogeneous _
    by_cases hc : q = (a, b)
    · subst hc
      rw [update_self, mergeDegree, sum_eq_zero fun p hp => if_pos ?_]
      · exact (map_ofNat (MvPolynomial.C : ℚ →+* MvPolynomial σ ℚ) 2) ▸
          ((isHomogeneous_C σ _).neg)
      · have hp' := (mem_filter.1 hp).2
        simp only [Prod.mk.injEq, Fin.ext_iff, Dowlin.val_predAbove] at hp'
        simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
        split_ifs at hp' <;> omega
    · rw [update_of_ne hc, mergeWeight, mergeDegree]
      refine IsHomogeneous.prod _ _ _ fun p hp => ?_
      obtain rfl := (mem_filter.1 hp).2
      have hbl := G.mem_lines_iff hj p
      rw [hj, ← mem_block_iff] at hbl
      rw [offBlock, if_congr hbl rfl rfl]
      split_ifs with hb
      · exact isHomogeneous_one σ ℚ
      · exact h.homogeneous p fun hB =>
          hb ((G.mem_lines_iff hj p).1 (notInBlock_of_delete hj h.turned.interior hn hq hB))
  grading c y := by
    have h0 := h.grading_insertPoint hj hn c false y
    simp only [Bool.false_eq_true, if_false] at h0
    unfold deleteGrading
    linarith

/-- **Eight times the constant less the normalisation rises by eight.** -/
theorem offset_delete :
    8 * (e - offBlockCount a b d) - markOffset (mergeDegree a b d) =
      8 * e - markOffset d + 8 := by
  have ht := h.turned.turn j
  rw [hj, predCircle_succ, predCircle_succ] at ht
  have h1 := h.turned.crossingless.markOffset_mergeDegree ht
  linarith

end IsGradedTurned

end Grading

end BlockGrid

end Dowlin
